import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 1062952873401057340) (lf 57349)) (node (lf 103914654638221) (lf 100065222246416) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834057990151) (lf 1135007169977434164) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484325) (lf 76974940848136) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740205143286557491204) (lf 107215269134371) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10773348927598900822020) (lf 136349643374616) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714439) (lf 9298086860234290741312) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259417144) (lf 891789696731381772) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784712) (lf 12215148598) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 133602945163411) (lf 9297996768450533867548) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354006221000) (lf 1004384090159480844) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023647) (lf 8117414159328276348964) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 900827140072210486) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 113262583201856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 111063492804664) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 990889780730855474) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3473761) (lf 129755526299716) (lf 1335443)) (node (lf 221199) (lf 864770297587728400) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 109957605818420) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 846751500763332616) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1006739467) (lf 963877532305375248) (lf 1006739467) (lf 1006739467)) (node (lf 11208532105) (lf 819738700702728216) (lf 11208532105) (lf 11208532105)) (node (lf 63227757764691) (lf 9298276011418640646208) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980599027) (lf 14496661516) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 1335380) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 9298140883638609985564) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 105013293416468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 990910676283916324) (lf 17249050873) (lf 17249050873))) (node (node (lf 119307817394325) (lf 963877535526600768) (lf 119307817394325) (lf 119307817394325)) (node (lf 139101174472861) (lf 117661569302606) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369543845) (lf 122610043617348) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 882808885621522488) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 1062964968028962898) (lf 11074084997)) (node (lf 8191210140627507527822) (lf 9150449830861283524624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519692063694914) (lf 138546787385396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332435) (lf 972885280778911752) (lf 8255332435) (lf 8255332435))) (node (node (lf 1155085) (lf 107212584943640) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 95667980976156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 1080983764853276756) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227553852) (lf 990873288056438804) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 29139004465171) (lf 16644333688) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 90166933315620) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 990883183661088806) (lf 3178761) (lf 3178761))) (node (node (lf 6107127819) (lf 117660831105108) (lf 6107127819) (lf 6107127819)) (node (lf 11806208975238779568160) (lf 138553095848026) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642313) (lf 111063493050442) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 990900775847247928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 12953329817) (lf 8043483061248158040088) (lf 12953329817) (lf 12953329817)) (node (lf 14832722061) (lf 864793388674187322) (lf 14832722061) (lf 14832722061)) (node (lf 7986667575) (lf 972858892767887372) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 900827138327379996) (lf 3154255887) (lf 3154255887)) (node (lf 1581231) (lf 819740897712701468) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 860285394489851912) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 129752305074196) (lf 1056887) (lf 1056887))) (node (node (lf 85772108734596) (lf 107214597963828) (lf 85772108734596) (lf 85772108734596)) (node (lf 67623924883483) (lf 12214501430) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450695200) (lf 1004423674591936554) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277077) (lf 882798992432857130) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 5756068777307456864272) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 9150404811357684154414) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 14764728412) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 7305793462074738245692) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 7748524331441874059332) (lf 1106053)) (node (lf 121506572181645) (lf 113259361976336) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 102261024309300) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 7231862342004387381256) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268778631) (lf 878287698908119056) (lf 10268778631) (lf 10268778631)) (node (lf 30239724199943) (lf 7084333434206809341976) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695945) (lf 1116998268757901376) (lf 1695945) (lf 1695945)) (node (lf 140754200477912) (lf 9395699724) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1187983) (lf 12482797626) (lf 1187983) (lf 1187983)) (node (lf 1089971177395601554) (lf 9298023790048298139676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354006106264) (lf 882810539720867852) (lf 136354006106264) (lf 136354006106264)) (node (lf 9445859000902036996286) (lf 8117450188125295378468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13745439023113) (lf 981891933365026870) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 12885688384) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 129755190755384) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 882803390479368242) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3162467) (lf 14497136710) (lf 872488965)) (node (lf 1319063) (lf 7084369458605781860368) (lf 1319063) (lf 1319063)) (node (lf 14564270279) (lf 113256140750900) (lf 14564270279) (lf 14564270279)) (node (lf 13577380161132323242088) (lf 118756383064072) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033385995) (lf 1135014318145765392) (lf 5033385995) (lf 5033385995)) (node (lf 1400875) (lf 9297978751853001097240) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 1117002666804412488) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315739) (lf 9396092940) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 11677368366) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 860280998322323492) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018049) (lf 990882084955062308) (lf 17249018049) (lf 17249018049))) (node (node (lf 7969714099905612644488) (lf 1116999922857476160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551150198940) (lf 14362001492) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798631) (lf 13154902084) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 103361072824376) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1769576) (lf 11074183301)) (node (lf 4362346525) (lf 1116971880478834704) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 864791190456238134) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206973497100812292) (lf 89620398997528) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11142328850567594852390) (lf 105563585773596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 138546787385428) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180221) (lf 103364025614356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 13422362676) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 11006631972) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 882796793409601574) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 138551552344148) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 136355548954736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 1062964973599031378) (lf 8255283307) (lf 8255283307)) (node (lf 3473729) (lf 111057654333496) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 1941725) (lf 9298059835337991585850) (lf 1941725) (lf 1941725)) (node (lf 16712130743) (lf 972867688861040652) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 981891931620196380) (lf 9731956871) (lf 9731956871)) (node (lf 1974465) (lf 85767544537116) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1004410478170505224) (lf 135804116164807) (lf 135804116164807)) (node (lf 974959) (lf 765702103586127908) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 109964249595956) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 136351656640566) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 105015306289202) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 909820590197129258) (lf 3473689) (lf 3473689))) (node (node (lf 85837127537679366701088780) (lf 7084234350616960499728) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953868501719538221060) (lf 9150449847353957941294) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930667) (lf 1564776) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293515) (lf 8707746011679214305340) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 111063828348996) (lf 1597573)) (node (lf 8117288054694580748428) (lf 9664462864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 963875879145439284) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 738665112659066888) (lf 16175194343) (lf 16175194343))) (node (node (lf 110511187370117) (lf 13087408144) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282355879) (lf 900803493190074392) (lf 12282355879) (lf 12282355879)) (node (lf 13893181585) (lf 981890278326222912) (lf 13893181585) (lf 13893181585)) (node (lf 2056315) (lf 972885281047347212) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 13422362659) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 9298059818845317169180) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398212635) (lf 105012756545548) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067553) (lf 972886382169604132) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330428900450345598996) (lf 927848738104918074) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977629) (lf 113263120072776) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 105015977771068) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 111062620389426) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 8117513259410799607882) (lf 1409392645)) (node (lf 1269911) (lf 7084387473004291375120) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 6443139124) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200706664) (lf 9127264264) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476770955) (lf 13087473688) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380318601250) (lf 864774697781821464) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020455122562727954) (lf 1135017065582428232) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 738671709728833556) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 786467) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 109962840309806) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 1004410480049553444) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 129753378816036) (lf 3187075) (lf 3187075))) (node (node (lf 972865490711117960) (lf 1080973874818842696) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 516155) (lf 16643981396) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 909834881834975288) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3375481) (lf 129757136912476) (lf 1105927)) (node (lf 6509830169) (lf 1134986279256850448) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 900819986669961270) (lf 14698504331) (lf 14698504331)) (node (lf 1126035163082014898) (lf 14496628744) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9731940491) (lf 10469269532) (lf 9731940491) (lf 9731940491)) (node (lf 11745452199) (lf 117658213859356) (lf 11745452199) (lf 11745452199)) (node (lf 1531274456545771540) (lf 9298276025712291807322) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 139104127525053) (lf 108861583835156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 83418980840616371454885892) (lf 878304193596047406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 14630469684) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 14966636582) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 118758396723238) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 119859854442586) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 837765192095268910) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 14966997074) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 14093533240) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 1062970471896088716) (lf 7600959383852160712768) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577781943) (lf 747674507715854348) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 11677319203) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 6863008536317934354460) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 1004413776705437704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105583) (lf 882795691481956388) (lf 2105583) (lf 2105583))) (node (node (lf 5838659591) (lf 119859854393396) (lf 5838659591) (lf 5838659591)) (node (lf 138001394393243) (lf 113262180548666) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 990896933328093234) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 118758665158698) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186389) (lf 9297843639466133225488) (lf 103914386186389) (lf 103914386186389)) (node (lf 13490495621) (lf 9298276001523035996206) (lf 13490495621) (lf 13490495621)) (node (lf 1639378441399517284) (lf 15839518828) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457359) (lf 111063291478076) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 990899677141106756) (lf 1597575)) (node (lf 8117414157133615890572) (lf 783705503489703952) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466154191170060422) (lf 1116998268757737524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 7305676339897124077576) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490069641) (lf 878304191582781456) (lf 13490069641) (lf 13490069641)) (node (lf 15503646887) (lf 1080947480969248792) (lf 15503646887) (lf 15503646887)) (node (lf 16174882961) (lf 1116998268757999680) (lf 16174882961) (lf 16174882961)) (node (lf 8389615675) (lf 891789699013197836) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 85768350105628) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 860280997248581652) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 972888581192892452) (lf 8658034753) (lf 8658034753))) (node (node (lf 84122774184073) (lf 107214866743354) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658900736126696718364) (lf 131954818023496) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693605) (lf 909834889686761540) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 14496972850) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 1062960569982451786) (lf 4630683653)) (node (lf 1237135) (lf 864770298930003984) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1135024762163740724) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 8117414143935113560072) (lf 1974509) (lf 1974509))) (node (node (lf 11476885643) (lf 837753098071392280) (lf 11476885643) (lf 11476885643)) (node (lf 837765199679471754) (lf 9298086838244058185752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361344659) (lf 1117005965339394126) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732019261) (lf 801722101290909716) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (node (lf 855784546461073558) (lf 119858445107246) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057693) (lf 945860936114782244) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 846767993437749286) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 981897981551394894) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 138552827412566) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1062958376529264710) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 107759119401016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 10805813401) (lf 6862891440528599253016) (lf 10805813401) (lf 10805813401)) (node (lf 1941707) (lf 9298140897932261146678) (lf 1941707) (lf 1941707)) (node (lf 8121147479) (lf 129751499767816) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 878297595318222876) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 107764958093380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445872513899808129212) (lf 14496727060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 702645114753925252) (lf 963877534318641198) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511308769138242387992) (lf 16912449588) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1827023) (lf 1004411579963850794) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 882798990016839722) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 136352529055840) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 95663954493486) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 1769663) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 14764703800) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209157) (lf 1597475) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 9150485886046581620800) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528440295481) (lf 7231925394598193938444) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9346855575561) (lf 426019) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 7379535384781250838556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136903762043081) (lf 1062954524547579912) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056431) (lf 90166933258276) (lf 2056431) (lf 2056431))) (node (node (lf 12282175639) (lf 138546787147828) (lf 12282175639) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 131953878499386) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 105015977410616) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1062942977796407338) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730843) (lf 702640713149677584) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834058006599) (lf 100061195714612) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331)) (node (lf 3227987) (lf 1062968271932588092) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 12617318460) (lf 90117)) (node (lf 121506840682637) (lf 102264245534736) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 864793387331960884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063399416036) (lf 6051198663690790535176) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9740205143287027277830) (lf 13086916643) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 138548666662936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165199) (lf 963875879145603136) (lf 13893165199) (lf 13893165199)) (node (lf 1693423836756508728) (lf 118756651499532) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1224996691971768328) (lf 13087719478) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 133603213598867) (lf 7379562406379015110684) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311374549144) (lf 860277698176778252) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023615) (lf 103365099356196) (lf 2023615) (lf 2023615))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 12885590080) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 115461539381304) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 11945836594) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3490145) (lf 8117513257211776352326) (lf 1597587)) (node (lf 188431) (lf 79170474770448) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 1080973869248479284) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 882780298319167496) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 981891930814890000) (lf 2885787659) (lf 2885787659)) (node (lf 1368201) (lf 819738701508034584) (lf 1368201) (lf 1368201)) (node (lf 47834460741651) (lf 927851480844189768) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980599019) (lf 990868890815528972) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422773267) (lf 688195) (lf 3422773267) (lf 3422773267)) (node (lf 11363446580124630417428) (lf 1080949679992864796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956933029609626) (lf 1062954525352886292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 118758262505508) (lf 17249050865) (lf 17249050865))) (node (node (lf 119307280490633) (lf 105564055797824) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565801365660) (lf 13825212494) (lf 105565801365660) (lf 105565801365660)) (node (lf 129757741613220) (lf 990899682979577924) (lf 129757741613220) (lf 129757741613220)) (node (lf 3506479) (lf 909830483788398648) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 14093713490) (lf 13221568645)) (node (lf 1318945) (lf 9298023783451228373008) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 7379562420672666271798) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332403) (lf 8707745983091911983112) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559947) (lf 963859940656201752) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 10469408796) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1135026961187029076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227422780) (lf 81370840236052) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 12214255668) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 105014367158308) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 11140530214) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 119859854393428) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 16107044960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040712) (lf 1062972121162809418) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375425) (lf 108858631045176) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 12953329809) (lf 702645111196188696) (lf 12953329809) (lf 12953329809)) (node (lf 1810629) (lf 8043645209526441345082) (lf 1810629) (lf 1810629)) (node (lf 16712130803) (lf 8117234002149041668108) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 5301739535) (lf 5301739535)) (node (lf 1433745) (lf 837755296490618908) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 105012487716872) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056879) (lf 747687705076613156) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 107214866432052) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 117659958689846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337444088922144) (lf 105014769811498) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 83572547584016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 14967079004) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 972885284268572732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 972886384317087812) (lf 1138821)) (node (lf 121508719730837) (lf 9664364560) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 1135009369000722484) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 7305649318299359805448) (lf 7584210991) (lf 7584210991))) (node (node (lf 110511187370119) (lf 9663963152) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628540203047) (lf 9150368770466037219352) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974479) (lf 1135012667535818816) (lf 1974479) (lf 1974479)) (node (lf 16712122584) (lf 972880883000770572) (lf 16712122584) (lf 16712122584))) (node (node (lf 88520417976457) (lf 13087752250) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 900805693018800156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 882795693897973796) (lf 2105473) (lf 2105473))) (node (node (lf 31337759301641) (lf 107214598307894) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064504349) (lf 131954281152576) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1564728) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 107764085456946) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 120959567364166) (lf 1409359877)) (node (lf 1319055) (lf 819734302656217104) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 1135020364117164084) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662171752) (lf 990866690986672136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033517067) (lf 10200834072) (lf 5033517067) (lf 5033517067)) (node (lf 32438747488267) (lf 7600923333064909127704) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026183699) (lf 981894676372734024) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315707) (lf 7231862348601457147924) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 860285396368900132) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952513) (lf 120957285662756) (lf 17248952513) (lf 17248952513))) (node (node (lf 972865490711134356) (lf 109964249694280) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138551351550108) (lf 14630469716) (lf 138551351550108) (lf 138551351550108)) (node (lf 6912794663) (lf 13154115652) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1062952873400696888) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 15839461484) (lf 13221666949)) (node (lf 6509830173) (lf 1134986279256752144) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 8855301946572114755638) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 108860778528776) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930122) (lf 107212585041944) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11142328850567594852366) (lf 109961632350236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 1135043453861691476) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067049149) (lf 972885281584218132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 13825065012) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 14966620196) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 12953559201) (lf 138554572243056) (lf 12953559201) (lf 12953559201)) (node (lf 7315742795) (lf 1062972121699680338) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 13556596792) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 319523) (lf 10200973336) (lf 319523) (lf 319523)) (node (lf 1810573) (lf 1135009369000935482) (lf 1810573) (lf 1810573)) (node (lf 16577880279) (lf 8117306059743079727116) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 107212853477404) (lf 11745222795) (lf 11745222795)) (node (lf 1974417) (lf 981870486713958428) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 891817738707189768) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 972875387053162532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838675991) (lf 113262784528436) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 138550679928886) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 111062083518506) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 8043465042451602014224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 852063) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342667) (lf 107764756545596) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 115461874925636) (lf 1138823)) (node (lf 8117414157133615939732) (lf 131951059927056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489772093634) (lf 981890277923356724) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 90169080578056) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004101) (lf 878297594512916496) (lf 13490004101) (lf 13490004101)) (node (lf 11745419399) (lf 83568521281560) (lf 11745419399) (lf 11745419399)) (node (lf 1974473) (lf 9150566950839874437184) (lf 1974473) (lf 1974473)) (node (lf 8389615731) (lf 882782499758440460) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187981) (lf 13423108168) (lf 1187981) (lf 1187981)) (node (lf 31339638579221) (lf 927827290783072284) (lf 31339638579221) (lf 31339638579221)) (node (lf 104575551798932480008470554) (lf 12818939916) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067521) (lf 8117459195324550135844) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428896601853558792) (lf 107214866645050) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311925) (lf 13422461000) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 12819333180) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 972892980178993202) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 115462277578826) (lf 2483134469)) (node (lf 1269903) (lf 837748701165731856) (lf 1269903) (lf 1269903)) (node (lf 119310502109321) (lf 131948912214068) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194349) (lf 7231970428395444469768) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624254603) (lf 107212584681496) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 8855301930079440338968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 9298276015816687157320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298289549712696230074) (lf 90169885884436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 1335392) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 113261375242286) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 891817740586237988) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 801731996895559718) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 16912449620) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 122610043633734) (lf 16577781927) (lf 16577781927)) (node (lf 3211577) (lf 945863679390810168) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 15838576744) (lf 1543577607)) (node (lf 4362346513) (lf 9298275985030361579536) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 7896107283534492270646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 120955406614536) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 10940022812) (lf 10537246859) (lf 10537246859)) (node (lf 11745452175) (lf 119857237147676) (lf 11745452175) (lf 11745452175)) (node (lf 1531274456545656852) (lf 1135039055815114848) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1153060609606910172) (lf 111060607123476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86321931657363) (lf 900827139535339566) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279119897) (lf 786484) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 105014769418282) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 14496874534) (lf 3326221) (lf 3326221))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 864786790262145070) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 120960776134748) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 14496366648) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852209159) (lf 3506559) (lf 40133852209159) (lf 40133852209159)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 900825484228100160) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 7305658327697637818380) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 11678277678) (lf 13892968591) (lf 13892968591)) (node (lf 63225878454323) (lf 819740899725983772) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571222) (lf 122610043125768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105567) (lf 891802890870915108) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 13087014964) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 12482936890) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1062954527366152242) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 14496907306) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369543813) (lf 837769590141796404) (lf 15369543813) (lf 15369543813)) (node (lf 1639378441600868452) (lf 5460866824533992112136) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490127) (lf 115461338054716) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 120959433146436) (lf 1204363)) (node (lf 270359) (lf 7084333429808762830864) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 1135012667535654964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 765686710423339016) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490135177) (lf 878307490117713936) (lf 13490135177) (lf 13490135177)) (node (lf 100617059360903) (lf 1116976278525083672) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955221397648) (lf 1135012667535917120) (lf 131955221397648) (lf 131955221397648)) (node (lf 8255332443) (lf 108861046964236) (lf 8255332443) (lf 8255332443))) (node (node (lf 1543675923) (lf 13825065027) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1080949679992766492) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407790235) (lf 860285395295158292) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969249) (lf 909817291662245924) (lf 8657969249) (lf 8657969249))) (node (node (lf 119307280507029) (lf 1080971125435793466) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115557187741) (lf 136352864600136) (lf 106115557187741) (lf 106115557187741)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 120958225186866) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 13556842570) (lf 4630814725)) (node (lf 1564823) (lf 7896071233846752313360) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 119853210615860) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105585) (lf 846751503716155400) (lf 2105585) (lf 2105585))) (node (node (lf 13624369291) (lf 878304192119652376) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422562) (lf 1116976278525345816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 9298276019115222040654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926889492573) (lf 7231925398996240449556) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 11677728814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718556701) (lf 118760074936356) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 882796790993584166) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 113262784675918) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 14630518874) (lf 1564855) (lf 1564855)) (node (lf 62129454243913) (lf 13288333382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 1062957271447273528) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 10805813393) (lf 7084252369413516525592) (lf 10805813393) (lf 10805813393)) (node (lf 1663117) (lf 9150666024534118629430) (lf 1663117) (lf 1663117)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 107212853116956) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 860264503768612872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1139548160517701820) (lf 120956211920916) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85772108734610) (lf 107214061436974) (lf 85772108734610) (lf 85772108734610)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922204) (lf 909832139498405930) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490065) (lf 93465468141610) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 138551552344160) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 1135002771930906670) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1769567) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 129749620686904) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 1335363) (lf 40133852274697) (lf 40133852274697)) (node (lf 1315079680977813508) (lf 119856968712216) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13893198023) (lf 9298059838636526469184) (lf 13893198023) (lf 13893198023)) (node (lf 1693423836756623464) (lf 97865930522636) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 18143082815497) (lf 1335348) (lf 18143082815497) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 837755298235498524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441666201) (lf 12818907144) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056415) (lf 1062939679261130788) (lf 2056415) (lf 2056415))) (node (node (lf 14429659287) (lf 138551552344116) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 136351925076026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 107756703440952) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 846774590507515954) (lf 3473695) (lf 3473695))) (node (node (lf 88521223348365) (lf 9297861653864642740240) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151028807) (lf 100062001020980) (lf 56630151028807) (lf 56630151028807)) (node (lf 139104396091621) (lf 7305541231908302716936) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 14497054780) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 129754989428796) (lf 155655)) (node (lf 121508719763613) (lf 105562780467216) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217785703672605851654) (lf 900822184887795764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 9740205143287027277828) (lf 117660831105059) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 125355399856260) (lf 783709901536215064) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714383) (lf 981890277923520576) (lf 16040714383) (lf 16040714383)) (node (lf 140754200477912) (lf 990868890009927692) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 9731956877) (lf 12482723875) (lf 9731956877) (lf 9731956877)) (node (lf 837769598262853778) (lf 864776895999770652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006220952) (lf 860285394758287372) (lf 136354006220952) (lf 136354006220952)) (node (lf 1958111) (lf 7305793448880598712356) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 107214598209590) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 117660629778496) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 120959097602104) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 7231970451485188653106) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 115462009143366) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 79171280076816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 1135017065582231604) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 891787497708126216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 107212048171024) (lf 5033271307) (lf 5033271307)) (node (lf 1351817) (lf 8855256894083166552088) (lf 1351817) (lf 1351817)) (node (lf 63228026200147) (lf 981894675970031688) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980599003) (lf 120955675049996) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570256915) (lf 1597524) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1134992876326617116) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 12819005460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 1062968270321975332) (lf 17249050817) (lf 17249050817))) (node (node (lf 119307817394313) (lf 107215269396544) (lf 119307817394313) (lf 119307817394313)) (node (lf 138551351550138) (lf 136353267253326) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274567) (lf 107764958167108) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 945859281344233528) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 14765719644) (lf 10000375941)) (node (lf 2214830105) (lf 900799096754339856) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 864791189650931766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 107761266884616) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 963877532842246168) (lf 15944059559941) (lf 15944059559941)) (node (lf 25841409253391) (lf 100066027552796) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 131948912312404) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 9932570644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 12482723892) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 1062954526426628132) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 972880884745601062) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 13087014996) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 16643981408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004680) (lf 13556768842) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408193) (lf 13288128568) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 864779649611399312) (lf 8855139800492854706200) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1941701) (lf 864793389479493690) (lf 1941701) (lf 1941701)) (node (lf 16712130791) (lf 81373255860236) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 107212853379100) (lf 5301985295) (lf 5301985295)) (node (lf 1974447) (lf 864776894657495068) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 860290892048072712) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 765702100364902436) (lf 1007735) (lf 1007735))) (node (node (lf 1677910035) (lf 105557613084724) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 12214599734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 12819185706) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 891806191687614506) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 684626311687372816) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 864786791604420654) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 129749620686911) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 8117450201319434911804) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 8707755023276515573828) (lf 1204357)) (node (lf 121508719730829) (lf 117657408552976) (lf 121508719730829) (lf 121508719730829)) (node (lf 118210990497927) (lf 900825483422728244) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 972867688592605192) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490004103) (lf 10939924496) (lf 13490004103) (lf 13490004103)) (node (lf 10847144907794593103878) (lf 819738698689445912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695889) (lf 963875879816708160) (lf 1695889) (lf 1695889)) (node (lf 140754200477912) (lf 103363488743436) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 9731940489) (lf 12886237248) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 8043681221830785957916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1004418175020449804) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 8707745998485074772004) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 1080971125167358006) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 136352327729216) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 1826872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 108863597101106) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 1062958370959196230) (lf 2483101701)) (node (lf 1564833) (lf 7896026197850478526480) (lf 1564833) (lf 1564833)) (node (lf 119310502125705) (lf 117653516222516) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657395039200723052) (lf 74773770469384) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 58827831894059) (lf 864774696976515096) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 1080973869248675912) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 972867689397911572) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 14630469699) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 102266258800686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 105014366765092) (lf 53332555816989) (lf 53332555816989)) (node (lf 1157563659344281792) (lf 1062939679261524004) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 972861642219094152) (lf 981894683016511560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 786516) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 14966882372) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 12616958008) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 1062970465587101788) (lf 13221798021)) (node (lf 2214797329) (lf 9150566924451595370512) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 9150449851752004452406) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 115457848393736) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094170578948) (lf 1080971123154092056) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142328850567594819598) (lf 113260167282716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1531274456545771588) (lf 1135024762163822678) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 141304224653501) (lf 882786897804951572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 83417800140907063963435012) (lf 107214061076526) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 688180) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 1004413778718703654) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 972886382303821862) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 117660831187030) (lf 12550627475) (lf 12550627475)) (node (lf 17248559293) (lf 138555109113976) (lf 17248559293) (lf 17248559293)) (node (lf 7315742763) (lf 14094426194) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 990907372917112888) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 352291) (lf 100065759117336) (lf 352291) (lf 352291)) (node (lf 1941645) (lf 1135009369001033786) (lf 1941645) (lf 1941645)) (node (lf 16577880247) (lf 738667311682322444) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 13892706443) (lf 13892706443)) (node (lf 131954281660560) (lf 85768349843484) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 1004411577682149384) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 97867541135396) (lf 2105595) (lf 2105595))) (node (node (lf 3691175955) (lf 13086916660) (lf 3691175955) (lf 3691175955)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 891817741525762098) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 8117513241818613563434) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 684626314640162832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115941660810297348) (lf 900815589428756526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639371844329750628) (lf 1826920) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359055) (lf 8117459208518689669180) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 118760409989188) (lf 1204359)) (node (lf 8117414157133615939724) (lf 136349106503696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7896134315035445444742) (lf 105559559241780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 91268592222216) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268844169) (lf 107212047810576) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 981868287690702872) (lf 15503581351) (lf 15503581351)) (node (lf 1646737) (lf 9298140903429819285568) (lf 1646737) (lf 1646737)) (node (lf 8389615723) (lf 107761535320076) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187977) (lf 13422362691) (lf 1187977) (lf 1187977)) (node (lf 33538661834789) (lf 963856087936303132) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 9396019212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 891802893152731172) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428900450345598984) (lf 963877535123947578) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 119860189937736) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 14966816828) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 115460666966066) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 14497169482) (lf 4630618117)) (node (lf 1564827) (lf 7379562399781945344016) (lf 1564827) (lf 1564827)) (node (lf 14564270217) (lf 138546787287092) (lf 14564270217) (lf 14564270217)) (node (lf 1974511) (lf 7305757404690416893960) (lf 1974511) (lf 1974511))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 9150449835259330035736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 981897974504915022) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418967) (lf 11677630510) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057749) (lf 909832139095752740) (lf 68725987057749) (lf 68725987057749)) (node (lf 3219847) (lf 7231925408891845099558) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 113262784577614) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 14362083414) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 990900782491205702) (lf 15503777959) (lf 15503777959)) (node (lf 3277113) (lf 118760409694264) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 6509830161) (lf 85772107743256) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 1116992771199762486) (lf 1663173) (lf 1663173)) (node (lf 8121147507) (lf 1062924286098735112) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940485) (lf 10469531676) (lf 9731940485) (lf 9731940485)) (node (lf 16040452267) (lf 10469769244) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1135043453861691488) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910140) (lf 115458653700116) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86321931657349) (lf 927848737299611694) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023577) (lf 16107044916) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 882810541734133802) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 120957419880486) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 900815587817979950) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 129756869156972) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 1769528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 8043681241621995257920) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150697582724241866934) (lf 91268860657676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 11677491246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 9297978754052024352796) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061472918) (lf 990896930509520904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105535) (lf 118758262112292) (lf 2105535) (lf 2105535))) (node (node (lf 10268893331) (lf 131954482479156) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 117660227125306) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 12819251250) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 990885383489945642) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186381) (lf 702640710196887568) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 864791188308672564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091627) (lf 6051162634893771505672) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539279) (lf 990910677894529084) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1062957271447568452) (lf 1335435)) (node (lf 270351) (lf 819734300642934800) (lf 270351) (lf 270351)) (node (lf 1646665) (lf 109956800512052) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 93467615510536) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379382255801213173892) (lf 927848735286345744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 1134990677303001112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 8255332411) (lf 115458116829196) (lf 8255332411) (lf 8255332411))) (node (node (lf 1812111379) (lf 13826023502) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1134992876326518812) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 105013293023252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 972892979239469092) (lf 8657969217) (lf 8657969217))) (node (node (lf 119307280507017) (lf 927848738507571264) (lf 119307280507017) (lf 119307280507017)) (node (lf 139101174472891) (lf 138551887888456) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 945863686705791044) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 11946229810) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3309933) (lf 14497235026) (lf 9463472261)) (node (lf 1826967) (lf 8043645186436697161744) (lf 1826967) (lf 1826967)) (node (lf 50033081278475) (lf 1135026961187029044) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 8707709954294892953608) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 864780748853870616) (lf 13624500363) (lf 13624500363)) (node (lf 1053937981793255562) (lf 9150666008041444212760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 117654187327572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68726792364093) (lf 97866467393556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 131953073193006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839492372788973043740) (lf 122610043355172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326211) (lf 909818389160460326) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 1080977173353726030) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 131956025983066) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 14966898758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 13153894456) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 12953329821) (lf 7600761203478323494936) (lf 12953329821) (lf 12953329821)) (node (lf 14832722117) (lf 9298276005921082507318) (lf 14832722117) (lf 14832722117)) (node (lf 7986896983) (lf 666609714423037964) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 878301993364799516) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 783712100559470620) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 860277697908342792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060608667254972) (lf 1062930883168501780) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 83572884127876) (lf 1080971124630487086) (lf 83572884127876) (lf 83572884127876)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348640) (lf 1004418177033715754) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522833) (lf 11408965674) (lf 3522833) (lf 3522833))) (node (node (lf 18143888187405) (lf 1117024662070427760) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1827032) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 852024) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 13086654499) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1315106070263537698) (lf 10201333784) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 16040714443) (lf 927847081992372288) (lf 16040714443) (lf 16040714443)) (node (lf 1693423836756623416) (lf 846753699786588172) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1224988445433233416) (lf 548916) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816619585683) (lf 837755299040804892) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043033) (lf 9127583752) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056383) (lf 11006312484) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 138550948364346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 107764957872184) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 882803388063350834) (lf 3490079) (lf 3490079))) (node (node (lf 103914654638229) (lf 95667175669776) (lf 103914654638229) (lf 103914654638229)) (node (lf 43435608825863) (lf 1080963973643681844) (lf 43435608825863) (lf 43435608825863)) (node (lf 16175177957) (lf 8117197971152999383048) (lf 16175177957) (lf 16175177957)) (node (lf 3293523) (lf 990895279094595644) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 7453376426261984362564) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 109960827043856) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 102260219002932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 738665109437841416) (lf 7584211047) (lf 7584211047))) (node (node (lf 84122371432583) (lf 13087014947) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 6715398552731947221016) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 105559559405632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181909238) (lf 76972793724940) (lf 17181909238) (lf 17181909238))) (node (node (lf 9731956873) (lf 12483584058) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376620322978) (lf 864776896805077020) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117012018962432152) (lf 105012756152332) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1958079) (lf 972885282657959972) (lf 1958079) (lf 1958079))) (node (node (lf 1253401) (lf 963877534855512118) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 119859653066816) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 12818645048) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 103366038880306) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3539297) (lf 118760544206918) (lf 1089541)) (node (lf 1319067) (lf 1134986279256490000) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 113255335444532) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186217) (lf 945830694041878536) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885902347) (lf 1080971122617221136) (lf 2885902347) (lf 2885902347)) (node (lf 11141415048) (lf 9150404799263056248856) (lf 11141415048) (lf 11141415048)) (node (lf 63227623530515) (lf 109957605916744) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980598971) (lf 1062926485121990668) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 9298275991627431346204) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 14966489108) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 14496858148) (lf 17249018097) (lf 17249018097))) (node (node (lf 720660063086346376) (lf 1080971125838446656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1135012671898730652) (lf 138552290541646) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1062957277017636932) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 990895278289027128) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 129756868477032) (lf 11074117765)) (node (lf 2214830097) (lf 79171280338960) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 8043645207327418089526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 972886380290555912) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 981891931351760920) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 102265050841116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995624981) (lf 136347495694420) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025498287898684) (lf 972880883537641492) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136309) (lf 12885426228) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 12819136548) (lf 16980353181) (lf 16980353181)) (node (lf 3293449) (lf 103365233573926) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 131954482479188) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 16912449632) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 14966931530) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 990902974870536248) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 1335331) (lf 9297861658262689251352) (lf 1335331) (lf 1335331)) (node (lf 1613965) (lf 900822185693216826) (lf 1613965) (lf 1613965)) (node (lf 16712130775) (lf 7231862344203410636812) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 963877533110681628) (lf 9731956875) (lf 9731956875)) (node (lf 1581201) (lf 900805692213329948) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 882810539452432392) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007727) (lf 972870989006585892) (lf 1007727) (lf 1007727))) (node (node (lf 1677910023) (lf 107215269134388) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648939) (lf 131953610063926) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 14966669354) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 8117477213021594533930) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 6862873421732043227152) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910847266882) (lf 864786792409727022) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 129755190755432) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 882808888037507132) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 108864805060676) (lf 1335429)) (node (lf 6936696433977169445004) (lf 119856431841296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 105558753935412) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 8117306057544056471560) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268778629) (lf 9664225296) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 864774695634239512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174932169) (lf 9298122889031309770816) (lf 16174932169) (lf 16174932169)) (node (lf 17181909208) (lf 7305793435686459179020) (lf 17181909208) (lf 17181909208))) (node (node (lf 9731940489) (lf 13087801408) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286643) (lf 900805693824106524) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626206978123) (lf 122610043158540) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067569) (lf 107763145932836) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330320810210796666888) (lf 900827140340645946) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 138551351017536) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1004418178241675324) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 972888582132416562) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 13288407110) (lf 4630585349)) (node (lf 1826977) (lf 9150404794865009737744) (lf 1826977) (lf 1826977)) (node (lf 14564270277) (lf 119852807913524) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723048) (lf 1062924286098341896) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10403029131) (lf 10201096216) (lf 10403029131) (lf 10403029131)) (node (lf 10994520702000933650442) (lf 8043645190834743672856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438002440724053245970) (lf 1117002666804510792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 8117306064141126238228) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 14631329882) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 105564793733166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605909) (lf 882810541331480612) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 11006705700) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711134344) (lf 109964249792584) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 532543) (lf 16107044948) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 909835989198389318) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 891820483057057848) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 14764802140) (lf 7231862348606289805445)) (node (lf 4362346521) (lf 1116971880478933008) (lf 4362346521) (lf 4362346521)) (node (lf 15772377291) (lf 9298023804341949300790) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 118756383457288) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930116) (lf 1116999920173121560) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 91277957943849737030778894) (lf 10469670940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544200348022960848916) (lf 1135026961187078234) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141304224522429) (lf 107762072190996) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980840614172431630340) (lf 878301994572759086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 14362001460) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 12819152934) (lf 778331) (lf 778331)) (node (lf 3244301) (lf 115459861659686) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 14698111123) (lf 14698111123)) (node (lf 17248559265) (lf 819750793317351470) (lf 17248559265) (lf 17248559265)) (node (lf 8255266891) (lf 14093639762) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 115455700910136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 417827) (lf 102264782405656) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 9298276008120105762874) (lf 15906414733) (lf 15906414733)) (node (lf 16577781975) (lf 90169349013516) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 1135014318951071772) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 1134992876326256668) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 909832137216704520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105591) (lf 846766893926121508) (lf 2105591) (lf 2105591))) (node (node (lf 5838659603) (lf 117660831105076) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393259) (lf 109963645616186) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 909832140035276850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 945849387216158762) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 9150269686876188377104) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 1116988373153349678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868458) (lf 15838576735) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440975) (lf 891816087292264508) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 14497120324) (lf 1335431)) (node (lf 8117414155484147122316) (lf 138548129792016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486430125394151096454) (lf 1080969471201902644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 7231889363602151653384) (lf 16040943823) (lf 16040943823))) (node (node (lf 110511187435657) (lf 878301992559493136) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282290311) (lf 83569326587928) (lf 12282290311) (lf 12282290311)) (node (lf 1974417) (lf 1080969471202164800) (lf 1974417) (lf 1974417)) (node (lf 8389615707) (lf 8117459182130410602508) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319057) (lf 13423370312) (lf 1319057) (lf 1319057)) (node (lf 33538661834773) (lf 981870486714220572) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 14966423564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034785) (lf 108862657576996) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345582600) (lf 981891933633462330) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570810909) (lf 13422559304) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 891820491177246788) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 990910677223440434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 990902975675990090) (lf 2483200005)) (node (lf 1826971) (lf 7600923328666862616592) (lf 1826971) (lf 1826971)) (node (lf 972888033719779464) (lf 117654187327540) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248952557) (lf 972880882732335112) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624270987) (lf 837753097467224088) (lf 13624270987) (lf 13624270987)) (node (lf 102816082649227) (lf 9298023787849274884120) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 981897974907617358) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727732019293) (lf 93468420816916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161240211) (lf 1597536) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 1004413778584485924) (lf 53332555767837) (lf 53332555767837)) (node (lf 3285391) (lf 97867675353126) (lf 3285391) (lf 3285391))) (node (node (lf 1946378251) (lf 963883583041880142) (lf 1946378251) (lf 1946378251)) (node (lf 1581247) (lf 131955757547606) (lf 1581247) (lf 1581247)) (node (lf 1108016365720617126) (lf 108864469794886) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309881) (lf 990899676335603768) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 6510092321) (lf 6715317487938654404632) (lf 6510092321) (lf 6510092321)) (node (lf 1810635) (lf 963870382258569270) (lf 1810635) (lf 1810635)) (node (lf 8121147495) (lf 9127657480) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537279629) (lf 13087506460) (lf 10537279629) (lf 10537279629)) (node (lf 11745419407) (lf 131951865233436) (lf 11745419407) (lf 11745419407)) (node (lf 65426780905495) (lf 9298276037806919712880) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606779068) (lf 990910675210174484) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 702645114753925252) (lf 107214061338670) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511056563710617616408) (lf 16643981364) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827031) (lf 1004410480452206634) (lf 1827031) (lf 1827031)) (node (lf 3440913) (lf 846770192461004842) (lf 3440913) (lf 3440913))) (node (node (lf 8043618171440365453450) (lf 131954482479200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 95663149187118) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 129757339123820) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 120953259130936) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133315338245) (lf 107212852977692) (lf 40133315338245) (lf 40133315338245)) (node (lf 1466531) (lf 10201235480) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 900825485033406528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2039929) (lf 93467883945996) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 63225878437907) (lf 7084387479601361141788) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 105012488110088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 990882084149461028) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 138546787024931) (lf 10268893319) (lf 10268893319)) (node (lf 138001260044443) (lf 12483035194) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 14966734898) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 120957688315946) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230797) (lf 7084252365015470014480) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 900819985864507444) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 630578718380752904) (lf 16175177963) (lf 16175177963)) (node (lf 3162451) (lf 118759873118268) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 13154189380) (lf 1597579)) (node (lf 221207) (lf 837748699420852240) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 981894675969933364) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040714415) (lf 97865662087176) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 107212048072720) (lf 1138699) (lf 1138699)) (node (lf 1368229) (lf 7084369463003828371480) (lf 1368229) (lf 1368229)) (node (lf 50033618231379) (lf 9298239982621621616704) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255135803) (lf 990910674673303564) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 688163) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 981870487116922908) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 115459727441956) (lf 8657838145) (lf 8657838145))) (node (node (lf 88520954912905) (lf 107215269298240) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021021) (lf 13825114190) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676901) (lf 118760410701892) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 129754318340146) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3342701) (lf 120960372670546) (lf 10000343173)) (node (lf 1564815) (lf 864770299735310352) (lf 1564815) (lf 1564815)) (node (lf 58829174300683) (lf 131948912312372) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986896947) (lf 103363220307976) (lf 7986896947) (lf 7986896947))) (node (node (lf 7453250302387237781643) (lf 878307490654584856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 9298239960631389061144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 119853210615892) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020102025499227553884) (lf 846758097833099284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 46730922074131) (lf 16107724912) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974220062870) (lf 136351119769646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839492374438441811996) (lf 990896932388569124) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3350935) (lf 118758396330022) (lf 3350935) (lf 3350935))) (node (node (lf 6107127827) (lf 1135020368882270286) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (node (lf 62129454227529) (lf 122610043666506) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277117) (lf 945864778902454328) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 10805780625) (lf 7895909108658213191704) (lf 10805780625) (lf 10805780625)) (node (lf 15906611403) (lf 7379562422871689527354) (lf 15906611403) (lf 15906611403)) (node (lf 7986896951) (lf 7231790286609372577804) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 878304192388087836) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 9150368772665060474908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 1004392885984198664) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 9932963860) (lf 1056891) (lf 1056891))) (node (node (lf 85771907383428) (lf 1135014320159031342) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064422427) (lf 113261912113206) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450695200) (lf 990896932791222314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 7305793452179133595690) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521677) (lf 1135039060579942512) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630403) (lf 7379517380278345973806) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 120959097700444) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 15838576696) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 107214866432035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1315106069256880132) (lf 131951596797976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197967) (lf 927847082797678656) (lf 13893197967) (lf 13893197967)) (node (lf 1693419988264484920) (lf 882782497342423052) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1224996691971784716) (lf 1597492) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 133603213631667) (lf 9150422815860589019164) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903761928345) (lf 14966390792) (lf 136903761928345) (lf 136903761928345)) (node (lf 2023663) (lf 972880884611383332) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 878307492667850806) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 109964048269376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 108864469516344) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 118759201636402) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682645) (lf 9664102416) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687948871) (lf 1116992771199516724) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980517101) (lf 630578721601978376) (lf 16980517101) (lf 16980517101)) (node (lf 3391829) (lf 120958896275516) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p33308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1492290c5550a41147e2aa851e8a471554291517387be45ca897c3e3225d445e13a9116a13b155c84e421984ee0862854c3bb2151460e105815aa30306448bfc81f0ecf21543b347778eee08928bec53522b945ee0f8824087db00e41f6480b904a202a3d6c8550f5945e60318240a2ef0724107517585a602d415e45b38b661a1a02fc05f00d610da8b9c06b0b6a106a075c0ef01d600921f6c3d507d945c61dd866902f20cf28b7c54d0e3e157a8b4c71f0a6e051c8a690e922d145b61c3916a897f0f8c25f516b8a6e45728b4c249070e459e0dc81eaa2cb1c5c2a8915b093e203c408886b10c6206c402855f0436136a8b1c71722c314dc8a6915f8496209c0f587738f9e1dca8aec2572289456e0e1869f093e14528acc25f034d455e353837a8ac715342b143f580860fd28aac5570a01183e308860f0b19454e1dd8179067145462a687170abe19ec8a7c81f10a72154429514d8a9a092c29b855ea07f3b6c80d84c9207d452e37786f70da512fe32784bea283450456c4f4f9d6a3d3c2648f4aa293349c6e884c91b5912fe09c84bea28f10dc23d841aa28b153438f855f21b60f1a8a1c1bb093e144a8a0cb8d070e2dea89fc0450bdd0df61dc837ca27b089c11881a6a277130425d817f09f613d23cec7c10f3944e6117823d034d44de89582590462084a89ac12f098144ce78e84c51e0d44c62ab8504a25f15542ab84baa25b16cc2d7870885f309bc17c512b84b2069a894c3e3025e12fa893c6a706f944962e6826d2181448e39283d0a2430f8c25f474790321d1a88fc25f035d4246317879fa1221e7a2d4c0e105990ca62d4863f065215bc147873f1061447612d839f0a8e44621bfc3b906fd446e1dc86a706fd44660e48214a22f178c05e82bea22b1c343614a9b95364052889c5930b890abe13680a3055d186630e86190b190fa61ea83e8a02b09b405182b4a01710dc240841a9833306480a842320154446835843698331094210902697ff10942c983ec88fb11f42294a9ba11a1d2a546caa7151a2a6c5fa835517fd2a6e1a4834d18312a365538a9b151a0d2c547510f8dee1bb4346510d82f613ca885c035220d442613680ab05690a161388284a20f165c1f747978b2e17341ea826d014600d415a879707dd1f6640c87d8a20b089c11881ae8ec720643b14285808e0a12881c7db0ecb1f043b251018af615f435950ff829607aa3ccc7250db11d6612a871b0a9a182c1da80e106b6206c410886b10921dd43cf88690eb2211c87e82cd01fe0404316862f0552169c02a80a3005217342c882b50f361e6440c884f0e7220b43c880070ade0a3c0b6865f044a1bac0d9869106fd43f630583b501c20b2a87dc713078943e62a6871b0ac143de2cc85cd04da028c85f82b3211a1e0287ad0e10e421c223d3c0ab056506c642d87a6835b06b411481b0a1e704e4261432b87660caa878c7430fa543661d790d8a1df00bc1f550ed8f8643ae435879ea1d320743b7c8630edd439e13090e582f606ba871c62f21221fb2870c6a30d42163286fc6a50a8a1b6286ec60b0c5d436e3e58823904a208a86cc2570791435e0bc8261035d435634f81c306c5434e2aa83b90d621c2210cc64f02720c2210bc217044e0862860c56f218217c2140c595050143462d58059080d433e13f90cd80fe432e3c1874390ba1d0a864c045040e057a347c6a70e111a2e34786ef0d15431e39186d2a18b20ec3c250c38ade430641c885b105109f6134827ca17f09a40198282a17b172c2f650bb8b9a17b285cc261035542de12c81aaa16b036c0f781fb048142ce02e805b0012429c858c36d048142be1f585f1215b1f5441dc84f1075429e100810b01b51e5e85387968e771f6439d90ab8f1209fa854c673030a0cf23f2c7e5214f216c3e850a583c60332851c7e510b61e02850c19f0332090284fc64d0d620c2a84ec673030a13ca84dc24b044a157c3ba886b103542663c3876190821d822f9c0cd0fca216c3a541618ed6209442b415b82c200340ad45ef8162036a2b2c5f30aca17ba84bc5cb0be14256357837aa11f02c416882bc8f2b04ac09482408f1b1714847878c8dbb156430f84868db71b6c37686dc8e7f1cfc3ca47e390321f8a841d0830f2d424e375862f10d2424643588428fbb216c3f247318e621f72847c85b1065423642d8796a1171af42f850858036057a41ac5cd21091fee0bd82408e6f1cdc3fd47358e6a20d23efc7350fbd42262d0907aa10f0f741fa5085907217c2841c85b10711e3e42e878ea10304b40af47e98e761fa283fc85b0f1941f64278798a0f709c41425079825e057a83bc82120eb21243ac507382fe060c0125071830205f4012506f82ee05d40124c4d81c204021e3c3af078d2ad60968308954f2a9c55a8353068e2a7a55acaa7189a0d1455a4aa786a20d0c1a78aa6a0db09cc16d82b8a0d71064244841aa0d308a41188214a0cf09640bc81aea0cb1bd437981f303fe0902831c22b04660852830c4c51fa1391e20f84251c8d09fe134827ea0bb09cc2be82ff0539416e82d905d1e060c447c3505ba0b60c3c18d8eeca0bf1bd437681c906f941767d6905b9dfa0c547c148cf869e0d44467505980c6019c1205057808a057a6f9d0571be600a40168e5a9be7415c70180331be5415e0158031006e37d282ac2570789) (ReplayFast.packedGroup 6 0x1d4c3ed51e5856a015439c879a828305048f25259868a47fa92bc5c524ab1cd43e9522187724882929c03f21de0092928d18d2311493e07282a9243949363b387c70791492e2d88418a49305e40d54867857a0ae42f18866a48f1a441bf52458b3e41ea921c807103d4906154837ea47f204440e523d81c603fa91dc8031036158a91cc1c5038e009291bc169032948d61988308a46741d43bd5231908618b2917c1c9223548b612a8562a4571bbc19f52298dde1bdc36c52278ea620fa912c66b0e11488e3068476a4431aac1be921f8c921c2290ec60d0595486e12e9118a433012483d52178e6a1e0a90ac7e90ef947361ca91cca427038407f52118dfe0b7a907c711231147a61ca91e8a41b08641be520b8bb20aea3fdc5570ff548260aa81530049481e3f98830a40b201c26e520380920a9a900c07b02011d3639a874ca38b1a940e591c4a347468c31651ff84aa01ec8fec56322fe06528fdc43908ed47e63c587daa3ef01ec08191f5a0ee158a8f9d0fd23e343ac3aa51ef8472069a8f6d071067d47ae0728478a3d3092429c9144a3cf1ac429251e5836a07aa8f1c06f034d47861fc91df8cc205cc26e51dd82f20cf28d6c6092359476e0718479084618ba8ecc5750611475e07091d5878e46e407f51d3909a18b2433c1d50a451dce3b98866a3a30bf419c51cf82f20cfa8e6c713078d472e0e58522a393182423b51c78b6a10628e2c4490a45470e86285f0a383113405f51bf909618ba8dec4490c63075435885228c5718c4371862aa3771c741e351b98eb61f2a8dbc257236b1c7c1e391b38f9646c64118562a35f208c3d151ad81c611da8d5d075020146a6423862ea34f1a9429151a58c120fe423c484d8f9a21328d1d1990ac546863b587caa33f06ec34b919d893e14528cdd1892333208c42550b5a16a04028cbc7ed0ea9465630682cc8e6f1cdc3eb51938d2e14528c8c239035d463e8c486c5231b210440e5165a30e456e83b8100a28f035c108514387d644ee3ec877ca20f20b440d50fb8e7a206a877c05b00ba0902867c7390ef942d63ae884ca167102427a50af81c60402853c7110a72462284dc1390c9e0c2a847c009002a057a3acc3b90eb141ae02290b4a0ab0f848a3447d87c211f25ffc3e3227521d62a6909a90e7004c859487187aa42ba437c65922c90ca6135832890d700b486748638a9e450a2afc7170abd21862a7915a90bb00bc5ff45a9876a16a242dc3af21f521561ea9106909f0f5487747a78ba21e9a140c2690501212601e90a6904b09d4847427b84d209ea1e4c3af07910b2e1da82ca856309b415842b584da0ad2159c26d056520661298c4c880f0f5c203432d87660cb2147c26b051d0a36135828c859b0ed416642c7876a0b1a222c3d908890cbe1d9832e859f0ed416742c9876a0b22141c26905050bee13782fa90270ebc82a43c5875e0f121e1c3af07850f061d783c08f9f0f7c83543eb87aa0faa1f3c3d507cd0fbe1ea83ee895f0f6c257440387ae100a202c3d7080912b61ed84ac89670f6c25945138a9e144a28bc54f0a2d11de2a984768ef31f3c3bc47cd8f9e1f323d8c7cf0f611e963e787a48ebb1f3c3ae4225904a08923b8c8250ee11fce41287f28f832094409475b904a1d6a3b5c8250ed5001e3e080068f171f043c547538f821d4a3a4c7c10e911ce640c87388ea320643a847fd90321ff2423c849108d1fc642487f08f4321243d0480190aa20023d4c8550f51201e42a88069083218c430481190c620423ffc8630ffd1eee43187ba905b21ac416473d90d61cf2407c86b101d200e43588028fdb21ac3f647b990d61ee23d5c86b0f55205e42088168f7f21043df47b590821ed240ac84f10291f9e42787e68e9f213c3a747b390ba1eca414c85b10511cbe42d872e8fef216c3fb46eb90e21baa436c8750dd521a643686ea906321cc375482f90de1baa416c8690dd515be416856e905720ac2b74829905215ba3bfc8310add1df6417856e844b1df4112477b8ef608923bcc77f04491dd63bc82248e7b1dd411240078e7a001a39cc739000d1cce39980068e5f1cbc0034561849615342b0881d10c6218434c86c2a31711ec229436387620d8a1b2c3b106c914562a7851489b3154426c44db8aa2136a26ec55109b911e62a9847888870f64221444787b2111a220c3d9088112c61ed84b0a31315342af455b8a9a156a2aec54d0ab945d613a9174a2df095c8b751578772455a1fac3dd07e9448e1db9122a21b155c88651278772449a88ec0d7223944d61f19134a30f095487c50d98e3e4362884c5d1221143ce32790f2a30b166485f509f84ee427a86ac3b121a943461eb90d0a12b0ee484a42df877a0b7a243c559090d0ae613a82b8857b09d415e42bb84ea0aea28ec5550a39114e1f08452956b09dc55a433b87760cea19fc3bb067d0d061dd834089770f8c25d438187720e021bdc3b906f50de61dc8378853b09cc14e42bf84ea0afa836c0b520d90c1613b8304861309dc18444c387c6130a25ec3e3097910661ef841889ef155c27b44f58aae13d2279c55709e50ce61dd8338867b0eec19e430d84ee0c32183c277060d0c2e13b830a858309d4160441b87be106a20bc3df082d104e1ef8412882b0f7c20a44c187c61302277c55709dd13c62ab84f087a30edc1e845258aaa)) (q (ReplayFast.packedGroup 6 0x116c2358da71b32368c91985cb0a2202a42234d2f99ee311c66e859504fe311c66e85951a9e4cc43c487d91a074cf41f54cf79a9e0a8c623802d006600ec673846719b533766a782a319ee33746978d351b4a33ac3ed878b1a06311a69ac46719b934be623827926ce16642378de699bb33746f38d2f188e09e423293669a5f33746f38c4719ee00b413f87890fb233ac2328da49a2302942224ceb988e00b469a4cdd9a22311c67b802d0b3233746758dc1014a34bc3c087890f0a1f743a887d91076111c06685f10a66377c2318da51a6b36dc1f54d2f988e1664681c02d04fd33ae66e8c471a22166467b802d266a358c13f80a30f021e243c2908d0ea220ec15980c90bda17c4305870f212216a266ec5cd0b96358c99a8dc0988f353c1518ceb188e4df466e80291a0533ae9be9361188e4dcc6974c47988e33ac9be8d2f88ce34ba623cd4f053e311a699c42f210d34a62d285c2988f4de46818d4519d634bc6a18d4f266234cc9c08d290b9a115469a82350dfa118c2918d3f014609b42c885a507760edc1518cdd1a5a015c2118d390e821d2c419883926a64c0c2e2909706aa0d342998c469a730f5c39888290e5e101c31e84a9023213542618d38a7034da46a7537f819a489c84b537d853e353a9bccd4f053e4de29bdcce700ae365a9bccceb08ca34ba9bbcce70846365a69dc79b0ea24c0a675cd4f19d60a7c6a14ceb8b26353c99882a319d60fac3e987350fb61d243e88731053e34cc66e80570b4a4bdc9a984070cee061c26a85051a7536de6a79331084a10846db532b8d7a4caa9bac34914014dce01d802f19b94dc62c182c0a6df028c0528d55266a36629b6c7e30ef94dae01787db0fa61d2439a8081069a444a675c41f084a33aa9b4c3b907760ef4996c2bb265a0ae29b3d3670b2a164c69753679b4a166c6a153658f5a1dd29b1c42522254d861518d4ea6bf049c397535d87720eec096830ca6b700fc0d19359886a02729abc16b257605860b08190a6ab4ba43cf85a8a69f00ec9a78282a6a7015c0405351801200540ae534f8f061cd497b534d80ae06340404ce18546338299cd33904fd4d2e1dc83bb077a4d2618383050afa4d1e00a829ca67b107c212933ca68b02c41605343814603229a0c2a319cd4cfe3c5827ea67b0a8c675533b8af60a7299cc4230f121f644275337805a169421180570e821e044198081050217141a98d88a66b0ee41de85e3017a0b02999c5cd105146c62e884448f5f46c43d750cba19609fa998c3bb077a4cbe2da806b05394cb62bd801305394cae2cc8283218a425a959c0a525660332994c5ed107e1e2c13e5327814a4c963c4875101994c8e26f932180c2106298fc0ab0ba2111a98ec0a501991dae3d7876b03214c6e1dc83bb263304e4327830ca62f20ec2f8531584f64bfe97f80c88593182c16493138f4a21b2988c3b9077a4bf2987c3b9077a482a986c59f05094c2e1c38b44a6130e1c605530787720edc1d15305a44e0332981c0a301994c062e69014a5ff1d3c3c24aef8412415a571cae515c60e2457752fd81620ae297dc4230b4a015c20352f9806e053c84c8282a5ef107c2d29112a5eb0ef41db82eca5e7137c89444af8c8a049c2574a9d825e057254aca97152a14ac54e52f188660fd2977c11501394bb654692eb8dea1c0c34352e98c1618b2973c39310b5317e1d886991059301662f8c0d0712301262fc38d0726317a8eac71d04a64752573cae7184a0e3c60252e5896e13da971c25704aa28da90fc64d243d1b1634c86c4a5c3196433d462b8b8218aa96fd267086d429e0729222900714ac34b87110496429c1cb927088ef095407184770ac51fc606b825b04291b8e071880910061fc440d84790dc648b296ed0cb05054b6e02a802f010243c41f452d984a24b5e0c88767103e158a96ac1d50d621482939c71124e54b4e07380e9004946e68dc83c8a5a31a641b152cf8e2214ac8c452cd8e3e48b291ec25524790cb6330817306594b2e0b5865909b54b268c686c6a58f14cc2988cc8a58b0d340b4865b06594b0e0f281e71cc14b069608bc10a5a2b6a960c52b0a722b4a95fc18509ed4af634b918ea577196433e4b6382d205ac5b152b9826e04cc12052b7807e056295ac71723fb09448fe52b38a66111a958c3b903920902957c1c906fd113e0e5844f0a454ab603d9236a46b417491a52ab85220b7a8e0c0ed23814aa60fe8794a54f49e482d52a5809605723ddc3c70f761f12951c0b12541495e92b83eaa543176415e522f873e48ba8e2c54123894a7e0e49126945f0d0c517529d83460a9a918c82d24614a6e0718247214e4a6683b80fea46748cc07f529784aa4a568fa8100a52700f406d50fb8a9a05ac87d8562a5230154147528f80f60652946c5e1057d4a2e0a2824503d54a2612590a6a50f1bdc336867322521482942c6f7213e0cf2941c03f01394a060be833888ef11dc93fc7f1104149f617890d4a4f714d41289272a4f304b41825277830a13d293ac17b09e949ce8c49271a31a1b0a8c7c711231d49be1f183e10a3d49b6228926b83a6148a934c01502ad48160a58eda8fdf48143f7526780de0402932d197020147ee30491faa4c7011406d45618a721582859c17b21654986177833ca4bf06ec28a521588f211dc2d29215088d49760de8362a4b7) (q (ReplayFast.packedGroup 6 0x45522e1c2570e3e0f2486d916e8adb4e2c1f544ab8e5e12ac4144005800a349a258c00d1a6512b637987012741001600281dfa7463772002cde31b5a00140ef8dc68503155c2ac85a70b4a35348b98db083bf37b42c993371ba200d42628ce10fca0fba002d3371ba200146e340c78de6155c38081de800b378c6ee8dad006a37b42c984c507de1f443fb856d0ad21bcc2ab8701014a172c28684ad096200146f893071a96031c67f81a3086a077e3438506818f1f4c39a87db0f161d2401a8593084a4d8c14085c3018e020438a835326ad03ee0719296818f077c07d9345018d36f62ab85591aa245cc6de53a5822a126a9d1c6f30e0210bc9d0c68722a94e7e2ab81a3086a140a9cec5d90c054e6e38d91a2a33346643165399806609fa85fc595217d33662868cd8a72f04b41855395808241ea9c9d30324b621529c8c67b10a620ba9a2d34500fd4e3e8a78680a71b46048c445f38be6111a9c5c7db0ea603329c4c04b1a654e1e2be8308829f053c3ed4cc38aaa2c74661852d19914e1635e81e715b54e0e2aa8559017a178c22953818d6a15229bec01301b54dee1b383a4a6f3155c2aa8559082610542bd801308a54dde1b383a2a6e74c1c369536f825a057290ec0e524394d9e2ff849aa6c3092c9a5d33d23114d163a78744a35346a41e453418e36461c99ed1990c5d46a68d487c8a67304bc26153378aae155499ac12f09794cc61f190f2a6371b441058548a60f167c90c52bf80c21052363c7110d8d4ace2958b16a4671ac40ea837e9a7f165c69f51c780d6471a855c54d0a6a157c848d14f0cf9379e393868c8d1f1c8c3474ddfa4aa170a6ead2b92241374e02c828c99c302946704dcd861637062c182be9b6f1d448554db586ce445a6d7c6a50a39369e16892a09b4b165413f4da3a42e09fa6cfc4731af9032605280c89b3b072c2924d9986b60c326cbc5a700aa0a326bec0a51ae135d62d2842300ae10126b8c5cb088935ae35386d49aab169c9484d1f8b4a108c2e2478f8f1e1cca0a7c765029d342633992be99cf00cc0168df88e6f1cdc1f74bf58b361d8e01d82828ad71c641e288590cf90be66a38ceb0ec635ac6848d1f006e0c6408f8d9f17ea0be43c0936705050be605483bd076e41fc0d882f90ad619141478d9d00a2015402c8ce71aaa365a5facceb1ad602a41938d7c8ec72fd46a38ceb0ec6344a690d1cd0e7a1f0a3b1cd7519ba1d8c6b884cb1a4135c666e87631bbe083498347638ec634926aac10d085a137c20a8cf589160bb23b1c59b00760c6408f84cb05061e043c4907f0ec64c1c0ec820d029a374c0c380a90b4e3614681832719ea0a3c01e805100b236d4086842d0139336e2cd803b19b5346e3c58d0499b3049c66c4d058b3600ec13f4cdd8b3600ec66e4cd98c8a12c25facd931a8e33ac116823519b23414107831501522fd41938d069a332d145a38387158533666a38ceb19b233ac6b5831507724c446b98d5499b30ee466c8d711a360c54603835d1a3135c61908b4c99b3336468d84cb08d635c26adc5cd0be1336605483bb062a366468c84cb19b20c9c5a14cd999b2166c01d83b9076e356c6c485cb05061e1441d85f1168a357e1c48b4699b333646b24d5b9ab64cd46c04d5b9abe11846ad4d19a62234626ccc315077235ce1ae8b4490b31f3442c4d6f8e3219f46b6c8590f9a0f223b0c1510ec21f5c1f74bf587720eec1db8bf317ea0e1c5704d638a1a12c239fc73f0fb5353e2b582f899d733ac6a383b9077635161828307001a15d483d4d43a0fe0a32675cceb0b3636a269fc3ef215a17b266dccdb050534e61a68355188934d60548d2f850e0a9a685c055010133ae1dc83bb24f233ac6924d03815233e61438cf780de0a9a677c00d002a4bba675cda900764c6c6e684c919bb09fc66dc7890fb20fba66cc3b9077a17649a24c4782264bd2054ccd9188e336c01680a919ba16546a7933119d635b499c8d6a99b3311c66d802d015233742ca846508ce11542318ceb1ae634146b78d710b96029413f87810f121e143ee875110763362675d34b1a9d336e6a7934b19b53386286844699b702a46708d4e880f43142f6412388464d4a054c0a908ce048a1d6c5ed267e20fa091c123015233dc6238cdd0b2a353c998845508c609fc1d687810f121e146858daf1b6a1f743a8883b080d336622380cd17bf14cc84b43ad9a9e0a8c0918cf7188e33742ca827f075a2f7c66d43ad988e33dc66e859504fe1e0c39a87890e8e169421180570b86188c1d6807e97bf1e1441d87890ea21e043ee80a908c6115467b8c4719ba165467a8cef080f425c2e592b2875b03dc97a4123824602a467b8c4719ba16546a7933107760ef41db8db90b4a0a8c67c842300ae4cdc13f87310f121e0c20287470e6a01fc2e285c30e2a18246ea9355085e2f7c5f1834b1b11048e23280a9815233dc6238cdd0b2a09a46a79331075a340c037827f0f021e243c187310e8e1f6439a8ceb19b2365c684937b26ee0f5c2d2935326de101c03f85c5049a05ac39780f90246049c3bc880d2595340e67b8c4719ba165413f8cf7188e33742ca8d4f26621e243ec8d032682353a054ccf71a9e34bc9a08cdd1a9e4cc46cb85a519b203046238595075a108c02b827f0f021e2439887dd0e8e101c202935300fe09340b580e308da) (ReplayFast.packedGroup 6 0x481603484e7083133161b4830a964730fc5918cc5240a334aa00c251280149660b49258a803196c9ffc7172122158a9fec70d0cf94fee38b93f984a2158a9bec00926f94fc69f88b6906862e329fbc7470f3543460fa80da8fc71e4c3f190d0a7a7002c9e953f597360d545bf53f386da0afa9f8c34706a22d6a9f7c14903214fae12b93eaa01b108c212900ca7db45bc86d8812a7d71c7c8d98812a7d31a7c88353e78036036a903d207169d4e3e9c78562a7cb0a4419f53e38522473a9f0c149159d4f7e3a78790819f196c34040cb819e000c06553dd805e01fc9edd0f1109d4f668a78562a7af214c42246299042211c31442dd85ba18829ead3d507260e145be53d596da0e345c753d3802602729e8c13106114f3e03084169bbf377c1f553cd8b9621c29e5c24b25794f26428867ca65302e415e51f78b324ca287dc25121f544be12691f688fb176c23e4bffa25e2ffa438c59710e11036335840c8a7b131429e53338a524cca855c70d21554af629592bca6ab182c9aa523580ce48d293dc71124f54ab612692aca3af094c8eb52058a7648122b0c38d0ac120561258814a70709549c153c7821a4a4a6b1c4c71ac50fb62c983ec8d1f0ee434753c5806a0fba9e1c597212d4b1e29692c6a427094c909514584aa45128cfc531233d218e29888628abf15342af4d018b3634029cfc181273d36960168da499cf00ec67352e58cd64b92227c543089d473612491cca2170f54885485d87aa21723d3c26d0f4d204e38f8812a78304f42b753bf874a4ef61d581c9070133862c98ce0a777028c2e682b2a77301249dbc20b02bd10362c5858920e6009420684f4a76b1e540af53b3807e068c0ae47638b261d8a93bc67324ed4ec632d832aa75f462493f8478a75b072c29053ab863e384a25ac6a909694ea60348414a74f08c41148210896b072c25a85430a414e8e2d68416a7430194120539f852e0cfa9c5c15d04210a362d3828c95cb3e3418c8ed0918b487c18548c3849e064240ac52d23111fe646188c50b1914f62868cd90a7a20543fc4aad95ca4e2c607814515594e2e0a58147151d2b9652d8ae502922c128edc60901c61f2c3e4875b0fe6211c8ed81008c2f185c2c6538381c24a648c3537981c6182423c534f81620afa9a6c25d07a14d163049340a67f41bc0d3533390c248fc2ae5255849607aa91dc255259d488e38b92baa40f1c5c128923b25950fb620f83ec9ac704846b151d982424be289cc207227d444e8818150a1e7191462c4d7586ce0ea2258c09b0a0110fe2588dad222600dc2ca84b1027a36f465b85570aaa15648a48ddd07c643cc25e912f1aee046400d863d0b060c642298dc7269e19dc2828501087e026c67f443f8b2a09a41eb805705061e04398872f105210fc6ba51139a9604f46a88ddd05423572258c4b10aea44bc23191128963118c25891139bc6131c6e844b19bba155c2aa84b10979372e015934c9abb1bcc2ab8701227235726e1c113227d36fe20e85009b37081c9314d61840e056a6aec6870a09356683f87409aaf01140ae4d4d81620af2680c03b07d515be2b7846b1a0134de35d83e69a63107c6d04d01800a345a676c1a3226131661368591266515be37d86f30ade1b4c693856f000a316468b823d0e020a7c19f92190aea34040248cec9a0337c46f186bd1b293166693800518b2378a678c12d23b2486262cc701009208f462c92190aea0a7c19f8d1719db1bec11b820707560ea417392630bde006c668c3090701316637987010d0e345c62c93371ba2143422d8dc698b308bc37983d10aaa334464a8d8d047a1c042aa834b18b20a7c19f4cbf9b8614346e5456f800a4c1c9868d00800b001422c856f1a4d1e5e2998539197d15be6f8800508ae15ba35dd255222515be22a93830d7615bc6b08d5707aa4cdc6ae84c522161f4c39a93831bda33b488992f7083a4de46ac456f88aa36b46f6933719da16446f1856f0c7a374426286450f2e35dc1ad939699db37b465bc5a70b4a36f22b7c03507aa1734136856f105243043a787d1260614ec88546bb88aa37b46ee8dad0cee4e0c21c8cb71ace1aec6f14cb78aae107420f842526f2141c0d18cec8d77173405180350b22152c2aa855910e233c41f586bb0d6e19543e887db0faa42343a9883b26020acc98193430bda0ec4299853901c2189465b9207244533c62e6826d0b220f541f587d10faa20a441d85b90bd933a62b9921899bf006c0ab4281825a055a002c0051a4e4cfc1408df11bda16449a28ce9014a172c69b8cf108c634c46a68cdf273e34f269bc5550f121e143a893a099e337b46f893450b2209fa674d3451bda37c42c88d3704fe37b46748cf1273e36fa674c7890fb216442318d9b19c31094427428185024e2c002933f1be2172c0528463050233a49a28ded0b22155467087db0faa1d4c9d0c83b019a17c40ec93808503001499f8463268a37c46f682811b5a35366f68005267e37c42e580a5268a16442aa8425109e21c43ed86b50ea603340ec8548850316441408d9b084a213c3ed87d30e921cd488986771b7e44c414f81871a1635329c5c2a519e14dae212936aa6c70cfc184534588c600cc9a2531b8aaa4c6a9a2c035005234c4674c2a519d14cfe23480049b63176415f4d338b2a4cfa670c6f30e021a1c1f58ddd083a)))) (q (q (ReplayFast.packedGroup 6 0x541e0d381ad02f61402a4ec34d29392c1e127835529fd296e52d8b06aa0b4ae425e5503a86e170499e55018b8218ba464c257049e23229fad3f514e549560dd852d24a953fe38e83c8a98f1964a63473b8b361cea74cc4211d3153f61398271054d53ee38f91b3a366436206acad5070e2dda068c0d101aa41c2a09d1572826449aa7cc71d0c5953de1ef83dd086d298e52d824f0492298aa7ac697037614cc28a53d98e2e4f6491154f3846208e405f906ea7634ec4a78c21f06c553be29a9272a22b463488a54ed94860e5c51054eba1363422a74c059051d539e1a99410a9cb102427b4b0987160e3458454d38e32534aa71c39718d95386386825306a24b9c42cc8592575537e60d8347189d318e34b8c62a9bb095c2b154b590821afa8bcc7070e0a52d48bc829ca16713ec85954db827213024f7d4db13de29041a989e893df0d3c1a889eea9b72d5c510835513c92f3e1a8834b179d50361a18be0945f28bca068a40945f28bc1a8834b143928be5178b56a9b300f404e53af8e224eba4fdc9fb07260e544fa49fb93f60e4451354d7882201b2865d0cb010128b632c8a2c95f30e3457c54d581ca0b3a730cead00663982a69c70d193553461d893e8992f1c5c38c8c9681d303a403654b580ce52d252dc2570496094452d4c1f984a30842958c1ea99f2a347ea4ff79fee3f8c2128e36994b14b429b8ca4a813502460b54cd8b5a104aa64c5712991532e00b801300120a5c838806c98a70c5c7c1496782d605a462948cf92ce233c5ab83551165259e4b389a906a622fa580c38507220e4c5804f4d8b4e3d32583cab1048a2c1a805d00b0b5a10da0f6c24b03d953262b98620a98f196c62b4add95ba0e545ed54b58e0e1be438286f12969531680d904f083e40aaa61c0af015a0902858c7070e0a52aca3390b0a983002400580f4a97f04d41b48304a97b019420b4e418cb20fe472084dca977177415e54b981720902a5bc4fb24e952d6896829ca4a3092c928461b8cb2186aa59c173295d52c60098416a7d315349f48814a95f14b40dd8874a95b0d345e7467fa7ae19faa55c5dd057552260b5865906a65222a54c0470bdd529e1d5837ca2c7460410f814722c552961a28b5aa71b1c449c654a387f2158c93f91eaa94302540bc911ea8c714d4a31542786a2509aa4fc0e1166545fe2be85830c411dc60a28391048a0f143e387cb0ece1dc48bf549d82d2196c0b05499869e2d5a985d49926162b0aa4dc39111ad52661c88385158d4ca61bd932906f9504e0e882bca8231c440a2853928251dd6a088774a92f17fc36941eb8a7607aaa4ac42909ed524e0dc838b21fd4e3612881490a6a4e32a48c2512155523e2e98602a91b09cc13b833aa29f453c33f5413848a462440f881d0ece1dbc8bfd4130321186e62f8699071e217c36146178c36185a0c7d17f031d522e1cb8ac8a91305240b05487852601b2a19c343286552162e080cea9070f8c1ef89291a12240a196c32d10a152060228158a8ff1bc437f947d89fe1a32a3dc4f309de060c20b547996fe0d245ae547787c60f7c277547584ee0f8c327858ca8e722b4458858c928725044a1858c926f24cc49b858c819f0d2c067518184a2051c8c0914ca8e31a7c0e18514a7c33c542108f0a8d074f845358a770296295233fc6830dc219faa37c1cb098151b607a8240a8d71504291546982961342a20c4f5288213baa33c0b5057951968908524a8af09440b494568fdf03940b987ee8ee71a5c0dd81eb8d861dcc0f546c190a6210436047ef87f219843f7546387264fb2a30d46106aa0d44535546194e20d4c5a3545f872a2b5293dc25121561b9493d51cb8a8a472a0b0c1610cf951761b382baa8b71c5c2b154598036005407a5457a30215721a0c185068151560a28397251214e440f881d0ece1dbc0c7821f24a949461cb81ec8d8f494436354538e2e4b22a28c17309b54b2629c9289072e4b229f0d45127c22b0aa28c145028e2d32a27cbc5069a2d928afd15f23111b0636086e50cf9513637886ff0d0d512e1ce830aa8931f8c6e954478e2214d48c447ef8fde11e2a22c49f09b5510e29c839527d951060bf84c0a717006c0e3938aa87305aca1c543f82d24ec2399c7430e6550f6291851d039e4482a1dd1a1118550e61fc865909b950de38d8562a86b1c6c2ad4ae595ca3c5aa19c39127d54b76562839516d5390611184788f5f1ebc9624c1998323902782c42508463c1203ed2dd00f950c601d83eea85f0dcc120542d9a9a3de28fec71f23f950ae1a78349168550a635e8fd8a84f0e449f6533f8af215dc99f542583aa07342605423830a0cfa6a1cd430f01508600a809ca83f395480e842120591cee01d873a9ba716ac6e94cc5826a3312a0ec8110f891cee39d8d00a83700cc6db9342a83300cc6db80caa147428c2234197806e09fa0c9c1970436064aa0bc1b9282b052c8b15413843e07aaa08c7ad276107b629c928921d207b22b0c7110ac1503e2928548a81b28a41a38a20865b1eac196540ba8162d5c5fe834d1531502ea058353068e2a92a05cc5b068a2af2a04cab306a63272717cfdb1c5e10947dd5407856e0e92868c0af21a14e3e38b938ea80b150436950f183aa0e02727d0f10109391e02a93dc9c83393c7238e409c97392c72b841f1c89500e0ea81cb0751) (ReplayFast.packedGroup 6 0x56feadf831906423e1aadfcec9062a3af2adec4ff2b2d50fe29b85c2a6cb05a49b2943eab170d2442654eb8be2420c8844b098e52562a57bd4eb21512b8e5718b0116122bdaaddc2f11ef548962ab9224ab73487c18655b789da106a8bdc79502ba057c0cd917aaae71314a3d534fa0d2418c12c92b1269d51ee2cd93c4820700fcab940fd81fa087408146818e2a1f1c3e48853108e51ec34055b5876605a43bc47ffa312134c3ff881cab6711b436c526581c649949bc4517a31248fc28b54b38e2e52ca9d7c60d275d1eae1c687aaab631ca49a655af84ba0e8489154b9857202d4a5c55ad8cd21a32ad5c60b267b1c6c99e9222ab533f4476255a7a9b63422965c49f2595064e0c9924d849e4932ad2c59504f9568e7c583191d9d032e92d80caab43166c2ca8fb8a0a7165c2c99052ab3f164c797555184ea5542acec6690679566e33491ceab3348e41075597813606b2acad08d0f0254b23c7c78f1aa946868d08190880f1664203952caacf1e5401f93b502ba07cc8505555849e094c4f653b18e2e559a3f7c60d0fdd485e9139302a19f09b4051872e809b0134aaa485b84d6433a3e2c11324c51b06389835110b61f1c36087c48d8f1c443634f959d7a13247ca4d438b2a369490b8d1e90a3350c13f47ab868e0bc432d86990f5621449fe47ab8f561ee49d852738a72092c93950dba446436ca7f55938a5e218292fc53124bd20461ce91268dc31b8436f849f09b61454402c811100956461de861d0e1156260e99588aaf700f4abd41a984b206a2ac7c5c10cf556360ea91e7097e1ac41be558b84c20f42ac4c1cf0049479e0ea91e68d5b1aa4356858cab0f1c8ca4b55858096421a66fc00b19bd560e02380daab034bcc2be93228fcb00d4aba87e507d555fe3198708a64710b4991557d807e068c04e55758aa6153caba557b81660092085c0af2986428408594d8aaf3005489055778aa6153c2e58440aaeb02942215573825e00920dec73125f5029e84680a7056a06f4397511f802a0a5c1824087810e447a9b5c5cb088d490e2d380550fa24dac83f9290a1130134844408589fa021226ed437248613728e9c0e523a51dd608e811b023e1dd29f0c3bb0cd21c2282cc06b2ae53d7e33386869e0b416414e4e179ebe3d842118e169c17382c78293e0aae716d420b4e0b9c22382420f8e0aa51b0dbc9465571a43e0c1aab7c64b0c8e1c2242cc2530e3221641e4556d8d4e0e02ab5c6970a5e1afaab4c7110a6a1a64938d2710ab546560729194a3671c7c8d955678f96208c91655658e3a46caab1c6650cc61632ab0c2530692493495651b984a646e4080528f849a4a3aaafd1a129fd488e38d922c9adb1c5c1a88d6d2445557639086d2a8f71ba431744b986aa4362042c66709e9020e25c8524800302140008082a88315c42ba947b2882130400a8416aab7104ca6695598b621c22aa3cc052a8d555e2ce9086aaab16848435043898a410aaa9c15502a60ef40758241038e4822aa8c27305bd553e10a81c708a519fe2e0867f2a01521e0449486aa9b019420a554b871a0e4c6305549a74e06aa9ebc253078d43762e090dca5c3170430593d725c1551e63d838518d11e7e30582cd0f3e5402aa0c60b0c5a1e7c16655018e2a54028e9c60d214e474c16653138aa60ed430693130599211630487150b8218bc422884b100e5502aa2d1b901fd53c62e094f0aa8705e40d35099806e0a0c84c814caa831fcc720553f97062d341c28b72aa47548c80f553d96922dfc1c98b9caa77038c8ea49139226245c01255358ae215ec30154f1aa5e18ba9ebd3d70c5d357e5a28d5f16b14d3e9a79535057d1eb62ea860286571f1c3e187ad0f7253c419555038e2a540aa9cc2a3034d54de38c91b384ae46ca8e9c7f30f450f0e38e91d3078547662cd84c923b154d605c8214894f0f6c22287eb0fd2001c253877ca6c31c6c9b05533a092108c81455318e361c4464f552fa7ae19ea91ac131246921be294886e85bb177416e551d8b365472a69c71729a5325e38a8c96a87f0d34a1f51eb8c1a47aaa96c5992731472e35291caa84719cca1152e582fe4b92227c6ad089d4a7e1cf929e89570f6c25542c9876a0b22888d4f72221402ea7b900aaa573a1c740841f1cfd5436a869436a74712049d151f9a3f246120c7c251031d4c560199314aa53273c4e9849f138d549e05c8373026a075aa92c06127452c166438b050a5a32121fac59d07e9548e82184c91dbd545ea8b8eb2a3331c6c8cc943498af05a40b58c56a3371c6c8cd862c909b2134a7f55219a12141216ec5af05b9547e8ae8b7ea9f32dfc2e18b96a19b16542118057219946ee2d684810c41035606a8b88a36321348dd4dff9bee109473f4dfb9bf6107c6ff502f884a10848174e4d9706170c5d6484d909a53e26eac0ab23611c1e2628e4c8e0b1c1c3828dd4a19f01648674bf597ea47e4680551d8b2e164c796551b8b2a16642cd901c9fa33ef42648fd0aa33381472284c91c99545e2648f1eaa2b1424280817b09ed3bd6756818d1de9433601690cd0505544e83781ae9c9f213c0178e4e9ce7015c02a8e72a9b7193ca6d531581464c52a88c59b2835543e1a585c294c745745384387870e2dfa52dca6314b5543638d933ca6971c6c9a5550ba4fe429aa84c4fb21c90e1e565838716dd)) (q (ReplayFast.packedGroup 6 0x196432d899eac7f0de41bd82272c7b1bb41e8563b939634244c45639a2ba243aa5ad4b51039512ea259122ac6f1c7c38989daac6b09641079633846206aab04c713237157d61d783b5027e256aaf2c0dd2c110fe61fc91eaa937182430593b79376586c4ad495392aa12244a95029873a2c227cbd61b12ad3e3e0dd95f49ee7182c4de4f258546454a790c99523ce272a78cc0a50ba20ad2775c2370e1133664b08d0912dd1cde01d859b0e6e3362580c66906752b8e09f8956812f53dc1528096935707241bc40979356025c1ef9029083e41224d5c3dd202d12bea4d88fe88032b8c5804097895e0e0c04b8589004615dc2c2857f07c226ac775839f0742472c2a3830b11fe24dc497890f08020c449f6852912493bae775897b12da25ccb158535276e41124d5c097004600440af962b1356239478c88c11e3b026ca7b4f19ac5625b41ee81450e763b2a775c58900460f741f08fd506223e6481a9017061634041ad83670fa258cc7b944af895e3fea773c711295d12be47f809706361cec1ee8fb488030f841f18f971f2614347c74097803e16141f083e31e323c742578ee7012e3bfc47f82bd057e04fc8f38393072224bc4a588d70a1a151c790409787ba3c1ca7b80230032007c0088401006a00e47348ead040e498c489809702ad100679284af1dce0f7c78883e31e3a0f8478c83dd1e0e007c2c283d310f20af415f961b23ce0d9c48e892f1dd610f421d8400a267188c239849a9e4b008c1ee801107c644ccaf2815f04163c82257c3df1e220f8c78e83e11e320f74783858900460f4c13680ab0ba23c943cd910906b60c2c775835d1dfe58d420091331e424edcaf24401824e0fa43e887dd0fee1cbc2228401095d58d61ee8f0729ee007c01a80391cd23ab410393c69e4b0f8478c85d101560f8c78e83dd1e0e008c3ec87e9088e14347908f2507d60f9c01a95e515de39a2792c59708d23c921d6c02d0b320eb2a7bc3dd07be3064a7b5633a11a4422b18d24319c14ede0118011276d58be0118019003e0044489562d8cd2379aa7bd4f7122d4f6e9ed8080a9d316aca74473f909e1cfc6e9562b87ba0f8cb14d0171db2132481e56278d0e589637b86d4ac470ecc1da894eac431074a3b849b2be30ba4487547785ce243a45fc541117d4a66070923f84aa03fa8d1c831233f208c2ad499d84aa4a648c448ef8a72092c388919f247e46223d7c7af133a23ba09fc2e3027d27761ee83e101ae151c23849d984aa466a4d6c3e107c606ec0dc892f23ce242a463c8c723ce22ea4d4c3e107c6263c8f389ac934f262c68489cc912f225c68488a0934b1c5c2ad48a3913e14dc294888924de228a4d0c9a113b21c6c4ee49a18e2a1c5c4eb413f85c204fa4cec99d13b5267e46e8d0911cd267629689d4917f0f841f18dae91371a64af848818c124e6a3d7c7af0a6614e44e847af91d614ac47444a382f613c21ffc4f90cce51da09fc2e5027d07ae0a581ea827f269cb0d899d11360b0cb10849b134a1c6c12a806f0c1222041e983dd07c210743d7867729ee13e427f8563234611dc4d088bf133e207c40d88210bce01c403a88010fda41d44239379247a18bc1ff80c1014a16442e286bb08e220cc293872f027e128c26747af883a269438d82550c1222041e989a90f5e061c4bf89a10cb2158c23b881f1036208440387ed20ea4de491e8057014a00a40408741133e4b7e397816f0946136a4bfc3df07c605ec27d84f08f5f26a420e89a50e36095407183dd07be0f8c45f93fb103620843f6907526f24b7c28284d51a1251243d7897eac43226c4d3961b133a038c4d2961f84aa0404b0ed0751042488a362c38f0d89586e30f961a8dc70fe437191e0ac370f7c1f080f3090d586611882290425585e7eb84251c5558561ef83e10c26121ab09c5890aee16142bf8936a4df072c9375611a47a47c490e560987be0f8407080e32c11583e1ef83e302d205acb05560d8712457236ec0f30db9582e4c28d09138158264da86dd12ad4c2612c92b095c70e545714b0195c62c0498454ef871253bab03c00d001607e40eb5605ab7e3acc18b8eecac0705e4b00d5fd067d57fe24194c0abfb16c43399320abf71b24a9a55f9a1420842afbcb770f562d92afac24b0a5a457aaf9c3890d8957c629c824b231d57be39085030d1957b62d88667264154963099524abd7174c2ea8708a8db530ca3654e7872e539aaf4c31b1ff550be198942eabcf1c8434655e38fda47aa09cc13921392a9655295e306920d1460b55e59e0e3c742648eacabaf05fcaeb551d8dfe1bc43464f0daa36547478685911e1556b639495acabc72a641a18ab297c30d145f055e184b2554c0d555df8e4a35aa552cbfd154a0d3c62555dd857a0ae42f0837cabb7081ca4055d98af6114aaebc66709e5575601c83ea896f0f7c205817f09e612dc2c655d3806a57462c985a71bbd573e73681e31d61444e01c84cb22260faaae6d09b2151572e0bd866709fa13ca8d2c0e3234a572693f9222a8b70954a2d43418ce60d0235dc4250d763382ad1d5a31e1d34ee69d9300a5f70984aa146af8d5e0e02254c05707b61cc439784a925f51f7e02b85a507b600a42c8826d01461734415877d0fbe1ce425192faab8f16d4854829cab8b11ec9d455c388f641622f1c0bd0bc60af2ae0d56f0981) (q (ReplayFast.packedGroup 6 0x14742a185250616057c792913c92af145c01180110a0a0574b1548d9acc2145c4a58535134a209c3e6964f121e04fc40e884110461c5c454855311b21a5c49748d984c21b0c1c183d10e56590a454c21b2cc20f841f188d911522664afa89a713b6122c24491e70e1a275c4d789d1293617042a78697212522a646c89572c3659844af848d0916122445489df136625662e095aa92af598438b88d92c36145c10d83e107c614d44d2881f1042214c4238957091612244d4895923ce58ecac789d292b3086cb30899b21ba25424abd6610a2e14d44d2881d1082207c429871711b21a5c3618383012e1224245966107be0f841f195150a02194c37786ff1a1219ec9fe848713020d2c11583d1121d236628b821b2cc20f841f189bf132226ec38691e70a9a14d44d289b9103e206c40e88230d2e201c429880f108255ac46c89830cb2127c4aac4db043e464a46cc70d0766196c33d883127fa18941a595f11379145e10d966107c20f8c28b89931392479c38689c30a9e1a5c4a98955136a23644e2495592a627241f183e10436264c8f389c30d2e153cb30870d0a2e271429589a51036209c3e6882d0c1a255c09f964f12d9254e1d783b515c5201632d880491af16240118309253d22761ef83e3132a34244be4893acc20e0ca0a88fe90db1bdc36b44a5abe646348b7421b843621b446b44759f2a3e2a10dc21b094a49bc23a89c513a214bc44e4475894a49bc10d96611126270c2958475130a1eac4b64893a4de598410d870d0d3216241ad8023003e161429a88e308ea04fc18682c11f363ddc1ae9270900b0d34a4844a58a4e598410d870d0d320ec42a18475094a145c4e289850a9a224a252c5270a86201423a966104362274252865b1205129629389530a9a1c3434c84a492a7238c487813f0a4e1c3434c83df07c20f8c302895312aa121c11c855b09ee207437788410d860e0c9a64955acce3dcc4aa4953abe2238e34c825729dd227610d966108ea262c3d58972900b11d410d966111c622744e689a713a2262c44b88052b25227610d966108ea238c44e89870f5625ba471c9cb2cc2086c38686990762145c4e28985112723644da919f0f9620c43068957027e0e244494475acc2086c386869907620f7c1f18d09139611d428b89c511b226d48cf88310c1a255cb06813e91b3586c246848b12ae227c4e392230c16441a23ac3df07c634244e5966104361c3434c83b107c223644e689a713a2564c24f87c1206640944188475293626ec24589d691b30f7c1f18d0912522276b30886f125d086e10d894a91270d2c409486d8436598443689c91126276c38b824b231220743b7949312f5224e29b89da910b0d6c1d4486d871e1a6493996128c37154430d421b917e086a399c7330101145eb3083df07c6224a10dc92f0436584c49285ff07be0f8c28b85470926025c8a595148a2f14a4b30886f0e2e122c34f854f07620f7c1f18517133e238c4738d0911ba543c09f88d90c1a468a28bc51722da04fa28bc52904965984b2b881d0ede524c437848b129a598438b83b10a2e260c3068cd927d1145e38b83b10cb64fa4306896a8437086c49f44a58762468a10dc92f13420ec4b3083df07c6153c34f81c3094a269c4e2949b105a20c43e1884310161f044428517131634244e6849f24be136c475821b2b5e243ca7f835112e5145e2a789a1293659844d38831101620b4421886d138a225c4e6949b113a125428b489d914a126c9db897f11960934ada4897893e5142442d49b0912145ea8089ae894b2684b3084a50a2e123444286090c1626d44aa886f0a5204fca878982910b221449248938cb2196cb0548859342129428b869f0a9e0ec4294855b2cc6206a32bc81b0ab5145e34f854f0762598444f886f0a52225c32d8517105a206c4d245178c12182c44e961b112512960e1869f0a9e0ec4b3082552446206c25286592666145a252d2231036153cb3083df07c612944e08d09130a196c28bc82d0c12182c7cb89b4894b488c40d880f04aa153c35a85290a2e14542528953110a195c32d882d0c12182c4db961b12b1195e9118821108e206c1e99641105a18b49a086570b9616f48604953a446209c40d825507be0f8c4a99641105a194c27b81630ef203840719150ac83182430591519306586cb204953a446206c12a865b105a18243058953027e0d2c86d49538cb609544a985c122a1599e304860d12b958ee1ef83e30cb2196cb1d5665822a53dab31c82d0ca60f7c1f18097092a5452b30c5890aee16142bf8942acbf49fc2ae565da0f60a9ab2dd5af121d59661ce9122acaf1c5c40a5655813a53dab29c0e301c2238cb0d88d8919f56bc46752e18e2a4b82b28c39b1355593e1c98351102526064c085c1131933661ef83e30cb2196c66c564d8b1215dc2c2857f07be0f8c32c865b0ff2342445a564ba55e1bb49a65649872623fab23c34b12c1590e2c485770b0a15fc4a19643127d59163059502a2b302548ac54a38c1a528aa41c6ef239d269e1ef83e30cb2196c4d349cb8aa2153c4e553b781c603849db48c787c20f8c4635167871e459a4c1c3df07c6260c68489b6912f0f7c1f1889690eb092c8c488270a9a23dc1da80e110ea56d40b59482ac8723dc1da860b1062196432d9482ac830f7c1f1894f1a1225624cfc3df07c6) (ReplayFast.packedGroup 6 0x87e072848d12d5051e1f183e123ce064409f890f0e52007c0f48147043e0f443d7826311ca125c1f38891044203849db895f0e2221d224bc19102b31ca40ac43e7827e243c00f81910e5207a40a388e50b1215dc2c2857f2c4626140b4893707c60f848f383e713aa52bc174871b13bd0f9e773892e85b719a419f421f921e064439481e9028e23941f183e123ce0f7c487801f03221ca40f48147043e34244e5838311fe0b9c497894b048a06ec299928b0eda583c4a9889f2bca1cf210fc98504370d1447f41e987364d320a3c191121e1ca40a381598cd21a1a0a3c5890046061c0088159027e00641ee857f07c60c2414e8f4f03d20d1419388db1f2a051c75d41e98b12008c1848577030e00440ac88dd12c2051c75e831120f63aca0c8d66103d2064410d8355043d086e1f183e10322479c16d81e92c260944b308717043623944cf83e72122157a10dc9250322145c94f81e9030e1624011801107be0f8c0ae83092a4258aa0c8c2db03d2584c12896610a2e086c4c988df092e22fc4cb85290abe207c3b384d9032205244b144d983d2145cb3083552cb50b6eb3096130e2e07a428b821b05b6264c8a688bf103e265c403849723020d34965889c892f07a410d816902d6227216dc5170d4e0f8c1f091e72cc2584c38b81e9030e0f7c10f8355092e458c8c08163012e14141c184f70dde0b6a24bd66103d20d54b0989c30a5a170a16dc5170dae11a436a421f8a2e007e487839d0e4a04fc353801f0b0a0f4411382bd06fd07a624b84950a2e22fc24b841d0436598400f858507be0f841f181e90a8e249416d887f1332265c44c88bb0c560afc38b852904aa25fc81890231eda157c4ca85d1103e206c32c8807101e136c10f85150d3618a216dc1e90a2e125cb30801f0b0a48bc15e813f05b6229426c897306a2216216dc51703d2151c00f8585245e0af409f867b05b6233c2e142db9bc6007c2c28517245e0af40e4839f0d4e0ee412c88d7269e084c0bc906b0dae0b6ca41467b8a2e07a400f8585245e0af409f8257124a22fc24b821b2cc214a4463897f105635b44b841e98a2e22fc0f483e71386239429689c487cf0f9c294853711d10f9e475853113a107a628b88bf2cc207a41f3867b1196145c10d89990b9e243cb30802307ba00441f1815f12e60d44ad4467b8e2e157c8a6825511110f9eb3089c311ca595c4e241e98a2e59841f3862b03d2239446089c50b9e243ca13896c83d307a41f3862b0a2e22fc24f88e92cc2145c45f89d10436231c4b89427121e173e130965883d3207c42984970436173c4bf882b03d227022e7d661092e136438b85890aee16142bf83df07c619ea0f4c49712fe228447381bb0b9e125c26c82552cc21c5c4108847103a1dbc40d87ed103e200420e85170d6a134c0f480c5092612244e789b701c6182431693cd239118ae28b88bf092e086c4c989971176127c4bf89948c53214c400966107a618a21f3c81f10a6125cb3085890aee16142bf83df07c60f9c26c87170c5619ee3fc964d1a1222d433e8347116518ae24b83e7103e25fc47389c1100213442e7c14b12dd1366465897f13990f9e40d880f103e214c40088070a2e22fc24b841d2cc20f4c32c84d907ce271444388eb13a2218c92f85cf0dbe1a6c314c67b09a213342d285930072450a1f3c517117e0f9c4748517117e207c4e1880109a2052c4b84513805e4f6a1f3c81b101e207c40396610cb2136c10f85150d36144c2e7871709b2214c24b841d07a619ec2d28629110618ac2c9913b07cd18ae1ee83e3202518a6b308659103e214c38b880709b219ec2d2881b101e136c10f85150d36144c2e7880107a6134426680390b260fac3e8882910ee052c43e4497922e18ac24b86292cc20bac4d089d7293617043179661134e54ba314d66507be0f8ca8a8517112618a4284825f2cb20f7c1f185011a121bbc28b96610e2e1a9c48794dd104e1f3423486d70706204c1a89646912718a41ef83e32cca545437788930a4e145c35388e10da9224e28b86a70da518a62468517117e086cb30899911be265c4c789912cae207c40d880710a61fb4b10862905d6266a314c21b1332598438b8609290a390444e44978c56145c10d966107c2472c246911d13ba125c4c98999132e263c4cd89910bce268429494350b821824314462b87be0f8c31580970a02342428b821b11ae242a315c893111218ac234851711d6086c46f88e5117e23a429488e12cc2516c410907504aa594c1ef83e311b2545493394f691c30e0c1ce963891b31bbc28b821b1ad6237a315c8e111d62224b30945b1042211c28b801f07ba00441f080db08e2179c2ff862b11d9224e4498501012d22a6b0d849a912722a400f858507be0f841f18d0902f613dc37f86f71126126cb0d848711b208cc15e858900463342449c3df07c622a40bd84f70dee1bbc28b85ff0a2e16242bb85850afe1b544928937135a224a46cc21b2cc226644c7899b113225644a848a980320044284965490570f841f18f208a2f584c28b88fe90071a54349882a8a2f598428b894b0a6a269441387cd103643ac40f88531152086c2c4802307c20f8cb27813f121e23641848957129e25f48f3898910062374927965092af196c1a393fc91b31624011801107be0f841f18d0912ae05e446c928523ce))))) (q (q (q (ReplayFast.packedGroup 6 0xd9243ac3432b75219646489a304a222f2431c0352605216e13b8273160120ae47d89410f56241a40cc8fb04ee09c482d481386760ce4377822907a10ca615683288f8f098489146c5926623cc17186c48f770d04282408582f60212362c7bb0f8e223412b9437104223cc36287f9a0ea09c41398cf7215d1f1e47982e112191eee47982e512751b1636289188f6755b41d147af81c646e20a3c2530e3a051a3ccc25329fd1b16079861f2aa1135e0dc83b1048e154c34c870f0d8a219442f87f3044a20b426b93788edb095c8d847698226036a1e9c1d507a516ee38c91b883830704966458987421e622c2c4df238d15fe1be83790bc235322bbccb1161e14cc65544af8b4e16542e243e38cca16da1f0c5ab10b50f7e298853b0a6e333a1eec24b0492091c51f43d384ee09d435883808437004411c80ed01e206bc08181aa837f1c748d44191832238cc2118fe68323108420f8e3a828f476ca7f4011802223fa04bc24f2abe230a00fc71b25b100462c485770b0a15fc008893680331c74ab04011812e064400f814709fe004438d801912522494458816b02924b6200fc9170022188c20e801f0936586c008801907ba0f7c47b889101c256ac9118255104241d408085bb0047108c7d7401f8f6651da008c0190b1215dc2c283dd0afe00441ef83e1003e086c83d81bf049e008c0378e0b07a6240c0b4893727d61c7c19092d687a7007c1e98023043601ec1758894804706fc10d83e10032008c4b0816923fa25ca011c3e11206086c127858907c2008c18480190ff21d9c3e392e7095e086c12787f90ece1f1c00c83c087a70f844c6821b003e00641e988a7049a01ec956876920ea31344ae961b215e26f21e9c2e70f76243a10dc1bf003e0f840c883e31162572c3dd876d124a086c38f82570ac61ebc40f896107a625ba10dc01f07c2262c4e687ef04351ebe2c483e100460c2400c93eb28c612be257838512964a7c485476d8916247200fc01f2c5d12660d192ee803f025c0c884ff028e0f8400c858900460044184815d093226344e789c713ae23344ba817302921db49c689df003e3ae4178899a8933064427f814707c2006424c82e9121e1ecc4c589cd119655544e2897302e61ebc0a491a08ff3006491b47bb93ae1ece00c91b28f5f00642c485770b0a15fc86c89368edb00644e389d7029250ec86c43e1837e0f8449f82eb0eda229400c85c30a4e228a3b6c01904a653ec0c8866907be0f8c68484930032064446593b7135e57bc03d9637237116fe712841f1c5916ee00c83df094f10842128fc287cf4a1428e43e187c2064433481b287c30f9c1f0809b13610f861ef83e31a120f8400c83dd07be0f8ca948fbf1f66107c7e743e1832245c42c4802307c20f8c25343e7832245c41ef83e31a12162401183e129ee13fc4d883e72a52129e8f3830a87cf00641ee83df07c63efc7d984211c4d01de33088968033006403b85890aee16142bf8925126e252c29a964922b9086e172895a8033006449f821b05d6224210dc019127e0b942ff807704a60f741f09613236a0f9c2388547095d006610d801887ff121c24d43e780ee4b3441090750182484c47b421b81ee188c03b83bf0436107445482ec803301dc38e821b003206442c485770b0a15fc1f1889128e624dcae582e304ae24a447b94a3091a247203bc90f05ce01dc44841bfabe224fa09fc537292501de0c881bf07c6572caf8813f043616242bb858507ba15fc1ef83e111ee24fc43c89290c16038449289372b560954911939b234a16ec2df881b104243ac83a85a921fa040407f80550b9a028c03b842508464024253900687a7201c8f0421b922e06440df84ff1e3906fe4588019803251dc1a788fe83671c9c343414787fe064200cc0190546051c0c8858900460f4c10d401987ce00642bf81b3053a06fa0d9c3e7036604fa1f3c1910cd20f9c48787290d0d0f9e1f3819129ee13e40a3834f12c625b43b6897322d2236a3b6c96f049e25cc8da93330712252c1f091cb12e11b7e07192948cf71eec86a462b903247c42d446298f661e0a28bc6f90dad13662128f6487cf0f7c1f1821b1a1200640088187013a140ca7b43d386162c0210fc7290e4e0bb210dc21b120506ce1a4834f12c1051e0a38349069e06cc4b041c1a0ee20620d9c147069e06cc44a848d112a0b8c4b583df07c634244b78895049e25344b9871f294612544b441b3843e051c1a7824f03660b944ba871d038201bc08090750a2d070614881bf8aee0044b2e41b38366087c0a3834f129a19ec1f183e123ce0f7c68489cb12de05ac4b884d9037e07041e9921d0f46208c1f343d386b60f4c28bc82107cd0f4e306887d07a641d44b98477221220643cd807100ea1ce226cc24f075e1cf440d83e7a45a25ca0d9c21f028e0d3c1f383e307c2479c1ef8d091396093c1d7894d12de25ac0b5867b0a2e06cc39e881b09b1145e33d81910c5208e416d82870c56145c3e5467b8e3e25ca315d3d70c56145c3d1462b87060b1c154911b2c9225ea314c3df07c2585424389750c0a1be438e86290f461f2c16593d705520e0c1bf4629ac2a25d438e851790461366a6e8972892f0ebc0dd8d2087cf586c4b5421f828e0d3c10f961b07ce038c4b543e7828e0d3c10f82e31129087e1f3894d043e22521f3c0e11299) (ReplayFast.packedGroup 6 0xd8c294852f16490d8e2aa83df164214d458f432b86560f146e893371a4e132c1b143c5898a0d8e2328dac8657179c00285270df61bcc2aa8559046e330c36b85ff0706371c1958b1916262c5c58d850f0a2218243b68b05073a2bec1d885591626182458c871b0aae2c5411e854b0e0218b491888430cc21ee4579926106c50cae0028237198617fc2f385550ab22eb4296824b196a22046604237800a155411b92b3163108de2aa8796845f014c3994005800a0cac3fc852f0cf60f141c185270df61bcc11782370ab2084406080d714222e8c5e383a1171254eca4b8bc2800b19ec1e2813d040e4cdc41a80051a191fe63fc867b86560f142aa85350a5219ec5e083a1170d19ee4a783c4865715545d5882b17660f141c183a11706155c5d48b4d175a1c7c1cf8b730d3e095c1958b61047a1c0419e82ef0cf520ae2958bac878b15541e2882b10b621d65d9852b1755216e29a8529178120ae41588358aae15545da8bbb093e2eb2415c3c50a4e08bc11b8213266e08546c787f908b611b465f86bd178d1fe62aa8bba878b149c1178237042a1bec37995b2865719841a182f106560f123b9c2e907491d7602a8dbc8dbf05ac96c46c384a20d4c9ec469b803a310232fc53b0d85197638891fe8b0f1984a2845818c6e55fa277c5f90c022382254c03907d10f4e09695da84e313bc0bf84f084cf0754358923306fa178c0f5c21923cd007657685331875003e47d8267003a003c40c8877079a07ac0f4827083d7206400e800f03d60e74138c2771f062404178890683d720641d4835b03d50586352940480431d2c981401d82c2162c2bc85870b02216c4a1400f82c2162c13b85790b0e09cc2c0800f1602250a007c00f068a2402007c161003a003c456401d8b1615e42c385811285003e40c86c505860bb41e682770042005c1388579003a09cc007887f12960a9c3458687034657b484395a315ca107c48941eb8d8a223440c838305860bb449d890707a60e6c1ce88d3128e091c0dd870f03d505860b0834706a609dc139890122a622b21a0c25527b1058644686c5058609dc1388f831dfa0c6476282ed04ee0084139800f02c2055c8a98819070624ec48088d30e2a0bc4123890707a61dcc1ce894682c319dc40c827704e60e8425489470682454c19c88ad124e25443868163049a05822f9c1bb10e912a640c83a1073620aa133c48b04cd10f638d862e8877038448e4267921a24cc44695c9121a17cc446891912660954362860b235a4de432e939b0d8a197c21d843d07b2038413386df230e24749c19345103600a402b85910b4a203c2f890c110721a6c05384a90a291b7e362865f04aa14b428785110dbe48f483a8821286d1b7e1ec82550d8a038438d854d0c1620641c183b52b5650dc36f8591103600a402b90eb0f7220b469d83290599197e21e825501c21c6c30590fd2c221e8c87588230eb6210c40a810125d218bc014859126fd1976446890d0be624648d689330d8a1c6c305865f0f46212c87e92e90c5e164432e465f9046488a32ed31f0fba20d22f9c88d121a24cc362860b04aa4e6c48c85f304aa4a243fc88208be71b1430580e10e3624642f991bf0d8a038430582550be61e8c16690fd0bd217ac38d854d0cba1fd43ae810101fe015443d89208cbb1b14070860b0be61e8c16690fd0bd217ac38d854d076a099c8d6937907b202ac02c892b0846248491e93830eaa14ac35b882d242a197c32e87e29257095438d86de92431ef440c83830d8a0ed413380291a764c0c34c874b1062029c19445f38bd20954411875b0fe64b3c08080ff005246b405285f283d71a5c0f5892087a7241c1e9892a921b2434174893a92a3162c2bc85870b021964330894310b624024a7c383236d24364998819070646dc486482b928e20ac480494d85d20eaa4a5c6c5127624ccad5888c925f150c0e5892e928301a49d0493f9196084249bc8e5042124be12d91469253096489e820e924b03c4012491d84aa459248bd5af05d913be27792770cd60c2241ed36d08091ff63fe883c921f1834a6a490b95ee4164a1149038d2e14ac416881b241d23fe18d827c91ef093403d88f3a16a5402476c04b15391f8e3f194e88b5b16b4aac401180225782081c011020523ae008957a8d5b004435648e980225622473c0112b312396008923891c30044ab148df8022554a46ec01123d9236e008951281a3004406848d9802253ca46bc0112995185e0088616919f004496948cd8022482230cc0110c31232e00892528c1f004430748c9802243d2463c01121c123060089070917f004483748bd802241ca012c01100491636008858c917714d436148b5806a0fa2459c2351dd5129638984a48793094c1e4413f849604fa39bc4c50e6d10061df840091630e0cb0248a980d6571a453c25721b5229607794868bbb0b542ee48a38e3e5372450c5b12b6d227e352946a913b166cacf408782ee021a0e7c2572aa9020e0e7808291331c7ca9840eb80220b0c36280ea912f092c8af47738a661dca44ac24b28a917762ee90b08ee30d3c3b84893872e5042448c711259121ce9888872911316bc8bc4887869a4ab2067c719019d220e1a9940090ff026ca7e487d86aa46ca131c263224521e612590f890ef1b1416182ec90eb14cc9454365870a21d2194c3630652)) (q (ReplayFast.packedGroup 6 0x45ccae6909c9b8f001420c4dbd803603d26dbc571243136ce12d82109b5b156441546cfa68e0c22365c6cb0d9d3686a1e84ba9b2b19c411e4d8f8dee0dac19e4d8d8ae204726b6cd6d1bf6109474c4d778e421fe26b6ce8f1d26108c6fc4271843209c26b5c4cb128d0f7e60a83df156117562ea86ab0b19359e912866f0b19357654b834d17f5356612a8a1d8cb60d1c9ff498b93163c9a4f2ca2113ca0d2450e4d518a123d7c281440b881616da525c52f192128ce6ac80809457292c5118a4914561eac519448f891e45ca275c4eb03bd325629485351929352e12889e89a7b056c13087969a63140c3908f5e9a4f13942804d2189923a7268bc85d1a1f1c2489046cf8d9e08f2686c259042133fe7ec84cb1f7933ce1d183ab0d9a2664ab646718ce219b42c64ced91d2148a66cc5830619063e0c793f8995b1c5438b8cac999f3bc477c841f1de5241e12c890699873c8c783841f1e2133062ec858c997f08f41c087830ce932de1b683a2996b0db405c8db097830db40ef4b6b8d921b3411e4b2189ca08f258fd059162913b603484ec963702d407a4b1984b2083a58bcda919ca10946c84b15a83e4034721841f1c91136670b8b1509b2386258ac41f0842386a589cca7194a2c2a582c8e10d0d2bce0cd81a103bd274e0c889d31fc12bae6ff8e868aff02c42bf82b895cb02bc06d4ae38b3e4e7254dc4ff0d15273e4e7860293bf0a1c05481df118220aa4eec7210da9276e119822b0425275e37b86ed0d0d275627f867493a73fbc2128e3493a309643fd49c98b4a27224e7c8e10aad273601e94d9252622fc46f49cb89ce10524e4c5931bbd271e0ce81a503bd27162ac829c938723940ef4111825a0092082c111020a077a4e0ca9b268526fe12d81c9042126f646386d2937722fc85b49b996ae52b454249b794da29a45398a750fde29e24dad3f116862d1c4d9c34b16ad26c645e84f68a4323a429046ad8d5a14724d7c31f1e4d26b6992827a93531bf429149a7814a42924d0c0331b6e26824d1c5d928b9268601980c8933f172c203499b8b96428a4ccc7830611146e28d85df8bbe114a28cc5191165265e35e8564932b1734a75499397722e745d38b410fde2daa4c8c6ad0a4514460528510931f426c3189330803b00745ac445191d2114405f498d83a200924c5ced906320c7c7bf49898a7214ac586498783a226160e6802493071a24331830889db13b49254981aa164a224bfc5e3246525f629a904492f708ac8f74975877605e40ef41d38036074c84f852492e74ef41bd40e781da039c24d497184b61d724b7c2e713fd25b61de817b04b221dc3fd81a7011e23924b5d5bf1e0525a62cd943092c703ac16f496185a2178a4afc06700c6077a4aec42f0099256e1b981de92a7508c25f4951803605724a7c1ef03bd05fe279910d02fe05724a5c66709fa1a224a3cedb1daa131476749438d4e0e7436b49418172077a49fc699071e49ca49dc25d03920e6c10749338cce13e4346492b9dea3832493c59904f9001600289408b5b00142d64921800a24fa2c0c0050b012466002957092270014a364907800a57e2480c0052bd523ee00295c091bf00149844011800a0042469c005285d232e002917a91930014a5c48c5800a56e2456c0052b21042e002810a911b0014ab3487f800a541243dc005118921de00288de90e70014a61485d800a55ba41ac0052ab520ae0028f048ff300149f04797800a4ed23cac00521411a3e002868e8f07001490f476d800a4aa23aec00525611c2600292b88e03001446546f3800a48822b7c00521dd1566002912c8aaf001446444ad800a21ca120c0050f2908f6002870883bf0014120415184b2552208ec0051282105a063c11d03b60542002c005018e10742564005818e10740ef83e50ab2155c00292bf1b6634c46f640c79bba031c21a8004818f031c2ab85010ade08f469e40c7818e19dc0ef80050de61c046f6868d196e164c0d18d270072495a063c6f30e02031c34646fba5fe42fa2b7c2a5000914468c2803325fd10fe2d58828800b10fc20e84ad000910fe21f823d847a2fd40efc1df1b5910fe21f8d4a8a1f2d1c9f68b52800b1444679843f1a7a00b411e80051bc6143c2cd846b08d20fac68791f91bad143e002850f1bc515563c187351a51144667980051bc637b4212850f88c6368217dc64505f510fe9e08d5d1bb90fb66a68573050908f611e8d8c85430024934423d847a37b49e0856f0aaa354421f8dbd211236b420f83ed0fb61d24150850f0a2233fa2aac23d0ade0c4c9e08ded0aae15546bb9331211245246d682a519fe490c42e43ef8612003483d423d9a961bec1f7812d047a0c6c6de8d951bba00146f1820b2766057c67f804b1b5a108439d43ef87de35da11ec23d0df7352c18f8d26847b1c0437986871bba0fbc8988ced22aa061c20e8d4b0e0208f4143833f000a378c18d8d7719fe3654096927900aa00b498d8aef06b60d9c0408df11a2e359c3a0908d260119ee01f815e8a97304c60a852b1835144601580811b961d72287cd8d0a1e349a00ec01d0a7214ac575450f831a33fa1f7c3111a950f7e1a28c48878b078c88943638072054488183e886572d445a9852b16b108de2c9803907dd001637986fb0a4e00143698459065500160028363046e330a1b1c55507be) (q (ReplayFast.packedGroup 6 0x92c4f0524f9fa638a42128fb4a4972394489523990ba12ea314ce1f0622384a0ebc01503ad0d661ac8629050548de82c91f8a4634354184522580961e5a637cc6f1fa91cae130872b07a1488613088daa43f08b411d81ae8bcb1bdc33185e4a43b17342035213879a0dbc11e519184564642904c7212a69481e070915aa3ff14640ef51fd8ce20cfa8fcd42308264ea42d8833ea3e3164c8f84069867601a419c51f1a486213a8f6c61f23d947be33384189d0738a47e98fb5084a3cfc7e98e832ba63ed28f6c0f305bd123e2478436a3c308f42d6867483af004c0eb895ea3b719c419d51d18c62536a4a9c95326310416a408cdf025604a40829262a0db0f341e5836f265a52ac836823d066e2f028dfc2d5297546d683a8c4c9bcf199c6f351b18c164e6a8d4c13506fd31beaf48f26931f4354185497f92fe263a4c2c38b072e31ba1bdc37b06fa0adc4c251a398120e246204f93a346329a090c11f02423e4a8d2d3d9170945562c19154a347170c63951a198ca0e3464d4c05980a551c612519faa2e3c3a4b5cad503722dda458c8b112d50e565d98b83072a2b3a664c71b0e1e33228a3c231228d464e10281f903bd1a1638186f50d09463610081f503bd37e637f8df8a30b569c2825181861645fc43d50d582624352205c40b118d184630885b6a1df09040ae4947a07e43bc4a3517b984246cc60650c1a1c2342228cc5192181262609a813113120c1a8b6c7210d0d40c68b6901e9b471c9481849c18b9a2702257c4af0b2a368a8bcc3552931397e01d8e5ea2df1bc4243516d9dbe132c82751698e422c127f7cfef16fd459639086d69b2b0eec6ca4e9f9d3e078476b5163a24258a2186c37326e20c3272dc0351cb5397e01980371cbd40368068a708ca31bfc37c86510c2d457e262903c9c331c8470c51558aea180a8a8c6f70df216da734ce61006239a28a4cac316b20e3c5a251478452083a70bc1a31c2d450e29d94688cbf0e5c32f48bb8e2222ea89dc25127dd086e115821a892f092424b512d849e44b2085c0ad0215239e40c88e690ef096443b4df1847637c2063c031018d12a626584a8a0e700d49c94cd38c9a41ca4a1c71519a505f60be91d0914b1c944a148a18e2e4532354c17711490fd621883f480d301a445040838d52020a04cc093011a026400780248ab30a1c2ac44d781c6135a24bc54f092d44c61d99364a25b182cac5410b8026042a053c26d014d1dd61d98774a23b0e6cb2548d38776234a889c3b32965441e1c6956887d30c84762414f8072053c1f445e585d6003c2f2510383724a2a87ad4d30e223282878c33d291a2302877c4c71ad6404a870c64f284a426a86ec339067e09dc33848dda91a237286dc35319112fee1a8834f15750f7e1ef8aa397f62a5c1a18aa297f70d241a78bfa989f2adc62783451835435609a81de99a3206446748bd8036074466846ad90ba1ab2307c8bd09e5179630785e4858302e4160406d917a137c03650c18e1223ea85fc711296a462285bcb7f17360d445a450b597362dfc1a58b5c9f2f0eeca508f97047942c633395e6a14b518454094991719428e53e8bc506aa2e22837d6171f6d3dde5bf906f1eed359e6b3823c9fc33fa47f0503396b240cc5a34d5fa7aa357a804d00914e142864518b8c9fd33fa4a458b8e91370e3c44d46c187261b027f0cfe116a5427e5658b9d172e510c5bf50938e461b62800d001171142465cb91b316fd41ce1b58306a0e32d4c5ab920714d525c61d58971074941be5658391169141ae56c8395179940ce1ca8ac2a0631a9411e5025a3662f12811d423170940368d98a7ca0132a0c1c48a6ea003517c5e34fef973a0e545654fe987260e4456d4ee781ca3b9a7f3d1b7168d3f865a38b5928862b0a7e7c975198a454a3d9c7b3075517f60a48b828bef17dc2fe8b048df700cc37d4fc3971a45745e24fbf96fe46dc5cb4f978ce614022acc0a90ab13dfe5a991b3168d3dde5bf8f73a7d62e5a7b6cb3b16ca2ed43f78ba29ecb16b46e349bf937e0e92792c52f17753c86474851e935308d44d4437586ea482a78ec231017e230231bc5fb0bea18dc58241cd86fe07344cc837a9e231ac4a324f0781ca4c4a782cc7b1902313c64787ef17d51db63b689209cb700e472d466f8cde16da205c66f081526261dc81de80fb00b403e45778aee26246528b109deb00ecae84e339c66236a775c8bf004a09040d54ebb8bc20aea1f0c3d707c13ae63398504939700144e581de906b275c7af88349c7b3fa471e842520013a7663991b7194d256e1dd818512b642a274cc52722b922ce1bb88b29d1f01b44724e4985760ae42bd94b09c871c8c36a4e4185fa0e924fcc24d13f138ee33891dc8ed705a43b592c497c3012caab4a8781724fca4dcc9b9150e0d4c5f04a87950e2a2a2f2c5e50b1938d6116823b034d12de05c82be881b103425b92e49c6701140d64cd38e2e1c346694e2dac5229da713c823134904e609c90a89c371aac1c04df98dee37e25e0cbc11191386647086849c2f0a849ad4e0d938e4f4a6ffc9010c0537ee2d986870cd20a72543c347150d0dbe2f0836e9bf317943384df1826226626f6c6b121e1378e39489329bbf18042fc867086df0dbc15d4ddd90ba44826ebc2b90576002c2b9907a9ba315c44154d8da43207c46c64dcb8852) (ReplayFast.packedGroup 6 0x131478f4afd964a0e3457e4d2b8dee1bfc3818d66931326241844b719fde15dc2a48ffe96d346bc8ca4773a50a3672379cba717020e245b845fb919a44aa2facbd317d20d4c54441f9a15a17b208ed271068a0d4c5b440d585d6003c06a8727023a07e42fd85f51609099e187831b1a5507e617480d5023a1c9c13391f90d1613f427f92eb0d0e275c964914b07060e8c0fc82590de5047613387730239362e0f8913c823b0354393826723f24bac34584ff1612047406a91f90d162c2427f8d27aa7a3efa41acc21236e303208ec11d1abe274a133c26707060ee4693839d01aa1c9c8fc868b09fe122c41a85f69a4f03543938267070647e434584ff09fa0ee417483ab04b207244eb86f39eca17de65e8fbe84cf099c06a872705d6003c2fb426781aa4b2406a91f90e4e566c13381c90c6a1bcc4eb837d1be22ad4895426781aa1c9c8fc83b92b360bac15382e50c6a099c2a489d7039a52a44fd4cbd9c9640bc8078423203d1a3e105914a823b122c41a40d581aa32f434740d581aa04748fc868f02a6349c1538e2f2772452c8e793129a4f1a3c8fc80d51c5e096408e8d27054e48642ba820b218e1a9489a86231b16452c249848b1b1a54547414e2f823a1b6c06a85470239349e10482070db533962a38210823b1a3c65e811d01aa47e4672841d1a4e4b949894d27a0ce4c4a08ec2e923f203543478ce504b20bac0078023249e066c693811d041607c41d283b90eba001446680b708e1047667291f90d1e493c0cd802305d203540aa8153083a0964175800f054e498490c85711abe0ee40e4811c9a4f339471782e901aa47e434781530412432479f92609a43251c9844ce58c72124c67291f901aa0ba485a92e520cd33968fc81871fbe3ef47ee8f431c621644017805527b532f698382a69943537c6504aeba9c232f2347d1f901aa09640d6913d0d1d26067328d211d291a3e4bd8e350ff6124c280438781d62bca06ac6391302122c20e90a1262603520c8cb2f23d62e0206ac0d51302493c0c8863500460ba420e83871a4e33921c3c3b9074503561728981249e18d4011838715d60ba420e81910c46122c7d4923701aa41bc0f3932481ab150428084e50d1e03548a091b30e2e2cbc5648b8116b62e1c5b6860d0cb65342693cd270d9538a615d85e30572160c00d946493030ba44c0819123f217fc24982a7216a508c8e78e29074605f47218ce49f6b32bc1a88c769c8714049dc81ac9c531bdc5c8c5ff1c85260617484932121064631c8e29070e0bac5c884710926122c21c898105d20b940c883ab1f6a40044fb906b1f8648dc58a93851ad941ae9b281e715913f0e835834b25b93ed64e99237266e46dc7da419185d606424c0c387172211c421c848b09260b944c04b918a4e38a4175849309162e4417482e5032306447e1906b06964b74850d423246e140460c4fc39fd22d1a0c8c3ab13a6064491b8fc3266e28bca2d915d10362cbcaf18b8097230ba45cb8fef2a3d26065cb8b3117222b2c4c08b9c9c530ba43118e2909260eac7d48fef1c5e3cfea1492c49c53149c31182e505d20bac249848b07563ea4a7c802307ee49bc962900104aa46cc5c08b2f01c64eba1c3c63908d60ba41c38ce5a4ce1b6a1c3d1f921420bac0228ae524c602b417282e9092644fc24580c1075638a40d08af312ea0ee41c38ce5145e40048a08f3f20ef41dca2d43879b521bf46c38ce3084a0e1a714d0a123f20bac0228ae505d20eac31a863b05ca44fc24592ef243e38a49669153239e1bdc1bf887aa59b0304517933726ca3cfc83b92cca1430bac06091f9035a0ba4172849309164b9496b8a2f266e3cfc83a882128b6428296bc49325ae42429b2cb8f17024a6c56452d7a5ae3ef21c3d26106fe0e1a747ce8f042912d622784b50b194d3e5128a3f06a2293a9a3cb57181e0d2c5fc4f879d920c4c7c35343816a2bca99bcb89178a0d2c5b25325959246cc56a411d800a077c08e80ed0049033e0678ac48ce319c48e7531b84a61b0298cc2e51a994c4e17489b4a6132d845d8834b17054bfe45f912a928302d44a050c5a5de415a493c565218a249a977c00d27cd4b9e06c80d3117d4b96a1185008b7f066c253c87324c5008e01184a70b7d4b5e71892d3884a3f72831c4bf2b51315662a834919113a3e8318e8e954746dc55152cf802a03d486a51ef8cca47ba965d1212b514ae669683151ad147e695c91f8a593275c7214d91842611ac1074ce59b5202a46c88b1719c9456e8ad93f8a5534aa44f152c5971e46cc5e352b98e4e1a2c2498d50a56750a47ef52b1a15e527c08052ad94fa46dc53852a9a6ea281294ad47914e5179633285e4a4c3188c7d4cfa91f42388421292609c53493c71449fb8bc611c20c1c18313f5143e6af832b0a1d4a2e12a920ea4e7508c281527194da2a041a38a6a93f703c4a6b49f793f653b44fb526999fe3b128fcc4930a1249c460c82e924d2124c546848b23f149c6934849305d24fd2934c49324d21424927526f940a46cc50840239f72008c711526989261424714c6231c5142b685683ea9e3b08e478e4ce5a3e23392933d0c70d4e0e8a92fc2e50bc53f4ead48e4c9f6b2b245c08b8f13022cba79fd23f247a527a714cfd31c523cfc92f8fb4a4c33ea47108fa11e72497e01795d093db091c4f6525384aa)))) (q (q (ReplayFast.packedGroup 6 0x35ae18d8fbc9a7b493c9cb905a8d5f4a9c927426784ce4ae2186c0b90619135e357852709ad33061cd921a997f0edc6d1451b873a577a05dc0bb0a35044613b8110985f09d46604bff9aee3e5a194c6e506512bee1dc8cbe80db0024036440d8aea10324e6c00f1399240e2a78902907b0f5c41e4ae99b9648da4efc27313bd28ae0ea8f10930b0edc69e46af87ca40fa26bc3e51ad50076236846508d239740ff8261224645541e886ed0dde026c27d841d091210a422c943d17fe0984891915507a21bb437782e10bce00742cf829f15c6486430191cf09d6085c89e89470d5e28ac4c28ae9185e4b1c26b49859f0e4d7457d401d84c2448c8aa953505c2061c153801d26fe0a7402891bb169900761438261224645541e886ef0e16179c97d91dd1b3a4e5c4c28ac316a627fc5aa88f911fa2ca400e875910f1397623481ff013613ec20e842908b20bb4354800f1d06397430082ed10da4f8c28b800f0d523a0c7a9829f260e41ec2db913d001a231c29184bd128e4c2456781e51c993d4e4da906a9cbb3d4c83492cd1cba26d47f04f53a2aa3d4c834d36d260e25ea7a9d2cd26fd3a0e89b906910ed2eee5e38bbb0a662b520ffc46503fe3a0c152829f083a405c7ea90491ca247c47a95393a41622949ce4e2f8c621a949368db095fb38bc2ba9128930b2bf44c24e83891207fc2f38c6f1d054e16927936f20b50a06927828120b54dfe9278ab520b5433629c8bac9cbb3fac5fa8f0283cb3afc0f381e51cb938e68668e38a6eb29dc1a68b60935b00cc4d65371a3662cea9b6d37105d94d761cb8bb2a37f0edc28b88a50e4a21ea8d4c8e504290e3614a82de83ff0e340ff815aa30b4f9411c92aa83ff11b40ff440b886a0a9a0ffc1ff2b5e102c0ff838d0a8e41a4436930720b604b417693e5254e4cd415b80991b4e0a9a84acb59158614e45a94c0da37e08f20ffc40b071a07fc0ad4afd981a2d0450b9355179526165608ad726aa27ca0ffc38d260e416c8aa8ab526ba07fc9cb812d130a4ecc966498585c24474951921a83ff04b40ad850502ba07cc0ff854324c206140ef918529810e36232838c89d70c248d4830687df167c1f7438d801e13ac2348505071a102e2f384891d050e36170924f0b3e41ec142829f0016085ca1192a1071a0edc2fc85170e4a102a1c6d24f0b3e41ec00691550c060c2484a8f87130a2bf41c692e587160e5c5be44eb8a0a11a41769261151a4b945ab926909d54b96546924f0b3e0a1410b93251d7e4d941c892e526da2e329b8c59f053e2b8ca4782dea6db220c5384ebf9d7e3e9c0f18e7ca6cb2b541c88b88a68f04a427b5335825a4cd2830d0611f794cd655a864d06093c7678e833ca64b2b2456a8ad7114e27ca989c5d92826482a3b5d2e50ed64032972cb5b23662d9296ecc892366331a96bcb4d168e2d4ca1f8ac2a4a70944929413586120c1c09a911aa59b0a9c964c29105d949c69a38feea4cf4e5c55a817911bd498e5ab8a6b16a621f45a352618522508a741ca6b16aa2d4c7418b4aa0d73bf439d8fbc950b2a145ab484d909a2f4c8358c14a49f493c8e8d1d11e060c74759524f9f5a0fa61f48efca43f182c4ec4d2b8dde34aa8c2c505081246128ffc255144117562ea837ea3f3038489851d1863e0c6c76451bb963a339c13d87890e8e0204383c7071ca5110e3e887dd0885468e02f829ca3430a741534f879f0e3eb274bcf1d067137f674b8ea31cd6350c6fe515f9abe3fea8a0d191243e44b60248796a18f0a641534a858bea0d5454250ada1aa0c124d4c1c7017d1ab62be89a90d5940be8e8909a9fcb334ca5f8dac9f8733141084e2fa66a072c8174d37aa663942616c5350ffd2f5e0fe81f10add2276006942089c73f0c44e8f0e89c3138c27091fe964f3f9466d8f0089af309c6038bd7186a30cc6168ae90c1a135a578c5931a6d299e1dc830494b3018421593a289d31c24274488d8dde38bc2d887ce841f223410745bb81c216ea1c6ca67071a29644418af095ff14c498f4af59e4e1cec80b41eb83d60c1a032c06501e9299e533888315e90c5e7fd8ed9062e3e624c2c985164e0e3457f4afd95fa0e2ca7150a18496158a205c40b1acd41be38b867c9b7b423c3cb8dbd02bd0b0610a9119058141ae8d88c1681e303c414e5043a38e4274997502fa2524cd42be89909fdf303c9f58c3099af3b242658fea98d335540148b11a7be4c0a57cc483086d2b9e5738c6915f22c42634c397071631a24a1c9430e221c6c66b4bd597aa08f2492c0ed124930fe12a88808a2f1bc428b48c5a1aa2312426d1b3187e21345ec486d8dde21b2041c0830609308e0ff81f303bd30361cb8b2497ef5464a918d551e9d2546005895097ab1564310451996ae13ae5498c0f10fa30c2274c4eb0dfe13a46ee44eb920246ec6ee851909d52a465488bd5184630348968bf68c9b19349574fc3913a165480f4b259e061cec7f5440b8df2102a58ecf2b164a3c3a242c30512320c1c86a848522fd2bee57d838d16393ea642e91289ecb410c80f4f3f9e7e4112383c7071c8931aeaa58c8b070a31aa79fd15f202d31b679f91a107260e146364d9d84b2367279fd1a318292136305884c9d0709444404a4b9496326a725c45907fd390e60791b3186138be37b86ff1acd367610b9119272d3636212873a964b) (ReplayFast.packedGroup 6 0x2c5a11fd0b52a7a3eb211dc07d0dea1bf4074836d041608fc11d83b712e24dcc04a8d3481d301f411d9158810f23340d5407d812a044c043836d0bee125403e9067220a0b8c6e840878bee0db424a807d2b0a15d40aa81530af2233c933857308c611545f08e4904be0bac07b819b15e6232c46f81c70396416c36d832b057e14445a48b550b8231d437d407d80fa17dc24a825f29420b8c074932f010e43941538db7083103a6173807d2942125434580e8939742d47ea40e99faa306485a407d86da17dc0aa825f092a054c2468109119620640cd8af3038e17ec03e88df1216072c27e89cb05c60b9c4648ab124324c1c14f857308e2462c0744ab18d5e32b4621407d86da17dc0aa81530336272c24a825f0a02275c0848af31196071c0e595b122ca21fc40c836d0bf6237c246825f030e03dc03e8ee7156211c203ec05110323a3c46b829f09c61abc03e832b2a7e2c9a4e5c20b19a2308a2fbc1ad06da24a41b6913d1b661234231897b04be125489e89cb05ce0e0c2fb4e358b32470ca96436d9c6a0db46ec4e35822a38d26e8c25f1c923744ac24e3586da097c0d78179035a4644912912d05c60b9c34582a7265e10dc4da8e349c9312540264e398b5a106271acc191eed2dc67fb8b70977716645dd4e2180aa3882714c3831fdd383e052936a9bfb0c3c7c5436d812a0db26eed5a72151375e1c88b4c99e740cc4e94cd999b214dc29a8ada86db044c1b6407d8e0e01f458e49dda06622c44ee4cd9978e14ec56a4bff9fda3ff471c8f0093bb455c68c498da466146c2a445d590321752292cd19169a2d4c561916b168d11d685a8fac87c71ecc1bc4377801642121b6c36d05c60f8c1bb92a10b3e002c83d437782120f8c171836d053e12541bb825f08ea0124975879688eb1254246810907c60b9c171836d053e0ddc27e913d0bc601342388d0f13ae11d42a485251c5212fca53447593ae097c0d393a902ea38d40c382eb01ee1c844ee8cf30706336465e84751d390dde12f95070092066c246837701d2256c1dc8dd692b7066c13a824115e62634464437784be541c0248e4907721e5a1b6c3e3054e4da417182e70212097c175849506da369c00980b912ea1fec904850086db125417582a7091a0b749b4825f1bfa0ddc4eb836d1bba15240cd8af303aa23221b6d36904be1c845ff89dd1b5a0db49964377a6d2541c280819b15e623245e0837312b60ddc994908f267537f69b485e308e24894a8389d72aba3776aa181a7227a4cb491a94a69b3b0a1c0549543227a20aa6b6c287015224045eac6cd0d922dac16c8bd49a1f508cacd850099e7343c8bf8ddc995b03dc153921b1ada136498a8e0a98eb486c15344978d62125a1f1c49507c52fde1a58b8088eb3d3cad4951900021d0483f8bf7064e11d25cacbad236e2e0a558c2eb2a6a123420945d7a18242a21f1c5d709fa0f8c17182e70212097c55846fb9bfa14446ce86fb1e26108c7074ab1a5d6423c3cb804900960a9c6fd91c70e420eac81989d31f7d175e1f182e305ce042428082eb0336097c2eb8b95054e0a1c05481df156242a433990e124365452558d08f15612e56847825f009248643cb90790ae21c0c65695148baf140409e838307460ee446581df0092012c0ea8369054e42a49978b94892f4b5422b852487c7097c0d3817b02ee05d40b195071c6a44f4aa182e305ce04241758f9318ea33cc40c944d13ae482415383e32112167c4e785830bae519424385f92066125a904cdfb241220aa679c25f05d61ecc6798989091a45fa7c9c25f2a0e0b9c0848f9304be541c71a913d2a86275c4ee837f206642b47c39095a0662d4c84a915d168d3e4e89e95430f660eac13b89890e42160c2ba8b0496272c4c7c94dc181720dcc6e0898e89ef34ac27b4b03a1aa2c0a7e7d153239e1bbc3248fcf07a1407e829901f0b2240828bdc373215940ce7f490329e0b2b2c62dc39116fd2ff61a1835118b526ce4d98bfc9dcf57642094ab19dce416c4da8ab09dcf2ad4655c57524323cba63ac48d2751310e85a917a892f274c24b4beda3662b22581d23122fe266224bc497236e310c7828c7117c631d458183b31dcd125e63b8ca317da2c3c655849719612e565ca89b50045486e03585b5092a32b6246841696db2db41c58ac8972b2b2c5cd8b97172a32b47c751a1a38e0b7c8f694cc8fdf1fbc5c24ec39fae3b0c0f18e86a06f1b348aa4dd19ba20a9a797c57d23413a8e8e382a699b30d9c66c945c892f039424b4bbb9e5e16542c88f308a233a8c794904d0a2240da340c5c10d012ac65aa8ac316922d1c5948b570c16170412481be8a7f078c29f4a678dfa1b52186c1df21aa0c3251fd2c11775073e0e78a66945b073c558824d147d27b632d8a2c827708e409d8924848b09144f6497fa66225fc84d4ab1839e299c55851ff8e22158a8f8cb5b0b862d92138d27704e14786afb8bc49a97137c4a34a6784aa352a4ccca6713313fce2628ff282af07c40ab51bb96c22ec45d98b4d0f562dca44dcb5916a62b0c44d8b44a0d303840728a08a07f02b407a5007947246cc5234fe190ba47827cbcb8327d62eb27b3c3d507ae401a7b2c55905393c468ff8c14891f123c06a4e8382ba2a749a34e5d9eca413a6e5cfd91ffe0c6c7954da38d5e4dfc82d83b90f05367605180a51ecd)) (q (ReplayFast.packedGroup 6 0x35dc35386a5159e2b1c56994db0a522184ae58ad082db2b5412883c915b61c442e28ad705ea27cca1b816d104e0b843e6834d959240cc9eb416d95aa09442e28ad705ea27cca1b8821108e41d440d90eb104e0d341e48adb0e2223544688ac10c1605b4ad5434d95aa0f2456d871127f6207c429862f158a0d3432d867c8c5f2b542e28ad705ea27cc9fd88270f9a2c1c564882120ea206c8758251064a0b8456081bf0c1643f42d480e12b5601d46aa8b1101fd177e81985de880b1c44202865c8b8b2b542e282e917d91716561834f1ded11de410822323550f2617a8ad508ee2b2445188270f9a1c7c4f9862f079111de17482f513e62b5435a825115ae1c6c911881b104243ac83a884708ee0b8456081bf0c164ba42d495ab21fa16446aa85cd262e1e4223bcad505ea27cc5679223103e1d9c5618169068a44ea202c223252d0bd61738ad505d62b5c564862f2ac9093e070860b11ed06fe6268ac0819f181417a8acb289a2b640df8ad705d6184c30a89f3159a2b040678a5500f6093485787570eaa1d9c40390eb110e50e42d48ac515a20a1ca1140cf95aa06fc56b86151582184c56682eb13e6513456c82f51596181437f8717245a03ec40f881b10a643ac3f685a923d60ba414384231592473c06741bfa89a2b6417a8acb0c0a54044258823037e27cc9118ad4837f513456c82f515961704302807d14aa0b9c564824f06aa06fa17acad50b8a0bd42028acd00fa27cc071825520ee11dc07f45c595b21bc437f947d05eb0bd452a416d82da4ba217acad51e262b5417a8f0115ad0bd612886052a062b2c3a689f32446208417a907508ee48f2202c4730c262b5420282f513e601f43a68a54880b2b6420289f300fa347c52a440595b22b5c2e2947f14a90bd6202824d159a187c56080e10c262b5c30288d511a215349fd939b2b56206c41085b921d641d487e85a9247e040405185cd005201540668d3b0e9641fc39780a7051e0bd48984405959a187c56080e115aa101423cd077247d101652a8acd0c3e2b04070861315ae181437f82552a062b2c8598ad128b656ac40f881b104216e440390eb20ea16a4080828700aa00a404091cf0e822b14398840523bd11de12a9077215e00a407187170a9a181446a88d128b611dc40d80a521d61fb423c83f700ae3d3452a887d159203343a5907f0e5e05947a8834d0eea4b627a8c60529d20b842d48ac09e9b516c40f8807014a00a437f88d511a252dc5688acf0cb2033496f874a9e271d344f985c51e9a2b5a68fcd1f1e262b5a68fc6770b8a27cc3a6c2e7159246cc317c34f15851716128871b0c0a235446892232736206c410882721d61fb483a88470c5e16440b68ac10c3e2b3407d847726f248f403a80a51a3e1d34066416d8b2209442a683b501c216a487e923f020201542d385cd0052028c03d85c5106641fc39780a7252205b43bc4f4d95aa3c0456c8f138dfe06ca780c87d1def0ba456444b9a76212e2773c2e915ad30369468c0c9d97173415a456d806a15b272dce5f1cb53b1e6d48d071a5a54446a94e9f80fa4e124d8c66713613a76a278a7c9d1f3bdc66e8fb68fdf2e045bf8b2f0fde2d6a72cc1e31359395e24d8e1d9d46121a70ac89f0c620ea2709c4c512d136ce0449104917f00b486542bf84ea22fc15f4cfb82aa054c13a802511ca4d0a4adc19b02aa054c12c827512b50a362b9858f0342066c0d1807d001e061c1f2828d02a6055467d8e1d12b70afc00980b510ee256a67dc3e50b1e068c0c38cfb260e1cec7094cfb87ca0a340c3858f0a26068c72c8db30ea633ea6d9c5cd0a260f943ed883f07d600d47478207041238fc8458e5299f7061c2c78513034639641f2828d03b215d40d08cfb1c7e218c74782090db6394c35e8b9d17665424894870699f707641f281a3030e081c4318e8e851b061c2c78513034633ec2b981a1033601f42538e8f006a0fac3e887db0faa423483f87530f1620ec13f8e130b3e39641468e1d1ab64c0c98086b506b60e3c1d48e9c851b068c72b8db301720af4161828d05a2385267dcda90a2633ea74ece3f0a263faa15fc2bf057a03ac46f4e139e1e144c7094e8f9c023a2e2898e949c3b3d8c2898e1c9ba3249424d4db7853e03526d9d17515e516b66d986390da236dc9878db30d921b343688cb504ea0e0c37d8b6b1ba2251c74586dd091216b46e383cb17293a2e2ec82752542519c009888d090d37466d98cb50da2469c36686c90bb24c3c13a86fb16d6365442e84ef1fc2006c36e92a09b6f187c9c9848d05d9217642e8d67098536ce245939c99a3151c10b4cad8c724bd263acb2b16b607045004c4380b603d2337c4df0cdd2db67568cdb1d9503a60748f4d204d04ee119813a962f01ec8064ab18a1252542824a979c7e3fac21290029523151c36d484d80fa0bac54845f780fa0bac42685f7152e093c60a467f8c1619fa2f0c5e105792a3e54792c31d3d2a3e7638e8b03c63fd24c8c6e9271d233e2b885750d9d1bee36686c90bf2359a2fbc25104ae2a3a2efcad5236e2b22288c07d0a110db68128b8c84bf227ca9a8990847f4c2c5b68d1884772d245ce8b5d0f562dba074c5a50b563d4204ac1610bbe1b4a03ec09500fa02a414382a7047601f404a80e90dfa0ee437a83bb0e060edc84493070d0e1b5424a823f1abe) (q (ReplayFast.packedGroup 6 0x3e2c14f96311e6d23de75e811526b51d3e051907d0e9e20ec98080cd071e356a46ac5cd0b963daa3c7c055064e1e3a468ce51202e109482448bb9ace38e2443c3ab19e521866298ec48eeb10a428445f5950a17d41a8834f15151db62148af68eaf46bc87e435594ee0d545fd90da86ab2d5c1aa8c0e8e0b1b6c611906514cd190643f82590a0917268a793fa81ff03fc91f8a2c8af3182ca8645778dde5892274cc1518063c446099333182113067e182168973468436e44a385260bb2228c1d105d9112636e91ed0c3e2c848e343e1924a2bca10dc2a51b6d074616b82a682bb00cc9939398824b4c0c9138d5a824329ac12893d902422d5433b90a514d60b84594860b076a05ac32c84d504a21c5c2a693fb20e2137440d882121d620b483a884712de190430583b504a24ba407095ab21fa040491f82cd0b9243ec2c880a300ea04941f0412185d22d4c53582eb13fe12e45a3404f809e18040ae83ab0b89013e31c87750bbe167c1708121009e0f2c3458c6f02fb2d5c5358b5516922ca412789fe809f048417086390bbe1dd422c849b08d20574236817d03a2013c0ae815a809f167c15382970c721dd42ef84590c02126c234815d08da16742bc804f043604e48e38757208a15dc676876d2c79086e2ce859f009e18042bc8025124a086c8de920b08a1086e2ba84c120861d5c2bb904483a31a2c2ce859f0af215d49e982a3113a508c3a68fd503a200fc53b8bb106a63c9c5b68cdb019e41140f18e9083a3249422488dc82fb177c22c860108d21a2c0ae859f0aea179c44382e10bbe04843ba863902ba11b4234849b08b205f497a859d0bce07440308483013a00fc10d84e9079a0f2210dcfd51e7e4dd20e8c89d25ea126c2ba81d1090e08cc11c8fd504361d349ba421b89ea13c437786f70a4623ea0e8c6050d163f5474e8fd50d16494c9cd940a82fb16742cf82a7265e1d5c57a412185c218e42ef92f50b3e15c41308121054e435c0be412184c218e42ef92f50eea116430084690d1605742cf85750bce0a8c047808903a20484430888729060f42090c2610eea18e409091531f9e05e407381110355048631c87750bbe116424d846902ba16742cf857902423bac06e821b1e7e3c842518ba9019e2d845d69113175504860c385750b1e006c0738309090e1bfc93a87050e9a057c793898b1db2048497c41d184c2126c2bc85750ae24c8424196030ff63bac0e883a91ff64dfc8a4488790c24dfc5ab486187060ea431880cf10c2293c52993cb149921861238bbf178a4af45e6479185c20eaa3bac41d0b3a167c57a476d88b211a40ae857911d238523abc59d18311d368908f3e8d0b079c06745df88d20b9c03e815d02b603dc0898685022e04242cf85750ae60b8c2ef83a3131e0aec4ee8ffa8bbf11643188495022a05742ce8601075640cc5b8415d8b3a167c0ae807d0bbe123424a868b022a0a9c82c872f98324fd47ea46858b3a167c1dd8685261e2a3476345df85ce0572224c6ff2bfa121a0bed10510550576224859f02ba0b84234846d19820a9c2ce85710bbe05f460c8af48bbf10dc8d1848915d1112623484490c7215e43978259011e026c04488e508da085410885df0c02066407388df07491cbe224865d8d1618ba224c68b0c7216742cf85790aea15cc1db825d08da11a422c8cc105c20aec39784490912023404981ff126e23944a88c430ed9112612e83b7093622749e989210396197410b8cc509823cfc224472f8136177c07389a88cbb08cc01f81f1013a4d34030916e8bbf1cbc0a8417da38e410c84d88a882bb180431c859f0b3a1164176868b02ba0a9c16c829305ae0a442ef857902fa395a2efc2a705220a4c34585790ae244440bec96d299d057631c82ed08b211a4236868b0b3a0a8c0ae8217274e05441d281c90c62084411585df0cba05f4a6745df8aea227424d84c11faa1b74b149601261105762bc815d0112177a0aec03f0d164dbc0ae9281299d1cbe04488cc8cbb02640ff9407135118be8528fd48bbf066443b45c5a0663fea224c98b16990f2610b8a8f019d0d360dd919c85eb263c185801b188506fe3f691ac819f033c56a416d8d021e62067c16d0bbe033c773416d819e2b5c1748ac91146206c40791b302da2b6417a8ac306862b120b6c0cf15ae0ba4564834d2365033e0678ad902da295403e8623037e2b24992834d86a22b0a0dfc2e102da295403e89f304aa50dc1a6882120ea206c8758ac1037e182c87e80e12b5616a463480fe869b033c56c816d14aa01f44f98255143a2b0a067c16d14aa01f44f98255286e209c3e6881b101e188c1a68ac5019e2b2499283431585033e0b68a5500fa27cc12a943710361ee440788270f9a0d3456283b321d61c6c2a680cf16120e0c1e4839d15862b1c93e8ad3197e194c3338ad102e60b84560860b21fa038441683610e790f260b68a5500fa27cc12a94371036203c41387cd069a2b1440e8841103e201c56d862f0cce2b442c3849d079205b452a807d16120e0c3f689f30b8a1a5c56991e7087211248d68acc8c5f2b6c0b68a5516120e0c39483b700fa27cc12a9437103a2104067823d0d22171645d8ace879305b452a83a916110d3638d816d14aa033c0bc82f5069a2c2439487f91b1e0ea21a6c16d14aa01f41a689f285eb05b452a9171019e) (ReplayFast.packedGroup 6 0x10b426bced110d60fd477082a51d66188c17284671cca101c2e685cb1d6e178c769442d89ae3994216881289af0a947598623085a3b3c22a83f51da6267c770442d85d634942168e65007a135c20e94d91db206940ce887305d6003c17280db0916492a26bc2a51d663b7c31189e4885b3b6421695250c46155421682a51d66101c2e58cdd1da611ecae193cf082a115c33784d690d70a947598ecf00763b7c311841f1391155631c8ee0837b015c01688bf04fe21ac6a18555049a1e0438a93570379279677a898185463ad24adc2a31db20a9420548d788b63b4a41bc07d083a126a419d2431d8907ae76c81eb12ba3aca409c4671d9d1c0e22a8ed30ca3172c052815d1c6a111c23185331db507ae13c8cf6810708640f591e7010517ee8278ea903c63b7a29ed5cf1e5114be119822b0421114e10b80ce8813471c8f6954d23410e1e3288486851b09bc9af4181a2e60cea0bfc181067103be3938dfa81d341847ec4005a43215cc00294a903f6099c0749175048103a600294a9243215cc6ab81fb03de02c4133804512de256c3804005a61a099c02290c50412081c0fd86db01d203bc14f817f03362c2488e934d10e61bbc46e91bb218a07ec13381ef040e0a94007817f01d2066c43985fb000a014490c8209261a42241c38cbd051a406c7f586bd20410e1e1c390c5040e03bc152800f02fe07ec13380e9033621cc2fd8051269a1bb490c857512de44749cb804503de2bcc492818705d24c3410486db0b1e42245ac845b0936148c20e84fb26721c1c2898dfd1fd50e1e86281fb04ce07bc10380ef054a003c0bf80e9033621cc2fd800500a20a7c022934d0dde237437692190aea25bc88e8af3124a2c240c382e9261a082436d858f2112008c22d849b0a4613ec99c91bb0e0e144c7de417f81d2431410380ef05c207ecad8934d0dde05fa11dc23b173505fe133804512a243bc9a885050a1203d42048e8281df0a9407490c503de42241338045053e035417680ef12de0e1a077d089261a48642ba90c501d20a9414f80d505da05fc8f68209040e1b6c0fd81ef03b215cc1338045153a14bc00a800501de258c46b86f9289a2ad44c093ad151a357c229885b0a7914be0748045153a422498690c5054a0a7c06a817f0412081c36d81fb001e099c0608025022243bc94089ab01ba357c7d68a8d154a275c9d68703255247544098c0f182614bc7ff48139fd6204c622834514ed204e7f98ffe8e07313c8ea89e5069e27c229ecfa71f4a3e847bd853d1f4505fe0fd81ef04ce01140568af321dd03a6152930d218a082410386db03f607bc90c85712112003c133804501a61a2c7ea88db0e064dbc6ab8a9d26a243bc0948f3f06aa4d3414f82e10dde03a4489817f15f21062074c0e9086e30647ea901727ea4124409823b15e11c0e103804526de26aa15ac30f11ed099e62382eb0e0602a41438267054a119c06a426781520a1c153826708ce33aa133c26703463762001c833106e42343a382b500060202133d31107720eec1db8acd151a35a46bc8d5304ce35ca566d311046a0edc10387b290b74acc7d6478d90b63c945e3469d8f1a355217bc69d05ee4972565cb5718020d2c60d4ac9853219c23b0c0390ec12b1603e800f25cd2b0685e80a5260912e625c868a8e0301f4007870111b526060e4933506f11b8e17685b385a20a9a25cc1c9077201f400785b3158216cc245807d04b207246c8839b05da16cc23984ff158a13f40e483b904b201f400782c305c203cc36e84b915e61d744e391c71b8e3a8c97381750ae215f40268b190b5a44841c18b952a4656a44c08f4f2a3258c46cb87930fd240846be90108b6713fc0e483b904b201f42d981a302a6055457980eb09361b8c563c0d511bf422415346e389361c9c0e483b912be37ea2d9c4ff00fa126c39381c90772096446f846308d61b8c4e380d50b660b946ce46e392f608e40e48b190706096427f807d09361c9c0f4806f05ca13f427f807d2a72566c7df8f6d236e31d45028b850dc62e0246fc4ff00fa126c0e48259001e084406992e711be25ec1728c42958b07241dc825900fa003c22a845b08ae08440d1815302aa2bcc0758925016e03d424d806301a92b0e06080fc9583054c0aa83e08e071c0c0d992f482af08c411a8bc0825704ac0ab4a8f9c423ce2542c5cd218642ea533c3b3075e2d6a52acd75249d12be01984ae82432d5c5a98121169d293e4c3911a949b16fc0824a1d845608e40d549f38036002c15b896292d322a48e348fb8b3a4bc247bca1d0f121f644f98f8b11ee387c6708f9c91ef29347c88a1d0f121f6447d8eed13e63e2c680841d12d2293c7cf87810fba04547ce841f1f323e34030935b11ee3e5426584df1f364afc23584731afa39ea526c9f31f1628743c487d908b6115c73d8f9b1f3229347ce49f393e6293c7cf88fb1dda166450e878510761e043ee845508c63e447cd80a5212e0574299936a949f1194527846d1cf5293e7c58f9d143a1e243ec8f99149a11a47cd4a4d91f63bb42cd93c519c234042658e1f083e23dc0308f8c943b3e7447d8eed0b2a34149cc8f8b13e7119c73d45bf834216fa2aac5951b4a108c2aa49dd8b2a108c02b88be935319a48b6496f80fa054c97745bf80fa16fa490c9ff13c60d1450048fb9f3a3e0c1528e1f2112)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x540c2e08990920702a44a08eea918702a412c89c28dfb003417e90f08deb2b745e9469d84b2239a1b7c34f16fd0cde7828b4885bb123467a415781520b441e5836f079a15640ab882b20da0d9c85482e9178225d419b806d05ba122428343bd8112069a1ddc3af076a2f921dcc35325750ede126955f251d0e9e7f1873b1dfd099e2d3869c846b02240478986845b08b469c8a76845b315455d40a984ce118c46183bb04ce02a414386fd07721bd41168235076e0a9c02195570da60ef448183a7074a08521d3c8c301520a1c15383b9076e0e9c0ad81a322bd240e1de83b90776099c46180a9050e0a9c37a86fd0086555c369822d046a0edc10883a71abe364a461c3bb009a099a264d24d11850ef623382668777099c2178dd885f3196c83742679bd224dc13389c5126e099c696890319c636a417c8d890e7654b466e841d083e1e046ec8d7f0fba0454030935b1a3a13242658d831b0a137c22b92bf1b3e360217cc26712062722133c9371a6a266c49b8267077601f469a809b1b524bd46a380350c46061c05495d11bb2107c0d183bd1a4636e418f91d91b92137c17c43bd87720ef4203921d0b8e0aec6b242f989164afa133c2f904ce344a4f2c59324ad240e6d480a900aa340c10d92f501ee240c97a807d1b0e0eee1dd83b725d927264cd8ce2938b0be41338d06933704546564981951a01f451749379b520a9410d92f501ee01f41dd83b7130224dc9768d86926f24dc05449038b26240a4c0c3bb076e4bb467149378b2624da4bfc06126b5256e695860e80ff33843ed87490fa241fc21285a700aa365c6aa8af125b647e403f4007818601c400344c7a08a131c81e494fa02e132c822443f87ae10fa49bc055120710949ee48d78c160b3236cc58d118e240436c48d382260012443c54529b521aeaeb909d0611219e15281ac802f004c00b440d8b06103241bc819149d0a361ed828c8a67166429941578466055a2dfc2670b7d0d36298834c8217099c08545e18bc2219a419c3e51cb5204e0e78a2c848b092c12247d38bb245d23b1c3d91ecd034617580d08e7f011406d873783f6099c4a7420f841e08522c5d48d1e3907e62cb81f8839b0ee40e6406d876e484a00bc01700d910362c5840c8e6b1c4448147038a8238ba337cc951495129e13384a6820b099c082437b90320dea2efc3b30e1a196c375447788ee4ad228cc81904b246a2160c04b20f10af638a870f1965098e7958eb3098e3c7a068c11505c60b042ef85d9057a002c922930f01a2004c9058275273a123415387031bbe2f52068c2e305821cd42ec82bd0036004c005920b01a24c4c184905d0d09034639b826304ea1cdc300866f046208a40688469042a1cdc300866f08d211940c282c100fa0b8c2ec82bd24164c4c4bf800b19be1a9c79f9245249e459428c466f8bb209d417182bd24164c4c009801b0cde47f239bc2c10e6b177c9ce42c185c60b02384c3df27362a92288c4690746145a160c5d9057a004c28895350bc64e742ce8469092a123420b920b0c62002c57182c1022a0b9c07b83ab2066221c74f8c1f17fd19be82e858d05320c22288c11508d219bc288920b0d4e45942ec82bd00264c3c00587028a23125428841e583ca3afc74281e11d811c0e35386cd138a1a1692282a68cdf01f44d48eb92416176415e80b91352002c92282a728ce19bc08b88d28cdf01f489390a90d9a35b4248850685830b8c12d85d9254619bc23482c08cdf4a8c12d85d904ea4a8498794670016004c23488cb126d16562e9862089e313cc27885b1082d143602184330139135e0678cd9219a2eca221c259126d0e561c18217072903fe12a91f501fd10b626b8d7c83d73b642868eb30b2a10b476784431dc207ac7028edf0ca30154017859719c210942d387d12ba24f7428986bb20fe189c126949d1aa91556210873e8a1b07ac702850d1dbd07ae3288e6511ae10d43288e65021e00f400781eb08d63b6c21682a51d663b3c69285551da20184a6c81a5033a21cc012866f106e120c38490d51daa1cdc47b466f854a3acc216873b1d9d155615285548ca30a94759842d1d9e110c77085970ca23b6c2998ed30ca20a947598edf086a10b4767873b19ba107c4a38ed109be11ec95f4651886a194422b8ed28ca3110c77082a51d6610b4767803b1dbe07ac26b8d7d08e64e92221cedf085a3b3c22182a51c0a33844198595853e3ad2221c443022a1652221c4430b2b381476f8eb30a1b10b46c68ece8887003c2168ecf1d6607ac692895b08da39942aa8ed100c2296424d846908b211cc76d8ed3014a165432895351db24c8c76a95730a1a110a328c6010bf222345b545959db6399476482170d0915562168ecf1dbe107c7598d010fa21f6c3e9907f0f161cd476287631dbe10b476792f7068e53a44c0442d885a119c732442d885a1154769442d885a38141528eb307ea3b84a9687810fba3b7c2ca86508a670294a96899b0b9605742998e3489af34cc3f5442d885a1194770442d9dbe119c732842d1d66257476c442d8b2236943c087dd0e0507ae2168e0503d63b3c76f84251b6e1cec75941eb885a38142338e6509ae3adc31c8ee10c460b942f18ed30b96101c0f58eb289af18e477085cd085a381431184d7075a3aca26bc42d1c0a07ae14f81ea885b10b403084d6885b) (ReplayFast.packedGroup 6 0xd9c3538c4388d21b5a4fdc261249127366818f2a8dfb2f0c8db8b8a8d970d3c5aa45e58d9628b22b5c0d901a61bf2256c2530ad503be23384ad01de0352256c63908ce11ac245845b0926086c2d182e50c6a1c9c17586870d1619a42f2855113f633d462189cd0392005425689992bb9319e031903e81df18ec24982eb001e0a8c34580ef1aa20024009937d10e64bfa1b7cb4906de29ca37ec6fd0049314638c8cde80b7016c243473fa7a60174941805b0e7d0bc66288c1d18ce0bc447b4d1b84b2541a3fec7fd0bd9345e51791cf13dd345681992af1abd344e9e9803d29b24344424856e9a0f11fc6214d03863e07aa680c8e5122533f6149887690e7066c0d08873001e16fc39f80631199019e031806695772aec5a44cfb93fe2d4c594825519ef481ca2d4cf581624a4a3bbc76f0eed33ce6eb8b8299db47b416e4ceb8dfe18d462a91ce99c71a9c2a3909299af01f448b44ef89de08f2651c0090026005438093508c330b0c362861893b7002c9c545dfa26e58644ed44038806177a03fc40300fd318e20195b498bf100c9c84c078806317a164c403059120be201882e8eef100c3bb477b88061dea112c40304491cf6201873c8ef3100c3bc46eb88061baa434c40310d120c62018830905b100c41642bf84b2250415f49d1822243c2108c25904224e9c1198c068d1f1a3c2bb405d80ba4a0a4bfc15511851f9e0ff85088fcb05e446147e1875640cc66b83ab20663ffa398d017129e2b3c76b40ef85ca03ba278c4f10829166e5ce8a1700f62a0a2a9c42b00c253622a8c0ad015e30322a7c435138e14222a6c4fd02b512664e88155124910b602e805b0e6d107e01f84988807107c67e84031bde11b423284591a2a36ac6e295750fba1f446708dea883f100c6f783f51b56107c1528d49085a3714234846d1bc23454aba87dd0fa251ec7098acf1b9e56046ed442d880611646f7441f8a9e36ec2018def07ea36ac23684591a2a3714216841f1bd510b62cd87e48807100c21684291bb510b6201842d1b8a11ec2a885530a9a328a216c551085a35243988dab0b2e1f94abb8d150fce1f54aea8113000a07aa398c403085a3524213804c8aa337ac20e842d1a92154467e84250e61100e2168d491b76100c20e8deb083e1cc60268daa888300d42204403880633f42a8c42d0a9f0a946a444038aa6154402b84030fc21f9c398854f1a291cc62a9855100ae100c39887d10fc21f9c0148d7d1b8a110422a8daa8883165c1f5442d888236ac39d842d088236ac2128dea8a9f55dc2a7444192fe119c68a442d99fa045467e8deb088234542168dab12ff118c22a8de10a663712216c4411a2a00cc2a9897f1bc2115c2168dc492ff110468a8c630f121f648858d01159e107c6ed897f1b75318e220952d1a29110622084671b551106220854f88b63712220c5530a9e172c2208d1b0fd51d2e30580e10bd217ac2a69383123a461c014881b21d61ee487e88d71a764c0c02a8c5f0e96029c1944aa18d32318a186c5431541019e03382970619276e4ed8cbe98d707241cd8212980f32fc89e438998d6303c6038389186927767298f2b13ba40aa66fc2532a89336e25c8d5e81db01f400781550332230a043c25900fa003c11c805b01da021a65fc07d001e023c04488c2995b2b6c60c47678cc61a220cac07b049a207c410876720ea065411189c8992b00f47194bf9a83a53d2550cddd0a052a4e5fc8aa106862a4a5fcc34f06922fe2634c38b220516de1289437103e214c38a92ba815348a42db80a898ab0b641764c53862223da627c38d05d9311e77e81eb063223da619c5991df90e3630e838c8033303c5118c33152600645fc4c23a106356a60fc2a3183d0f761ee80ce898f131c0f54c1fa39e027236cc14503d500e675880391e1502a605486d8982302a4877470181521c02606c0a91c192f5e0548bd6949b02a4526494181522502320c0a90c8122ee05488ba980302a483642f581520bd2224c0a908912ffe0548c0c8df702a437d485d815221725fdc0a91fc92fb60548e3897cb02a467d4bd5815245ea5e0c0a91b812efe0549224960702a45814bab815244b25b8c0a921590c36054830c911b02a444644e181521382107c0a9041d2db60548fa896d702a46114b21815236f2462c0a9118912160548484963302a491c498f8152263a0ebc0a903ad2c4605490d4960f02a48c94af9815237fa57ac0a923012bce054918c95e302a45b54ae98152359a56ec0a91dd51b2e05486ca95b702a46e34ad981522bca4e3c0a9138d2b5e0548dac93a302a44e849cf8152273a4afc0a912bd16060548580923302a448c49138152244a483c0a9120d24060548900919702a446548c98152232243fc0a910fd21ee054887a90e702a4439482b815220aa3cbc0a90f2d1fee05487fa8f2b02a43ca478381521e0a2b7c0a90add155e0548556848302a4120423d815208f20efc0a903bd2b560548d1695a7015c2894ad1862623da567c4cb03d52b3654085c114fd27ee97e89fa908b2d5c5a48b55169621145a74abb97360d4c5394a4f8152460400d92ce93930934900499193922c244c84a4b8a8e28b64eb955c939326a40ac89c58756270e25c83a493370964a9c49918cd2566c03e81b3259125d6054935101ea43ba1f0c0a902a605540f983e0926f)) (q (ReplayFast.packedGroup 6 0x113650582eb175d0dd65d88bad169a2d844418a768223206489f80b103de07ec08880250afe0b4c12040b99bf2162a05ac431009a010caab90051e06118c22a84671ffe3fc42998e8c810f098404382751b2202e2043c72b00fa126c13083d10de2165405a81af007e0dd402d80b9010e1a721bac261016a06bc01f872b00fa126c40c847f089a022456e40b58e5609841e881990b2a0dd405a45958e5601f424d826107a21bc440c845b0b2a4b9c05c459584c208ec03e81af0216016c1ff92ef0049016e030805a87ff034c466423b80163252020c041009206b205ac0b5047658d205cc26107a20ffc04780890dda1f1c40c88b315ba02e4235926d02eb28fc82240b98e5601f424d83ff0112023c130881911662b7422683d10de2165405c88d9130a06aa05cc2e104c2250405c817b15b615ec0ba82ba91671cac03e83ff0112023c15282e100de2c2450e80e70222416c356ccfb16ad165603e837d15b90ffe05a826107a21cac1bac81906e90df61be849a86eb09840d7817705c206b486b90e7220a1bc403e83ff238e4ea420c82a70af600140248cf111b60dd415d91c087ff46440d6807d1832012c24d88db06fb113424340b59ff609841e886ed0f8e206457382e102ea0ffc0d581af011e022411a879506fa0dfc05a811087ff09841e886f10dda1cac03e823104720dfc2f183fe82eb165413083d10dda1bbc8e391cf0d5a08c40ba837d270e2b6a356c2e104c20f443768819035606bc11a93210f2a0dfc2bd94668b2b09841e886ed0dde2064886817b21ca13d415182352c06483211dc15502a61cac40c823b011206644bf80e7004908ee170826107a21bbc4598b090f8e054c8828ca30b2a417c11d459599560c220ebc2e705c2075c139c5af0b29075e300936705c2231cad782730e4a30741ce86d10d920f2c2ac8f6503ae17e42c684590d59307639287c704e607fc2fc8b04918f0a642ca8273183a18044634c1d84e61c946ef823c9167435c15191ce812305e49e8408b811602444c342d5920245d44a08db105aa22cc0ef4709954a0b8c38486090c162cca606c5091fa92f56341803a964f314c7954b1d8dde1bdc37f92af10f52c6618e81ea95d31954349870d105a4f2245fc8bf18663f7a564c0e918a62c724f9c1f103fa077a4eac455086d26fe5948b5313fe56ac5aa457993fa28442bc8a1292874e9c8954907937e085a470cd0308a513c624184f0837b3bf47188fc5037a3f7209bc13728dd1936182864d0611223611e836b10f5221641582a6864300dc190932a90eb250c2b148658666262242ec09b22091e363c688751759204683f81b11a9e4a423fcc0e10202465c853469d81da1a723f3d21721751f862cc815c88a7114c3f0804d1df91f862318fd908ce3a2422a8fcb08ca14cc7ef4453885e3f520f2c1e508a51f4e27d89d48e0701f400785710af62b22362c367188d1a6e12e8c6a8bff0764442403b82b607aa017c035005e00ec6fa45ad8b5a340c71845ad9c0e4eac701454f807a4d620c0d0a9083616c40c0454b868629b225bc71f21e90f3e0b5944484ef12dc30085f9079e45a425b85ff0bce0f3cad7827304ee1b144328b0107be46c455244b78a8e28b41e7d5af2149086e844821a82ff0a5c0bf437b854e168406a4275844e58ca0abc03f1ac204346cd90d1015a1e52046c4bf2846086200cc019254202e400980d10c720bb42ec82bb0fa602348aa8603009e09d41ba837b079e37ec0ab43cf854e102c606437ba6520f444eb82610fcd0dd637683cd06f909d695080b90036034417685d905761f4c1b3837504ea1ca41e7801d0fce1fec280427581a20f4413087e7061208b6a2687f8811b4a8405c80d10c720bb42ec82bb0e4a337c408401985a20a9c00c804f08b218e42ec860305a211a416a82e108ca1f4c06882751c3208b435389f3011a12dc3388089011e2b74012819f26ce16b41bd83030e624dfc9848e42896f023431c85d90032013c30182e105aa11a422c846d08ca176402782751c3203449b386dd00c222349418af10e62493c668835525ad023616882d50c721f4c17084690032013c22c85d90c0609d470c822d01a2026c0ff86cd011908b62ec804f0c061c0c236846501a209d46d8801b096e026c0ff86cd0d9221746ca8f3f045a3f5225bcdb10bb212dc02780d104ea4f4c48387950ce24d9c2d6924f0e623464938401985a21f4c06885d9081616cc00c8db1096e303200cc6390a9e1164a9a82d1081616cc068801926421b7424d401985a211a431c854f08b254d48aa840b0b66034423682e108ca1f4c2f392610a96271c44e86310936204c36e8061264655f44a38395061200646238aa307be321495e8c8a8033006460e454ba4c211a42a784590c6216cc17084650fa603441138cb517aa072482d8e1720661f84593869b236e152a2a7c2d1081616cc300863905aa1f4c22c85d901a209d49b386dd00c222348b48af101a2176413a87e70a9e08d425b408d8d4e0b5411e82d108d20b8466f85d908ca09d402784591b2a2ba43818b191a3a0a9c2ec827511c24a7c353809b012602340ad837b151a251c6238e289a3b0b5402784590c721c0c35382750bb22ba458c8d9508d20b8466f929f08ca1f4c06885b30dae3cfc5438d1d0f2a16b49b34d1d9726056c4c5801899bf) (q (ReplayFast.packedGroup 6 0x32841a1835118b903ae035818301da055412c82a70d0a109c1f0821b02a6055403e82ed211203ac0bf843704622b62213c1872a12508c02690b51f8a407c7de8ad31c6101ae0c180ed02aa04f412c842702f6542487284e500d60cfc1538685216a0134247cfdf1c623f747a186511f79109e21383e101da123c0cd8fd4891f096421481ae884f0f8421483e101da419c984842707c203b424780ed07c209648828ca3201601f4007815511b6027c8c88183002e054c0ec872d15aa3cfc57784691d42407c2b6901687c3060c076850120ce272a0c1c0ed083a060c03582a7009a0f8428088d087c301f4076841d030601ac1538005043601340aa868504b2439403e800f09360f841ffc47b08e101ae8e3817b00d5060e20e80ed0306140469b4183883a0ffcac2857101da060c153801704b205ec35484991056233c0f881c90396416c4da850e893305ec0a9807d001e0a5c6ee88cd250a150c93643ff81da32f20c1c41d02a6055403e800f009a086c14f8c190936066c28089250306230a035c15302aa01f4007806b20b224944bf42f5883a43942bc40ed83b2068c04d807d001e02241ff88cd01da02dc7509035054a3c9c07386390fc2412a00bc15302aa096403e800f002e01bc0d1809b0112017446680ed10ee250405b80dd124a48bc8e582f51faa28bc98493370c2a070412a810120ea2084a2d855d0a52324a17ac0890546026c03e8c1f22a619b417a401780fa003c00b817909ee0a5c24c897e89ef0554342868f239d126603e815302aa03ac00b90670c96054c0aa807d001e343c280829711ca2f9424c922f1215005e0a9815500fa003c32385810a02005c153821b09ee126424d44f78a02003c47281830935005e280819b0d524cbc27b823303e607c44369515002e1b6a27bd32f0336096403e800f15b2257c41588cd0ae215ec2be80b709ee472c89a464780fa16040cd8647054e192c354c07d001e33f2325c49305d9191e2c0819b04b2054c0aa807d04360a7c34282ed01d6232c3824581936a3f5228bc15500fa003c97388d882ff01f400786a910ed04de1958ffe802f096403e800f02aa08c465f81c711b623940e581c903e22f840a990e1026e12f40bf864b0c8e13f400b84df050e0a4c2c085e71c96145c54c8c0518da008c44c8a2f0c2a4d542ca4a9993a611d2408c11f064e2042542c383255e4f524fac779104d0e461c880ce90cb314c7ea45f3872e17ca2a7c64910c9041e0838d06821f043c2a7487380fa21ca332c59921750ef60bb83bc887f1994346426b84d610fa4f2c2d11801218658c886087d32c641f4440d8cd61032419c39f19c50c76419831c8aa7043c2a94985846626120c7c2eb031d26ee1368a848f1f09ac3c7449783aa125a4d9cc531f791bee30086fa89c3138456a4985844e2f02490c64d163a4e7a362c6c5249d245e4cc8333111918ce1e683a103d221ec18586330aea523a463c33503bd22ce0f588f70626311a06ad321238e035244aca15068e2802447c8f724f207aa045c08b22090ede03d960904460eda445d0ed27ad212628482612a0d2066170829c83df034c4dd825903de25bc380442d807a33d489c842d02211fc61fb937915711cae070869c8dbf1d648c3469da446206c8758d2f11ad18dea04917915320d4455e4613a2a619b49cb45958b2a184a30ac615179e50345ab461597ba2f4c1a38be88c27312c60b8347193916565fe89b289d313a460742498492094c4fa457f8a3e147411892848af3471c60c456fa9822c822b4d15d078e31045768bf9187500be0178ce71c1200a473344ef8e4213ba02ec19900b914ae04b8b888a1b003c31b8916883701f40ad825b1821105e419831d08c6105c2868df310660c7422a92f10aea275c27e943d083655743c6852b006e00cc731452b9cd600c4757450d9be620cc18e8417022a1154a2684330a1a14ac419831d1be6105c21985028a573d7c31d849a8a1b123402d850c883720cc18e8df311f6105e73080371cd10c7672f8e6700623aaa166c5a513c907b65938fd8836f105c27c841a832b19a446e418f8c2a184ca2c407980260024424810d21a215ba039c71104a211340398893032a033c17382e105d215e450985c100f101ce2268711030e0d1403982e7124248b4410907513920b840708b2a80e71134173844d00e6033c1a9818f00f3285439481e91406441c50540738e224fe440e876f103643ac2268353031e0b841a28251072e05142f981ed0a7222542b08897028201e40398221036e0c7450a888b111e27f45078a030e5219a439c90d30f261e6c30282cd05960a3c2b49014863b0b9c226418f889a1c4403d922d225e225440d88210182033c3dc90751392088411180e1031e04f4189831d12764b441708b2c889b1c4435a8187089a01ec92c922d225e065407d889510420304852834f1702033c83a8b5b139219a411180e1031e2cbc09e861f27ca0a448c2914726f62c02226c71104a211341a2834f16b628142999437103643ac1718b2f0a5612345c0452ba32a528c1439022889b11349378251286e206c3f695651126033c38886b5083a15fc5c3852b0bfa1b7ca2b8b8516b6123491b8ddc8aff072c2a1892f0fe204f41d292d9237a18c411191fb17011136226853397160bac502444da8c611320cac1952459) (ReplayFast.packedGroup 6 0x30ac61e892503962b6206ac00100d71a2c0a981550346066c27f84fd0d5205fc06a840880cf054c0aa80170346066c03580670d52258c06ac2a719d20afa033c06716a61c440ec807d01aa46dc6078a211e2225945e98c170a6a1d2c8d840d580d6019c000801709fa13fc0d18b530d6a12e40a9815504b201f4007872710f645c406a85710af62c1206ac0eb0ae6421c06a83a513a620d2075c727001e2c141bd882b236e072c274406ba89a0002033c6b519b6000200bc68b0001000e4158db3053900060a9815504b201f4007801701da060c03580eb050e00041f0819b02fe12dca69800300ce074c6108a25182a2f64a848c370cb2216499b82970fca23944668be5124a02dc6148f070d221a5c34c8c3b181237b417f946483a70a1c03e81d3181e28847888bd30a6a511c07086c7217e206c1c186910dce1a5c34c90eb1826300c16781cb2481074e8d9825729a60a1c0a9815500fa003c1a581d3046624940318b1b065a0e2429a88e30d8e42fc50f8383248d0cb61968b350c8e309a196c2570a6a238ca2386c7217e206c1c186910dce43ac95785a917a1074e0cd815504b201f40078ad911861d740e5829717e60cac25240678006005c25b94d300d60f840cd817f01d60a1c0a9815500fa003c6208c1b09ee24948d988c3052e109a001c017096e534c03583e1033605fc0758001050e060c076815302aa096403e800f0af25424001806703a6290c5f58c8f0682537c14b87e5124a191c64041d380fa005c07683e101d612dc12c8183050e0004035819b02fe15e4a8480030cde019e64d8a5107ce2164666400384b203b403e8017030603ac143800107c201ac0cd817f096e15e4a84806700061b041298a10800703b40c183e10006005c25b94d300d6066c0bf800101d60a1c0a9815500fa003c5f38c8d0cb2074c14b87e511ca23345f28925016e31fc306832d10be55ac6488773250a519425f85830aea38ea196cbe7076a20b4603869718ca32446f6905d1455074e32c933718920cb49fe4067896e0964076807d002e060c075828700020f84035819b02fe15e4a8494d30c960ebc29a8067147619640e98a29145e0cb44ab41d380fa286c1da815302aa003c14b87e511ca23345f28925016e28dc30681d30d7e210443441d38d221a5c34c8a3d0ca228c2033c25901da01f400b818301d60a1c00083e100d6066c0bf84b70af2542432583af0a6a534c0a98155027a003c12a928b0d8e42fc40f83830dca1a4440088530cfa1344187849d11ee019c3268921255e1f944668aa1016e074a1d7c017096e534c03583e1033605fc075818301da054c0aa825900fa003c1d783bb166a320c51c93090cb2095414b87e511ca23345f28925016e31f4a2d860d103620b439a8c070d2232146308651a8ca41746f645798d7215e4328864b18e51ae663d8cb10cdf0d448d946518af214d43258a3517c64a2c12a881b217e43ac37385a88c97095c360457998ee4c6c52244b78306005c5ab84b7195231e46578cb3072645f228cc15504b2416c28c9119223d019e12c806717c912de03583e1033605fc03e864a87c301ac076815504b201f400781af21ca0f8421b81ef08aa124c46c90890dc5000e12c807d194e30c46638c87148e5424575400181d60004035818301da000a1d7c07d1472322463982552a124f6464140038bce061c7e28e3100ae0a7c45f8efc800303ac143806b030603b400b815302aa01f40078187136a419c148829710e61f94492800107ce12dc1d784f70af2000c659457986a2000c63d43e79882326c1a88cd4875f000403e800f02a605544da80eb052e1f944928291050e005c25b83af1976294c3238bf0875f01f400b80eb050e26d414880ed001e054c0aa82970fca249400084b709ee0ebc46680b7013e05e40c1813d04b207641a88c7b1486542412a850f0ffe149c3378afd07cd13de6158a270c8e2f6a1d7cc3519960d44645400180fa003c07589b5052e23340aa87e5016e054c492809f01da419c5f2887305220a1c0358183002e04f40ec8001075e12dc27b8b570a1e15e46168c890c2b0e4c8db457984ae095452044f780fa003c0a98155052e1f9449288cd013e0a4427b857900fa003c14b88cd013e0a44143813d03b2143c30a8b351472191e5b4922c8c2b14d42698801103e156a287c5e70a1d15e63258c7089ef179c09e81d906a2095c27b8c270a6a1ffc287d0530ad913de12b8351050e04f403e84f70712286429a88e3288e1ffc40d803521d6270448744f7850e48b440d90eb232a2ca21d7c07d001e054c0aa89b501d60a5c3f2892505220a1c0c180ed002e09649a784f716ae30846148c1517b2534ca84860d232a0ebc61b90eb0f4219643e186eb0d724f5a27bc07d269e03ac14389b505220a5c007815302aa1f9449284f7197232645f7919507261c4c44544f786a22e22000c187000213dc0018c2089ef3ed4001ce9b1d52380402b8591085e3a2a000c13d00fa061c25b8003071213dc74d8ea91c0239dc12b92e307ae16942c8800104da290450d87430cf2200c7834389944629241a88a38800704f412a84f7166a235474d8ea91c02015c2c880030d7a144c8eb8e95085e31ca001c0571cee3a949c1820b1a523a341c4835b000513de29a8e9b1d5238043ff80570933164428944279596)))) (q (q (ReplayFast.packedGroup 6 0xe2c17382e114262cf45d780e10a6e1ddc87f41f984a246248748c6883ef2f240bf80cf02e22f0c49f8b5516f201dc53f9289103a1dbc39485f311262ef41a286b1045a2d9a0bfc17116aa01dc53f8bc303ee2f2c0bf834502b22d9a0fbd5af02e105fe1098bb700ee29fc0b5938d175d05c603b829714fd01de5d7807d1426084c5db890d02e2033c0008259178609540bf8b8b0dfa228c1c1881f1042201c83a81f91796177c2a28bbd266601dc5bc8b6702f207da0fcc23502ff2ebc0b880cf178605fc1cd83a116aa2de48838bca82ff084c5db8baf02e2033c5e1807d14262c245e4865928b6207c40d8807101e05fc2a18bbd03f2151c5e541f9893e14d44aa417f96122f245e18001175e084c5db869b02fe2de40e5886f177905c60b88bcb00fa284c1238baf178614dc2ae881d0ede07e41308b55292659645bc41f983b2084437e417180fa284c123818704262edc49e893917864a2440f8821104e201c83a87cd239a2e2c0fc8bc9042a088c0b9816f02e248fc0808b67018a030c03790d71b7e1cca0fcd289104e1f348e68b8b104241d440e88410ede207c40088070e22084c5db8baf0a7601f4509824713222c245b3838316aa477c0a5865f21fe224492884d30d2a088406281f90842040210ac213176e2ebc5e188ef177a196426d893f093a125c5bc421397862ebc11e80cf0a6e08545c585c304262f241a88b548427084c53f899116ce0d0c5aa42158576085415f916d17910afe10a821314fe2d5429b807d14260954450881d0ede524c2e78b788577194c339866716ce2f24450881f10a62d541a3906e847b08542a38215047a56bc1098a7f042a335c5c593e322da2d9c5e4834b236508f610a886d07060e8437e42159796085429a8bae842b2ebc5e58215019e084c53f807d142613545aa871104aa158c40e88410ede207c40083970cbe052c8a181410d8e3e3c34986950ffe12cc2cb87fc842b084c53f800100fa284c12a817b22562ebc0379447104241d408080dd197d084e5e1823d17924fec40d90eb10fa2e2c15d8a1304a2084cad78bcb057e2ebc40290ab16ce194c3748185067e49841438214857f08f45e4835316a90aee15d82e717150aee5e1823d10fa2f2211ec23d05ce0a5e5c586cb23662f0a11ec23d1732284c03d8bc304260a5c8d98405171656bc5e54297847a2f0c5cc8213030e09dc5e5807316a908f649987210e522f2c11acb8b0dfa0e4c5aa42158b522cf2109c18717a908465c5839116a907de0d3806f046a040406e81de83e70f2c17641d39aba2d5a0cdc8611f0d060e2cf8af88303380473a96311d2905fe0008259042505562d491e50595054e1a686e5079d054603e82270462129c89e40ed90a620ba06ac00f1a0102e600082590bbe07dc6c84095800256f2035c0010421005e0008150800b1c9404a400180020b840aa807d001e01ac0f7800500d6000412c8017010e026c42e9067054e08549978463086d005e002806b00020ba40a9815504b207c41cd87010172005c83381af054e000c99789e50ae2145c4ea95848173054c0aa825900d607c4380800105d202e400bc09b002d02e6000839b04160014035815304b2419c87282a724f2000c99782f50afa10dc3a682f0800b01ac000815302aa096403e8005243242242b885730aea02e410581f10736328c380939705760a94833919121ca02fc3a69055195a0bc205cc001243215c48448259010e0a94a84885d086e328c3e7406b800256bc03582e902aa04f412c807d034602e41e8870b01aa03b41538685000a33c4844905f111e123c0bf830f16ae2d544df8b59168a2d0c59486790d320d7419382c882ff3d1c8028feb200638fc7468a9724861102076c0b901aa00040d182e900fa0a7c076937f16aa2d4c4ff872b165103b605c8001053e03549978873034656bc174825900fa061c2be882b03e6072c28c878d13ba26fa06ac25900020f4437795af05d2054c0aa81d900fa003c8e7939f23ba21cc14f88cd17ca1f9404f911d124a4e5c8aa849b083a10bc592906b01aa3cc4737850f1e1d035618d873b135a3a5205cc19b00020e6c06a80b901d7184c19f40b981aa01f4007815302aa096446589250002066c1cd88c903e2081c035895f119a02dc075829f05d201f400783cd15ea02e485485a3085e1402075c15504b2232c03e800f03e2257c46680b701aa054c492800103360e6c46482070416068cad782e9030e4554983830b0b160604943878d13ba413a06ac1f10346000417495af02aa096406a86852a6a20aa06ac001073601f4007815302aa09644658925033623240f882070416068cad7806b05d204f40c3849b083a542406a9219211215c42c785730aea53248908675079a08f4359851f016e233421480512376223c72e87070a26408474a8f63201e404c32287de81ab055412c88cb00020e6c0f8820b034656bc03e800f054e0f34415895f11122b5c4668b6d220202dc790406b80020ba40a9815504b201f40078b090d1613fc06a401781ce1e52000c00100d6005a033c06713a503566e888ca80cf382c18d8022802f01f400080ed002e12e44c883a50d5e086c1764017800212e403e806701aa005c27f84fd01d603b68b6850d0d1d03ae0a9815500fa003c61a8c411836302c5ed8c2518721c7c12b94a32666) (ReplayFast.packedGroup 6 0xd640b383bf200227dc0e086f482cf28fc8ae8b23175a1c741318d03049215a461b849f187505964eb8da0825705940b38738822f14047ea41158cb620c2089c01f1afa44cc85e4109a2a62c043dd40f7a33e340cad440d1801204aa065cab109e5007e00f807d021209dc07b80cb05ce03448db8383069a0e449314109819646cc07bc495003e0b9c03e80f70e42354400f807d05ce03dc8588fd507be19a4af740f7a146303206bc5071fa9032e1738b8905ce01f453882e7168e0b9c17580770e36032c5ad834502d217f496c40cb803e26a419282eb00ee0944173807d214a2e3449b8b7f09220b8c1288b8127f6206c3f690eb126e2cbc0c891950b6e1f8a00fc01f05ce01f408980cb14d62a0c1c980f6819701f400f81130212032c12d82e708360454a158495091a035c1b79237236e0e0c6af9119061a3062089c2e700fa044a065c01f05ce01f40658113968e2e245388b8f092a11341b740cb80fa007c065810996a60d3c53e40cb85ce40cc8db401f8196149c24a82e7003e40cc29d807d05d601dc067909f02124fb438e877114f904265c482b7171d032e24a82e7003e40cc29d807d0196033c84f8b89171e14e415b40cb88360344089847108720b9c03e801f14b640cc1e087cb0fe612348db8ba3214e0b8c59d401f8a760b9c03e801f125e1e3472684f12019007e084811301a2106c09e801f08e215e45b5401f892a045c1738fbf087204f41758077091a045c0ec8109022614ec173841b00fa4034962801f00e61c3c111816317122e8c0c984a712e2032a08bc1170212044c17383831abe45dc3ae813d0af3058c173807d003d151681981c91abd14ee1738f7e86ab2e3c1a78a82856f11345314217856e2ffa068c0d1092a179c03e82eb06aa0b9c0898109022e15e4246846922aa1a2c4eb85030a8a26249df82e30b16167c90c8217033614ec2fb458b822e0454171835505ce15e44eb80d102120bac8aa848d092a01f434585030a8a26244b98d5f277e179c20d82a726fe22a44e9884c8af30454a7e85f90c0245a41aac2e705c6125403e85091faa179c175863706aa428c2fa85792362094412b8ab708d225f22bcc49500fa14247ea841b04ee11a40ad87308a5711044278df684274e6c44086e70de6084a07bc07d2559039e407947081973e8473e80f70196338205fc0e7017d106e295804b0212106a295ce490a55158e82c82a68a8b48dc0c285d703bd14ae17385630a8a118c2338465092a01f4295924e8ac715142b182e708ce118c232849500fa14ae2958a2d0a11158e173846708c6085c23286db212915167ea868b05ce01f4852453b80fa0b9c52d82eb0e1114ae48383aa8a331c7464b8b8c803f0bac03b900d003e14aa209c00104ed0bee1738412824f049c17d442d821a10b21d7c2d705390b161d7936e8537012c1d741dd814617342f687e7137620e40ed81dd211a433c76593bb02360bdc162829a8a2f51347af8b6c8a1f26ac067450da35a49fc8c344f786da424449b8b8929fe1a041b644f1829207aa274c07d001e03cc48191ec882b1c8420a44db8c761cb2225c44b090d134e000896f20ad12de00087b2896746945c640b38166560a253c60921c64722252c74d1e7e04bc398448f802a423c96544279bba1402133c2670b51104e209842702b6033c5a686d914ed109e5058413084e2eb403b95b107360e8438d841d14ee093433b82e11bc62cd41da860b01c246c4ad592230b222ecc5b98ba91036208434c90eb105a41d42d4866104ce0402213cbad00ee0dec664841314ee09341708b351726038403d915a882701dc130800f082612e400095af1992282c5d98b73175a1a6412a82e1166a182c07083bd084e0b3c85c806f011e4b9c48e85270885109e4c88b61076613f48ff8ba9103619844164413819e104c03b899105c22cd41da8bb307c240a45d6871b04962d845058ba916e603840b9922d037227d2210d08f07791056a8e8689221e13bc8a54413975a01dc58482e1166a104c12585390c162c241c1891f1246282c07089d9230e4e0c48e85e91036207406180c5169a43ac3b7814182820552209c6b50bfd0f9e0ad86d887c313f485843cf800244aa1ddc953128d0ec64ed897486f30de411f43af80024202160c8ed00020b020bfc4df02fd0e260308bec848b091492989f886f7003c4eb8a4b289a13ba1aec00104b20ef4494808f11cd0d363909626868318e4525432da11e1e5c0af812f09e10c3e990910515b50bd61a98fd485e3043467a42cf800206b2164c0010cf5063e0c78918853708943de40138012004c14d88dc857f040483a877a8577003c0ce81a5011e022446489871636271a14bcb5f17ee2e920c7c305031e2dc211ecb4716ae54dc5a941a9800206a211ac89d25062f5c95b422d8e523d7a110d40b1fa9027604e805b0935085616c932e842745748c78c811102327a108c37f22a217520fbc3551fa905fe20984150afa55e20b8c041248905ae09692a50002057a0a9d0e922cd01de5d78bc302a61c5c03b8a7f04a2084c5db948916a9054e1098bb700ee29fc5e1816b179205c4394817f019e07dc5e5821116f20e7410a85270a822ebc5de81bb0dc2453440f881b100e203c0a942158d4e1b5a108cb55179205fc06781b9076205c41098bb700ee29fc5e1825102d6)) (q (ReplayFast.packedGroup 6 0x42a35cc01f1a251ace00f8c668b37007c2cd46b1803e33aa357c01f1c95017600f805c87bb007c1ee46a9803e3152352c00f11851a5600f8a4e8d23003c97f4689801e256a342c00f130d1a0600f92c881ff007c07f467d803e4a0a228c01f08a119ee00788ba8cf3003c8b444a3803e128a0bec01f02f919d600786fa8ce3003c4d8466f801e26f212fc00f04bd199e00f8812839f007c0e7465f803e41a2328c01f13d9007600f801c8c9b003c8ed464b801e3a5a290c00f0a4107fe00f81fe8c8f007c590463b801e34aa31bc01f25dd12d600784b48c6b003c3384617803e27da309c01f24dd184600f937c8c1f003c6ca4609801e183a2ffc00f15b917f60078dde8bef007ca5445f3801e25b22f7c00f139d178600f8ae4843f007c10f45df803e57fa008c00f0021040e00781028baf003c47545bb801e23a22dbc01f2981168600786168aaf003c2ab458d803e17ba2c5c00f118103d600f80f485db007c1764265803e09922bcc01f144d009600780248ad3007c5054563803e285a2a8c01f13fd14ee00f8a108a67007c4f14523803e281228fc01f1429144e00f8a008a0f007c50144cb803e279a253c00f0b19126e00f89fc892b007c5044491803e27c2246c01f140d121e00f8a4488ef007c507444d803e291a225c01f1419111e00f89e08887007c4f44441803e27aa007c01f001d109e1cd905f03d10b262bd8419089504be097803f05922a7220dc04905890fce052931d03b2172c3e887d50fba20ec22393c30a164e0219bc01f09350c362658d3e85d7007c3714117866e01da077c2ed0d364bf206dce3707ca3fdc0c385910a2601547a2829f07ca3fdc1d340a988d6124c245863508ce086c1f980a920b20a9c0c88552815318e484986a50e461a84914821b05d20cdc07786b505d6003c20d82a3007a0b9c18680a901b6473c2a889b52882045a20dc6390c46019c705892716290fce31c821b08ce0cdc39182eb001e452c2d189bd07e632f431c872322960bac00784670436168c4de83f30916158a1f9c2eb1a260a8c0c88610870b3d94153437d88ee4fea1a0c17906fa0f3a19bc21b05ca0d041f983bf216e0cdc1c18f72866f0fcc19b838501820d041f982eb140e2e6c20d8b30870b0d041f983bf216e18e43118427066e39f47778fab243a3d5a19bcb49077e18e4a9e8337070a20cc5b744278bc6109c1f983bf066e0d0485b86390c4639f47778fab133e3e8a213c5e306820fcc1df90b70c7207642208ebb1722109a220c1d90bc60d041f983bf216e18e44198427aa7a39f47778fab0fc23e8a20dc71923ad105e88a920e86830d041748d2686830d041f9c2e916fd0d06174834107e6106c5878b0b161a14a420b915c88370ba41f98417172e32948ae441786820cda1f9c6390e4e05821e0c72912950e7e1cf86da876318e472543939a6214221c8c3cd1aa10e1e5498a77188a0d1460743739a621a2a1acc0010bbd0436086855125250a6e31885e11d7649aa089c5970fb61fac41f8441083a044a131c5a12b09044602281108367284499b8b89167616ec5e2419186e606cc1fb82e906920bac037848b04c60f7417582e503220a6c5c4871917890646175862303224ac42999537142906463aa90750fda1f2486c819084c7122c9e785b120b206cc17482eb00de345c131933686930d6404d834903660c36174830d136a0df61a4835901360dce151960286930c341ac808905d6003c04788e501360ba412c8001091636441a489b502f20b940d580d50886150c21343498c720d22186c35901120bac007808f11ca122c1b982e506190dce1ac808905d6003c04788e504b200046c883830916114c04d82e906e64afc0bd81ab09be56a47cb437386b2022400082eb001e023c22184570a4e114c04d82e903b218e415294f91e1a333ca95815d1f950d6624982e684c70b9412a826318ea516c1a58821236a2cba1a7c4351fa90d2652589c2861b0964175800f25ce244a173c2e705d60b94174806f06920c347ea434985ce1422186c813214617d44f78cf704c50b9e173830c836757b40d9430d85d60b94174806f1bce58b416e8fd5136e0c343f742e785ce140a186c3df069231d2173c7271ebd0b8e1b988c8856f1fe467c91d285372e2450887af1745042e39f800100ba042c9494263971a28545e281c1167d05ae025816a84b7508c0c28001133509264a88974844700044a141938afa0a6455a417784ee3f520b3ce41250105965468c0c827722a48b940958a0a3f52048c7ad277d01f600083b080b7010c0d0868a8087010cade805b0096010c04a879680b7010c27f809b2321010e048917100fa126c22a80430d1656140d1804d0ae2016c11980f31109016e02681a309fa513470e40438d1601f422a849b0122010c02d84fd02760134751413b88c601f422a849b0122010c24386f909fa003c0c9805b070e44f4291887e808713f4231807d001e25ec02192f1027615d40b2409185361a2c0b3807d09fe126c02d845509fa069c03e849b02ee513424387cf0afa02420c9c07d09fe126c02d913d09fa15c41f98adb289a0df499f405b88aa13f4978944d0ae2121c02d87ce82cf01f42318a1d09fe126c079823308aa13f425f851f08ce14bc026841708ca08e40c38677034e01bc97884530b1e28b451f89cd1e56) (q (ReplayFast.packedGroup 6 0x160c2be83050c72018402286a9094617bc15181390329018631c816722a90116075801506121a2c02e813901ae06b4035809d008a018204ec0eb002a0c2431c800f0c920c1435484a3013a2bc441b4139801e03ac00a83090c9215d42be8305043218e413884f3265e08541188df105a21754366872c801f03ac00a83090aea160c2be8639001e54742f7400f801e03ac00a8309060a18e48aa8469114a533a035c63922a9003e0bb80eb002a0c14acb809b0d16003c00091910df603ac10c8015061218e48aa8469060a229417685750afa179c2ea82df0706181484083f11e7e4c2403b83c31705005609c8015052a04b4075806b00ba06b400d800d043218e416c82e1039a160c2ba85ef0d12035e54680d6839b03ac183801502720b5c58882e105b2006c6d3812d026201ac02e81ad043209941d891c709e61bbc37b81cd15e6018200ac0eb0272005431c820a80d7005431c806b04170bb414e934902ce54d2035c2a3025a565c00a801b001a0a5416c82e105ae2c44132820b060e01ac206846f2221082e0969597002a0864181819510d6533a0cac465222104e609c817780ba0a9a09cc68b025a565c07594cf0c7207fc1e58b1105c212243604135935e340c75640eb8c7204d4075813905c205dc105828104ea003400d82fd032a237437781ff0796122434a42818c7204e419995ad009e2be41e681fe84eb013c0bb813501d618e4105830b02724e7488e8bd4844318e49ce953504620cd42ea83cd15f1082e30085f9094e0a6486e82290262512a0bbc13501d60b8431c915506020bfc392848915e9059e23488a48273026c86b40eb826a18e434082ed0272026cacb9105239e05e41e78703009e03ac33681ab185e175209cc6390d02508c176868b03fe06ac0bb91550e0e059c09c859d07e2523c4b141398272082c8b181f683570e8c1d582ff0d4e18042fc85fd0d9a22b425341a98c721a0209cc4a503ed04d62368060824318e434082a680c31a2c030409d80ba18e417540618032017431c8061013a419c09082ed24c2429406b412180c218e4ad79155024244749cb41218c7256bc8aa825d08d2130204ec06100ba18e404e95af05c254d48aa86cf054d0276030805d0c720a9c354806b245e45549e881a902c901ae31c9279060e24648aa86cd19a1018602e863900c24554350864908d20a9c035809d0d522bc40b29105035a0dfc93c409d85c222949a4406b80ba18e403082a70c9e1a04170909d21ae410c06b8abb08ca3062030c06100d6021c0908469026a02748df412180ba01ac1708061010e18e4a9a82a70d9e02741859233147e11a4822409d801a04e4140812080d7018431c82ed0b8a180423481350c3221b48c2406180ba18e466282a700c211441d1868107561aa415d86a70d9a19d457d406187960f341708bfb05320ccc480804f094d017602e8bd5013a01741518cef054a018431982d480c301ac02e809d046a0a9445984651db211a44a78b4c80bb01ac02e800104b206ac5628469002d01760308469013a01741d48389237a28fa030c46900d6411202ec639066e017404e86c90d9a17e430086fd0c3e018433d405d844218042fc8639054618d404e81f308d20bb4b2c808f0112335c03582a504ea017493c83f50542040c1968f3f169a2e4c4328cc28543088431c808f04ea335c842427588d20274300863905da4e4c110808f011207cc0358a1d04ea17fc2368459017d08860358469013a105436486cd0bf2180431c82a1089a19d430780d7044226e430583c8889b18141e4c09d0c720a8417682352b5e01ac23484150bce0fd43988077166a29dc045939b089a331c1278ca6871318e419b42a185460a9417082d4813b0274234806b08da1484ad7808707920a8433e409d80d60274234846d0791027601f806b0c721164027948f00d60a9431c809d010e0a8c16a406b80d60a8c152838907220b521c4c45f13ae513431c8521045a1ca41c483d104561aba290c2a3054a0b5222fc06b0a110b5631c8337003233b2035c1a5033a1c2415186392a6a01ac170870126424f3c27284fd23da1cb416a406b8c720bb43849155011e068c04482a311f60a94035924f1166331404680f71a1e0c1c669839b08be148451f89cd1d1d117e22f940e80d72d24356846908da01aa356c6390e1254d4037870b264213f4356470b8c721c242f3833708d2226c47d91bd06565312384c2a3054a01bc31c86010bf20cdc00c8ced23da1c941c981a3034a18d4b2c84850cf222cc356470793460b849bd47058ad22eb461f8b9e81e318e437e80f10d5d1c0631c83370dfb187c07983b08df74c1c00c429b8bc60a6a37ac63905d90ee61c391b3181d03b6386865901da0ee2375c3b501c21de2372c6390c463eec7ac8ef1243a39fa371c9f326991b86130809b21c9103e20786dc81df2d4c9c18b28803f007c07743b1803e0ec2088c01f022106ce00f81b28577007c627407d803e01f2124c01f049102ce00f80b280cb007c0324245803e0aea045c01f0489003e007808a8daf003c91046cb803e401a20ac00f08290dee00f837a846b007c11a41f3803e07ca04ec01f0139035600f80d483df003c0f744ef801e13ba2b7c01f0add1b1e00f88948477003c11d46ad803e1ab2360c01f28b11afe00f89be8ad7003c2b5410b803e) (ReplayFast.packedGroup 6 0x8b4164822b12f60e441e84019800e006400e9307053e47b4027401d805e001c00c801d00d203cc30f82e1255654f41d5847480d318e403b82bd0bce2cc40bb860b050e18b4aa0935510960874243882310e900be02e8465197a00bc9838069238e05da034c63922aa00bc00792f3000e1204983801d08b211a4272806905ba05dc99788a9025a4e5c2bf8091147e01fc03b88f90aa223f45a986df165102461e6888c80ff28fc6e54069800e120c240801905be18e48aa802f001e4bcc00e846508d201a45ab8b4d1cba03a42e082e125561652034d30705c218e41d5872d0d02368a017c0070032007402e846508d2003c01784810906013c16f829f0a1201a4a83924f04c20eaa00cc63915c60062034cb4d1a961402027c00700ba003c42482dc805f01742328cbc803b0174234846d001e088c284400b897e467a003c01d0016001c31c8337005e013c096800f0c720bb4205868100d240dc55a406985b2245a027c01d079a001c017812d0c720cdc005800f08160b841398916805f18e4232845908d2001c2f3902f009d0076003802f0c724554005800f066e006400e843513ae0a9c2758159035100be0078639066e18042fc86790039002e034800b000d005685295431369002e31c8337053e4914005859f001e18e4214807f05da4a8401780910422089c118912307a248ac00a4091801e18e46a28159003901fe007842908d24914006800b260e4c3431c82e100fe35141858db10cda4f948aa9185274e144203fc2e1260e42242cf807f0122174c30c861d289a51d417f8d2081230a7c04882e1248a0034983930d0b3e0b7c4cc82330a5e06ac10840918dde1bc48c282df002a08cc366911a80ff167c00786390bb2024c5714069a48a009c2cf9395260e4224986800f0c7201a414f82ed0586116419b8469083a10a403f8090812719e41b3801c812339fc7408e871bee39c42c9855480ff07ac03f8ec31f723f247eb931d24b612a203fc07f0122338479d8fb71f62365c0f187930ea24c72048ce2b0952388a03fc7d10fb641fc3a9807f1b2e374c712407f9e7a269c7a04069800e4c1c986846903ca00be92282e10b6e11a42cf863903e60f3434a8b0306d2229411081de800f0e2400786390bce10740038465086a10a4236846908b20a7c00c802f09fe13e4a2689d709de54d48aa8da1287a0114195806900fe1a043338973154a084c1ef407f8c720bec0ac894726a22062022c63920b62b2417d93be805f001c14f8465083a18e401786811ea500be003800f0c720074236843508ca0a7c01784e308b211a4214841d077e075c1e5953522aa01140c384fb04460ea431884bb147e01a40f682e108420a7419283570f6e1ed43ec878707d60a0c784406981d23a147e38fc11f0238ac7db8fcd006a22d40528057051a1f42022c469001e119428290a9053e138c022837519fe06f2022c00f0a0a42a414f86392a6a0f2c2f3940b05c201ac41589b91166500c30581d306564662003c00f086a01140078639054e167c9838459000e2b8c8aa87ad08d201a427f84f9160250f425d894705f62eb49df819b077101a631c800708d20114153859f291e1eb4571800f248a4c1c00e93bf05c20f2c1e685b7030613844a3863922aa54d400781090fa60dd2003c045054e4c1c2cf930d248a009c22c800703361b4400685f90c9a19e4034811d001e18e42f384fb227a097c25e804f928e013a034c6d10c72179c934804f8e0a01da003c6b5001e10a402284690bf2193433c8007044656bc9314007883a013c3b1863900ee001c0f58fdd206201a47a490191f120c9c0f18ae080d323dc08f85fb06c5001e5ab81eb0b7a001c47b811f00d20fac1e287d11eaa204472940699c8a40447a580a50f1d001e9348fbd1c6208dc3ed8765018e01a4137811f078a053c3b08f41000e391a034c2370fae205c7c08f3300fe14fc12892da809f3aa40c08e88808b003c21988de801f003c31c868b009e0244022905b02e207fa022c045009e1a2c0078069001e024402782a5008a18e404d88b3012607cc244824881231194027841d01220a947938bf5202d024602780450d16003c034c465091211a421b813b054e01a40b893070e620dd2027c0450c720bb4068809d01220114345863900ba07cc1e682a7009e05f2068c091008a1a2c31c80d1010e05f2068c0450de902763458091008a18e40b8817c81230244007829f013a0cec19c86ff047213b41d8409d812205c4345811d18190246007808b90ca3c9a035c29d01a220aa027c639220a435c56b95fb00050116022805d0d16013c15382e105221602030d105096d013e2cf80450d16003c8448171009e0b8414f91ed0bb219340b2404f808a1a2c170872f246e533a022c68b05c21194234804f02e24c1c022404f80c218e4232843708da1224170804f0d16003c2d982a7024245cc10a806b03fe3fec42e835d06f101ae31c867501210186152801908b21a2c007846d05c2026c04982a30c96533a007c00f248a0034004930721120a7c152863900c20054a9a91552846444420c916318322e4a030c061001e4914006930702e2422414f86390bce1c94ad7816708d221ec1dd8a770c0a01dc045939b17590186007868b260e05c48448469008b1cc40fb40158c7245541f7400f801e03ac00a83090aea))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c6828cdd28361e043c4908d0ea2218c12380cd055e115c245904d0a6e0adc5d140cd83b20d6c1d140c98c4640ec22a845b013e19942e6883f080e1e2c6828e92813f497c2cc86231ec21cec6828cdd083a1e1441d85650d6a122c22b8f7519b20d2404f40bd8b8e1744a1640b78c4642ec85e85ed132e171c05b846126323da205bd3191ee9028622b904c813f34143c2883b19ba42ec22b8f7509b23dc4262817f1edd01e60bb903280a318e480e873b1e5900de1ee82cf0ccd007e22981d31de238c47dc95a1000e3eec02880791f62028473f81d705463cec05b81eb003e00dc0cb82c30f02027c428908d00b21e9c7d78f590aa60b4c09b8cbe816f075c085842d01363d641e9846b03c5007ead081eb032e1e043ee809f06920bb412e846b1f6e007c34d83211eb23e846ea83cd08e61a5204fc78510761e043ee846b019e4f1c7db809f01f9028603c8e3108a6074c0038fbb1f62172c0288ef12b423ee415193990fc2101c4d08f3b0f02091c2d3907f0fba35f493290af017a47cc6e9407980a2114c71881d3000e3eec77895a11f72116c73f803300f23d642e680a1016e0a8c9cc8f3b0dca1e043c285a705da42343a780bd202a3e847d7835b079a07cc52c842b08f648dc46240bd87ae00cc15193991e761e0402c826b211a41fc867828f0c7a405408c83251b3102860038fbb0b9a116c73f80a31de20b0caca82b280f3114c22d8e7f00a236d47d084571f6e079c050405188a638c40e9807908b639fc7be80071f763bc4ad08fb901921e043c480cd03ae1d4483f845b1cfe01440f580bd1eb207340f240bd92c2178c79d82c31ba63ebc215847b05ca0cda028c1b108b639fc02882c30bc63d6405e83db21e502f60978fb280a300cc87b8f5912c2445c05e8f3b06b62144093805102063eca066c45b1cfe03243c0907f1f72075c7be80071f763bc4ad08269062a0c647d081eb025e3ecc1ed8645105231642e38f5922ea2a1c4b085e30f2a3cec16182351ba610ac7d740c9800e07bc7dd407988a63df471881d31de256847d880c91cfe01e47ac80cd04fe00dc0f5827d062a055c7d040cd8156114c73f81d3000e3eec77895a10f021e143ee80cd107611ac0678fb701fb2f7c9b540cd88a63ee471881d3000e3eec1a480770c4a189c0eb85cb07b23bc4ad082691af6423441491090c8618fc179882d0eaa03f42a840799efa001c7dd8ef12b4210b4178846b03d607647db811f06320c8484c8fa1030e01e40878fd48193114c0e980071f763ec42e583d91efa3bc4ad08fb904d235ec01980a503de1e043c487850fba1d4441d8d7d1c1e033406490bd0be2038c34b82470202189c31292650eaa20b42d2863f105107bea968ef083cb115c7db41d78b4e075a0f1cfa11f763edc35e8ef11f620f6484b8995224a20fc1ad863d0f1634f4ad240a188a6074c0038fbb0d7a3bc401995a11f724e64a0c87890f0e1e143a887bf107603344cb80a10c4e46e46b5839883af0a8c79d41d3854a38c20e6c1e300624c0a0dec2c500b906d64ae8fd483570a240c840a7861e16c434640718c1603841da8255286e587c8d895ab00d2206c413807100ea43ac87e85a90b9a028c0958021814e0654010412b98c61cf46aa812b0f2506560708194835301540c84195837206d40aa41918b9a028c01480810e661d043a2908d10521d3c17b8eca831f0374b0f41838342191a011c1910d16001c51684630e421a1c33189a9083a063c0be818309fa0dec0bb8383032a052c0d4834303d6123c0d191ef004506a60c181770706063c0ca916b16c906568db8bac83231a2c20e8392831f2e245c1818306f60f740be800702ee0e0c39085370296157440e876f24aa05845c3418386f6033a0c0c33708aa1b720bec37b000e05dc1c18b531fce033c125817707061c84174839d00ee2d14516871b0372149c44b816116a22d34341933307c22d3a0bbc721069a275c62141718eb246220b6c2e905f5059e115856e82cb026c0c8414f84620b8a09dc6230a3104e606c81ee826f2b141784121800224a208ac4fb0dc1041e2f38bba816f02dc08340f1800e1a3a075c0010b7d035e0038a9081a3001c2c440c7800e0e7a04ec00707421c9486f409394aa22ca048caf10bc901fe0c7848480bb18a4718404580f61012017c0010d2100661d98114801f092c123853a800f011400c807f0e4a059c7af8045003201fc39295af08b200bc02e85f90c0218ec003800f0a1221243e3826102f64c1c84786c915e2177422484810b422bdc797407f88b2011400c85f90c0218ec00382dd0c3e49842078557136a011400c800705ba03cc22c86dd0822003c300840f0bf218ec30f855709ce137c55885f307ba11a46d7863908ca00bc07492dd0d962c4c03b816d126e321a022c045003101a6b0e923e809f07ac47b83131f7a3d0c96d8e30808b013c022800e809f18042fc8678808b00bc2804019803200be2448006803b090455a8091198a231a00cc05d003a0a9c23484650c72006400780072a6a007401786fd238e08b4340858505a24814079800f045a275c31c915508da116428e804f0a9a2ad44f980451a2a04da027c947072a2e52017c05d289a18e41768159045a0a9c8e380f0803b017431c800f00325134003859f260e4914571829f0c0600248f682ed043e) (ReplayFast.packedGroup 6 0x5dc25c8d5f1d320d62048c091239504ce04d82ce825f0b6c58082a70836451a095c577239d00862d48055014600a4010412785c22d1a08fc34f1c61040681983ab200902a616c80a881e3365c02a8a3281a3052c8b0409991661b146e6409188b60344052810101ae03c411981c5038e07c40e5809908fa0b7c14f8d8b012103c600380f10de21be422b86d2821f000468640f181e2000412c8ce481e309dc06880a50202001c087829f05be115c11c852f145a01240788a9d15623f52087c27701ae0344003810f027a460c08f8287019228b4081411f88163f52087c0d701a20294080809105be115c297409184ee029400380c905ae07ac0878a2d02fa0244102854f1165043e1ba9263020f052480641038cce1dac1b640d184ba0e8404e845701a21a8c22d84892a9d04062a380c7222d03f616180a481f706a446b40e78e362054410884720ea206c3dc90eb104e06ec2968255076a182c07086eb11ae43f494c843b25d24d0402985a7014603142c8812b0321039608b848d172e487c5984025804a060205fc025017d016e012805a808700940214077804a01da06cc0250d7d03560128cd681a7009456640cd804a2112064c0250d0102f601284508157009425140a9804a1882052c02505d902860128336813f00945324085804a2aca03cc025157d01662c5833880a311fc36040398002060a019cd031e6100c61c18078805f00bc3b440258c4600942498116804b122c172821b05d2009420e803100de0d2415182e7011e02240b283dd019e00e45c08b2f0a462e2415b92b1006610e483a8b87104216ec944889f171d00e620e803925621d5483a87ed10421f248e68051004602144c8899280a301445d18b3b03660fe4a118bb480a31c7c85040398936125429d871f2946112ca1180850a3e2604a9b403189160b940188039093612545638287232a1e8c41188a30a7500e6172803900624dc424582e500722ccc071803100a229a44e490751042228c59d405180a20b9401c803113222cac1a18b2880a3122c17280391666038c018825305d2009459f85f50e320d2c5958341019e2cec8db847901f6079c0f084250ffe2cd201cc031091600e402881c117450146245803900a22e9c03d8a75004a108c0188253083a0ba4563828720b201645af809f174202145d182972365027e5d387130cbe477c3308173101220343d087b10f9a0b1c19783c7239a0aa417783830a1e1bca02cc341019e47a45d140518072122c01882e900462e9402883511695014624591b3174500e60128051084647ac3fa87a500724652028c60d006218ac01cc287158d00c624582e505d200945c08b2f0a462e2412a8039256241d441080308073148c12a842323d61fb440d8031a3fe00c2019c52304aa14b401990af0846597c8f540338a4641d4410923b00632e3ca2d8023171900b61d590331c7d0096249848b0062188c08b8025005a2b1c82c821b1cda119c705402d805a188c08b8025054a0b9c736808902ca116c233846b1e36330c7858f290b96107c7588039061900c60128033158e0a94791802500662b1c1528ee305ce059478a80590b560f5c0448349019e350417280c1005a18e4311841f048a3ac429e8ee9006207842318f0d03b900ce82c82a3005a188c08b802504360ba47088e0b0052115423181071e3602947948623158242f40f388390fba2e54298936a805b009431c821b1e59009604f86390142009475380a51fb601447bc803305d200b48238463209a03f476e93890b1e05749cc81e70f022e543ee8afe8067124c050863905ce02240198025013e3a9c0528fdb08c6413407e8edd083e411a019c02500a20d24067800f00de027c31c80a11ef2174475380a5006610e4134951b08e24074a0d93990a4e124c39d878105ce42343ee81651e324c7c6ea902d07f60ff485784ab01ce1d52028c0a10c720144245849305ce0b94122904680a3014401680a10c720b94231904d05361e32028c02d05ca118c0288ebb2b0d01463539586805b09e45638639014201442458493163d00961748025005a02a41d5402da0060ba401280a9206500960548639014237947ed809f05d20d2406980d9158e0b9472a802f050e02f4333802520060c6c0168f79104a4bf422781c90192080c0fd904d1dba063454a402d863600b4055827b0f0242343ee91090f4e11141ad835f01ca465480487a303160892012c0a10c720d2472a802d013e0b9405e8ac701b2034c0ec8fdb041a081c0fa8201209a3b744af80c9063e06340128f79023202ac84c814d0ace1d7c3ee87f7088a358c239904102660352050c09f0c46172c05091f68193036406988250af6277c24586b2816f4ddc1b3841307490286311809f016e400c4cf8599014242f441f878b1a0a3aa418f80c908ce3b32064c20701522532050c5cb0b3242f41d680a1107d02de2e58599217a0eb48fb883f063602863c58d05003d027e81d80b701420324801862324be027c18d8e87243a3d6a04fd25f0192400c050862323ee249c2e686bd013e11747ba40b788b6032480180a10b323f2447f8785107602da050c0c9200618e481c86390142116c75340a18c72497c7bc8fdb0636028c4d681e70141032631c80c92072115406640fd863e3962066c0c90c724074a8d827920720ba492f8f7908b6)) (q (ReplayFast.packedGroup 6 0xe6c3088637073a0a9404d85d7021a22cc4fd808308d605d204cc09507362f5204ac0950392097404c88d31b21026604a81c903d21bb41bf86ef084e027c058939f05fa004408891d10131027e04a81c903d21bb41bf82e11a9a160c2138ab50109025604a87c51b8602bc1bf86ed07a2098408240958c6e02142fb80472c7e17841bf86f70dda1aac1e8829f04524d8a042d24f002101e653b8011003719dc077801b00f212fc568809480f3006c07786770a0a04f47168463098d006e06c8677010a006c223809f2446207c40d88530fda033452b8673030a342484e83f70a124de4a728a5c8037021433b80c7003642a433b80ef027a01e404282772366037c329865b01962a7c11882290742364206fc2770e2e41bc42b8823024614a42ad401b81be0c1c182866b001a006c0988ab10c11031e03c8547018d021603c8113010a031c443929e810b01e4089849d213656bc0428125024e142c0914125824a488c40f8853019a42a454f408584ee02142e185290245049e38b84cb0882070c294869f0a2a203c32b411380f203bc06c8447013e488c092881f155a214c0668a572b9a001c28d407981b2033c089815d29b6426c077813d00f2150c34d40798cee03bc089812700f2207c42980cd14da04dc0ae94db100212740b284cd0a6a053403b4165827a001c567854320a2165c0b2842920890596567841d24ee10d48158ad31ca505760938079103e214c06690a914d904de0c28673027a142427a80a108f6120c09b8b070a86536c18b4137827a40bc4a7804d1315049e077813d01b212442238127104e1f34b278443220e132c097c69b08d624ea093c4910a6a2692089c6770e2e037c536834705f2215c4118079092214d42ad407984aa488ca23807881df03bc093812f039e157c40f881b104e200442987ed0f9a1344066849d022604dc248964f088504de33b81372c9e2a7c0428673030a342484e83f70a124de4a728aaa826f01e409b8aa8829b049455b41138cee04bc28281eb02b6049c0e7855f103e2004268849d0e2e1ffc1f28f3f04120364089412f825e14ca032d09d0ce60614684850916d65394032412f824e09542af881f10a60334536812704aa157c40f880109a2127438b87ff0cee07ac4a8815b01b204bc10481130a12141433981851a122daca7282e100c9044e003904b1d4200d422b903502261d4c98e4137a13a19cc0c28d090a1253943f8412fa08a037c282412781de14d4541412586a2229a077c0d901de14a40678123ab5e09dc8d98443010a2abca2d91cb238a206c21c81bf155503be33b80d90e2e156c40f880109a2127442980cd01de09dc2e181232b5e2a7a091c2770cee037c04a40ef893a056c52b80df0a0a297c76b849f0a82298206fd09d0eea342206cc14b03b200ea066c34705f102761df80a4802717a40a6871b0efe1df43a487e900264a6c4ce80df1ae1004e8c3882120ea206c3f68255018a34449a29379024642ba008cb4d01b22ca42a8809d16a600441c19145024d004606c8b29024e2d4c04e80770aa2461c41387cd104241d406c8b2901de033c1df91450f3200445ab8177026e15146af8a6b285619a414893e5045208e4066812f01b22ca400980ef0ad6033a066c06f1586083a008c67728c226d40008259077a05e493080150962004204ecb530a5214d406c80ef019e2ca45ac8b51012202748e2837b047a26d493080cc81b303bc5a980d90a5204940ae80cf013a2d420aecb5301b214d45ac412596a6036429a80ef00ee2d1c2a880e104ae182c451961f267a46c4034881b00521644875812521f9036607e82c316a605745ab855104aa03620aec0ef0aa201dc3058b5304aa461c9c1843b10364d048cd859100ee182c87585a900aa43f42e6826d0f7200a40a1872916a61c6c06788fd16b234ec010934d180e0e0c194414382ee0e8406740ef82ba05945a9853700ee154421d80ef049643e43058821108e10f440d90eb0b52169c35d814316ae05cc0ec91490a6e10ec037824b21f2208483a9299018a211c38d92e9103643ac87e85cd014609b4305881f1002209c0ec817f027a076c37581630d0605f613081a6828715441ad8b530a6e03bc0b280770c16092c87c8821108e41d440d90eb103e200438d90fd01c24a6421d85a925d210f413693010146173401485a70b22423435d88390be205f40bf814311fa05520bfc537112e133c1ed819482fb092c0f08c2c82e72d4c125807721f207645a3915d23d20e0c0bb861712f225dc3ac840082cb2ca40ae82e1168e03bc5ab8b53049601dc29b90f9104e1f340ec8165006245120b2cb47239a15e20aec0ef02fa2d5a0a6c5b90c0e4d82077c165029a2d4c125853703b22d0c33b8b53000e03641708291168e42548528525239e46dc35386ef07061b5206cc8f911fa15445a9807721f2206c3dc90eb02ba036459480ef083a16e42de860b21fa46c421d85a900e206a20b2cb53049601dc29b90f9104e1f3440d87b921d607642a888fd11f21e645a382e117aa057406c8b2901de061c20e811f0b7216f430590fd236206a42d4414d829a2d4c125853705c223e447e855116a601dc87c881b0f7243ac0ae80d9165203bc20e85b90b7a038487e91b111ae10ec03881aa829b05345a9415d80ee2d242e080d8829b2d1c1a5943e826f) (q (ReplayFast.packedGroup 6 0x2d745bf83e30f660d945b7402d823203740c380f300a21d8c2388527197a045c067848d12222e4c5988b9701ca21e4b0f80ad0c16048c40d881d0052030c2e690eb0ede04fc0aa401d890652f2006c0630002423c002800d005a16d48e38077019e1534007801d103226d427b401d803a018c000800d000a00b48e3854d034606840649261026e019a013c819136a0db200ec06303460a9c002800d00c6000484781a3002216d48e380cf172615345cb8b9b0a6e509c5bf80971031003603181a3030e004400e8027009600d4006805d01be138c1f587db0e9241ac62993531e2d00360168005006a018c000908f019e0074025800d0346004402d8b9b00fa025e03b848d05222cc4070869d172d01f65ae834720d5016e0088991172e0c245ae94330afa20645bf403580c6007402581a3197900b694e8062803b018c94e8063000206843cb82c5211e001416b80a5003a561402d8571103242a4280401d80c60684000879705ae037416280050346061c00880071e1a01dc0de8cbd01be393c5cb869d1661001600e8063000e13fc20e80eb034610bc0028457203e00b40038fdf1f7a3a247e580350a5500b600882e127e20a448a9841b054d001600e802d00fa018c00380eb01620e0c244842f00020ddc27f841d000a452c5ca93e3136a03a483c804920d501f603180010f2100b603180070002004401686db09ae372c7ff8fd908360ad2016c01d00c613fc27d80010a4e00b43e380cf001e001c008857727c626d48f8836d0cb63eb46b784b326c900b622b842f003a018c00384fb083a03ac0d180010a92407cac682e11abe00b40808e8d1fe23fac01a884e803b018c000908f06ee001c067841d03420044052842f091203d40868ad9003a448c26b80b31b962c940a78397071626345be401d80c600041bb908f091203d456c8039014a001c07583cd003a02c403e85cf02c2581a00ec063014a0f340d0800106ee423c07a842f000e04342058ad908ae02ec04c8559003a168c00380110cde135c0f6407d80c6000484783770752152424481d501ea2b62032caa30225018e0318065014a056c9a88951086a004409e807d09f2025c209835501460f7c30a811281470324334920313a1025e00380771fba3f7c313900d0222058c5b180c905b501f6161841d214a141426a9261020651242148fc480cb056c4a88063086a1074008809300fa001c2828097084e330420d816b0b4641ac08e82e1218e0bfc03284b52269025e4a882e1057201f4282800702b6018c04981d90022025c3b6811c812f10747ee8e891eba3f7c2c880a30ada10bc7de407d82b2056cad8918300c60974049809700920b84244807c812f056c39481e924f256bc00889d70a2e07b49d6878c80c7142403187291aa1018e284815b06f64d4433e806313ae025c281804506de32f42738124812f0294284815b06f64d4433e895100c6004409e823905ae03cc16981d105b62a14024921908362a742b893bf036e38fc4e98671252a025a022c0770c26403484892c5076e01145c4409780ee166c3878129012e14cc538814714e9025e03b8b6300f6025c291412996fe29cc4b384c880c74a9467781292b0a15c40ad816b0096098c284801120b656740fe88cb00c60a9a09bd0590906120400e8968826301dc33390a509ed00761e687830039032e21480ca806b1f6c3a9803507e5049639b8b6b024904b69f884f6810f01dc5e68bc70ac625645a0406784c21074a83841d014210740438001002209841e886ef025a545483c82c10092019a096c41d010e14043e3809300020044003826109061fec5d58bbf20b604944c2898d019e4b9454b4127978a095428f4125800e032a08dc3b30cc220c207cc0f90e7a062408d822e82471d5c9114113a94a29c2088c4c925b22e22081ca8d02050426a1181090a0a4dec334944d230903c601580f0821b059c5d54105873a05da07bc14b03d5015e91985e32b19014e399805300ae1372058c42f08e1011e58c90031c7e07ac015818d01e23d1a017c047016200ba077d003084a01347d040df93663c3a066c8650021032e1ff80a0818f066c00840b3a0b60042054c2a50112023c4e381a30b76549c05440178272005a057c09f12f62dc2056ce011ce63a2a019c0331fbd02a64588010813f22cc00840998bb616bc054406380c60eba04ac25d0022024c01e934d0dde1bb4042804720f60a7c170857503360fb44c784eb015a2372049c01111a6134c6b08093025a416a049c4d31aad00f604a839b073a18dc308801101321ca404f9481015e443c01e8093070256b44c1403d8e5208c4342836905c25674023803d070902be04a839b013e02643948611015e02cc11883710d0a0da4170959d008e0e12059c095013e0e6c1ce8011013218dca4080930e5205644eb944d13320e02057c4350d71027e04c8729012a00441ce839b078226441308043013e13fc526810d02da054405780938bee024a057c637015e44842358946815f00442ba8e1b0c9e0a1407b409f8476443c2c687690ece22f204cc09501320e6c31b90c881330264130809f034e05ec4bd92fb012a00441cd86110c6e0e740578047053e41ec2ba80b3131228ac23381a702f618dc2618549030e251ca83841d009d02be00888b3054e0dac17083cd1ec9027e04c80950022) (ReplayFast.packedGroup 6 0x26004827900690026019800504f2007c153800900be10dc0c982c5007e0f34170881921ae177c19886e302b500fe0198057002204f402d93f1009500260198279003e0a9c0c98057000a0164162800900f2206486b803e80f300cc002805900ae272c02dc279003e03241534059803e234202bc057006500fe55d8fd48067007c13c80110b5a340c7de92d30e75007e00f806f023e0044019831b016a10d420e8279074d00ce00f8431003e026c03c8157007e016c008801f00de047c151805905c200341a9807d002201bc08f8311006501f601f82c480b3004455382c512a2016203cc01f00de047c68180108067107439d803280b7007c21a868a80673e2473c84af1e69007e008803302162384019846b021600440378d0324d2337400f4033806600fc00282c50199015e002868a8067004447082a304f20c740038f0d04fe1e243ec8279063a001c008806f04f2027c6818033011a007cad4885480ab13dc03b404f849a013a029c7150c1653c2027c3b501c20afa01ec2e1000100b6170801280530294006c001001a098406a809b0b9e00e40168029000a4502014c001001a173c04d803904c203540168d45053e00a40678011083a03dc027402d815e00440029279011500a60089089054e4d240458005015d0036000801300ee14cc3928007083a29f445588af001a2a040a1816101ce29ea006c07914f9000620e8013000214cc03b800d14fa2a0c45588af1502014c30589d900b64e0a00cc53900320e3c014400d802600046f1800d070619dc03b8533083a29e453e8a83115622bc0168019019e0e6c5378699007a014e29a8a76807b1c6c30589d90876461c9a585eb1036208c875811b04cd006638d80e1076a14e49448029087600644ce400d8e5201dc009853301c210741da83d1269a090c0678a7d150622ac457871b0a721b7c87c8029087626740068019903606e406280c301f2225a000ca9b00ee006401e800100a6033a000c001025d014e5e2809b002200e45b283470096052c5d6403d8032004c01e80528053182c07089d908764e0c8c385e90052206c87588d70596015480a93f7010100f61ad8013083a00f40708255244601a4091961f2362206c2e69015005243ac3cd88d70e8e342a01ec03d022a01f42b480570736004400280f7019d015e2b4844b06ba015c06788ef08ed01f604d90d71faa1b1c008405386b6158c07082552b5601a409191b10b22173461190148033004c3058115083a0ed403e871b00322df45dc8945179a25242b1865901c2095491180690246587c40d82ab005220b4029836102de1cf200cc01300fa1c6c3058115083a0ed400c890516ea24242838b7b2446038412a80690cb2206c8d8882d0d6e016a00cc013010a026c08a893f019e00041e7913d0032149c562810e80331a6438d860b012e095409385131c4e006204bc3cf02c61c6c305920f1036209c8758c07012e0384034812308761bac060826d055a00840e182230a8624b204bc6510a3d021604d826102f2550c1e7813d019e135c944824b02a501f6305809b022a01f40bc83cf019e135c5e38bc516ee2ed4387861a80fb04545bb8bc70a762d9407086990e1e182c20e83b5178a24c449a8bb5298e0064201880b0f821fcc3d088d721fa2eb41458289055a317c8ef85870556564c2de84a1242a20f202dc0e10c16461c9a0843b103616442dc90eb0f7203ec87e403b8a7205c200dc5330c1603842f492890a72158440d881d270610ec45b88b921d61dbc06180c50281004e052801300360e745a08b3b00fa00ec00d801307822cdc4c88b2b0736033c944881f100e161c24e8b35092e025a01dca690036004c1cd8b35030e00440a4803a80272cec02d8013010a026405286690e5256c43468011000a29a436c80ce8133021459d805b0026004404c95b1019e0f9c53440999676016c0088085013a2a245ee834502d24e3459a4097966e23bc59c40859676016c0098b090149016e02d80a500fa04145a0407d80fa2cea02dc0a500372cb400d805b1676025c5a0405b94d256bc3e380cf00220e0c59d807703721c6c0688b3480372cec03b81870036001c04c8b2d0e362d040518a2c8037006c02d80848147149c00881f9028502665968b3b012f00448838b34810b004c5f8405b80b617d403ec01b167d016e03e809d17d2016cad78ade80b72a2c02d801080fb006c052405d802205141a9804a8037006c0098b408037004400d83532b5e033c02dc14500973f5400281ea8037012c00d80d5019d012e02587c70b9e0e0c59a94171659012e06c8b348027126c59f801301490126000825902f232fcaa1401380260124025807680a301bcb0f404b809600040978b2d16561eac008404b800205e497d806f031e32fa024c25500ee004400d93fb06a61b0c44185c927fe207c1be85bd0b72194c37486550f524e6c2f48b37165623d4478818510520cf43c082ef1b4a0c8c0a48b348037006c59a4013819e004403b8b3f04aa14e41cb84170dce540c598869328a617aca7388f511e2004c2868489166500e697d800521ad00d60088c6f000a0212016c25504a214ca00ec1351fa90036537838f150500160088063000206840d180eb000a0034024908924324c1c20d8bab053e057c2b8858f0ae6454c1199175003a32f4016803905c2)))) (q (q (ReplayFast.packedGroup 6 0xec00d40098026004400195b1019e0e5c02b8013005a000cad880cf161201dc0088005002e1b6453e4003802601dc016860b076a00c414f80090d6a00040088003079a008c5e2803d00ba508c06781e923c100f60098bc5176a017407680cf0d3207a45bb403386a62f12018c01300121ad40168001000601dc0088017178a0d4c02d40098026000c1e58033054a00448448031005a00e401b803d0012219c0209105035e439c05084812b8a13b404986d700da02fa01ec01300060f2c01982a5010600c201bcb97173635645ae4033802600b4070800300ee005c5e28b970f3e4b840298287176a196ca118b64802f038400b40318026000c013c077005a007e01380192b56007c069401780a21caa001c68b0026000c0b680170021000e00180310d1600be00989910022422415283cd079600140be897b002605b4002944d03d637c42708ad11fa10066017807680071ad40018019030e00f400940198026000c1e686b5003256b421f8013079600b400080e100660a9c0358080806701dc008806f069e0d14b0f8b648033004c008800302da005e00286b5005a13c40004003802600cc1e6843f00620f041e580a7008626440c38077005a000c153800900de2e5c488891504aa10ec00c8527002e033a019c013079600c402183c1000a002e005816c806300ac345402f972e244448a807114e500ae1c88012804f01dc5cb8a7d049e2f12011c0772446206c3f6812304da01c41eb93790912246a00fc24d00f6007603b860b003a14eca81851e803b01dc30580e12c3e23cc5e240158a7625ac0274013800e004c0088045003a026c00a885d0266565c00f829f21122a6c0118577239e33c4893823f27e2009a011c011211201147f480492005007e022813310ba005404d80fd00220a9c01f80c90d164fc402f8fe9223608fa00ec007002600440228187003a0b3c067801f053e4224345802311a242dc62d802a8047004c022801d003e1a2c0198fd4803f004c00e803700ee004415380c90d1604b200ec01301fa0114151808f0112007c00982a5003a004200fc199033e026405040138046016407e8007002201140098015006a0a7c844801f02564fc4025802f00ea033a017c011029633cc5ca401f808a13ec20e8011000a001c0234013804601640088005008a004c14f801f07ba015468793f0803f346c0224013804601940228011000a01644bd807701fa0a9c00980c9015602149f8801e8047008c03c804509fe13f402c80fd00260a7c018802f00c1008e0118078806301140038011138a0484018804d010d004e01f801280f3011427f8011000a424458c8fbe80b303f4022809b0546023c04481a5033a0284045805903be1a9465b80a880eb02e41ae4065a16e4242030c08b0141011632e8045053e01940308007002a001c852908900c601e406392c510b6149c0468fd280cb00440229089053e0a9403180fd000e018420e84f9002a05dc023c047258a216c03a85271c990186022829f054a0044030927300c901867188613162e4242022c045000e005401a4045826200440228435054e01840648065822650ac2a5404581fa004403183e9006a027ca2680a100b20dcc022937b0122019203cc0d717a901d683180c680c3018408f8677083a10bc214900d0c2601e403e80750599002600482a51831020e0029506809b0a9471f9003084a566c02689d31fee032c00284570a9207ac04183131f09021e15280ef1c61004e04b8013197900ae15281b500550036161800c80030b0c00040298586021a012c2c30051004e012801280d70b0c035409989d2004a001c2c30005025e204801281234aac009408ba3da004a03fc2c300fd01b6161806c8013002466140858be6004a040c009125501f60048ef280f30024778406180123be202fc0091ddd016e0048efc80b303cc00940499fc6036c7fc402b9c62400c7d58fa1151e1262013d0031f56036c7d04015802a10d43458015013642941a74015804e00ac14f8049000a422402c801504ee2f5200ac0a5153625ec00a89b504b2454c8e793772421016600280110706012c02d80591729016e1c18a9b09f625ec5ca814b019e02443208fd0809300ac3458fd5214a00ce008829f035a48642ba8033016e454c9f84033a32206b4052806105be1ac455a402b804e1ad405282a70b660a440198011000a00ac9f884ff09f210bc0058386805738c4025802b0012107477d8ee50b9a10bc4388ef0804f0e0c0088027014a0a7c02d8049153604245ca806500b3041c0254049804e016c0528011074a0eac0ec82c3053e0e0c26d80490cce429402c82170ca60db430984ad27fe2e2202cd0a500964224309900d02923f7c7de8f5d20e60162024c005083a061c4bd804927e207ac7a18e3101e23f7202dc68b07560b3c317402780220e0c05283a5017a0a9c2d9835b071a0a4402d8005004e13e45ca842f0015009e00480a50522299c03b829305864fc477c8efb1dca1644312826d0b9a10bc962802705623bc457485b90f3a0f543bf405b87560b3c3458aa71fa9016603b813b09120db402c80e3170246dc5d1400b8012002c04f40598c26314407f8b8880af002477f403f8b66004a00fc3dd09ed0026008801f002209e40048005116500ce15380c90d16160200fc86500130044004816b11c1) (ReplayFast.packedGroup 4 0x7400b82a52282219a00ec013005a00445e28b97068e00745b2806f0071005600980090796000c01680e100ee182c1da8001000a005412a80172446587c091806927360a9440d826d0b9a069c87581630e7a0064ad7839d019e06e44848020803300a45ce40158026038403b860b076a2f145e38b972a0256bc1ce884b1086033c4b5875b001e1cf4626816323c50026009802700071a2c009802d01c2000403b800302ee2c2400a400380260044002802d00020f2c00182a5211200244c883c1034e25ec009816d000a1ca4a268ad51be256a456881ea802b2f1c2cd961e8013004c39480e100ee05647af80092c3e0dcc2cd400980262f1c5cb8a7d18ae56bc1ce807b0029000e00983cb000a1ca4016800100ee005c5e3839d0056027c4c8807e8003004c00880030012006435a802d0002006c7ea80230065006e0098011000a1b64067934d025e02543779147249e031c14f833f1a890066009802d0012000c008801900360a940338039006d006e00180348033007c03b40098026000c00495b1019e2c2435a8011005a000436c80630d1500260098011000656c40678397161200b400482a52112006c7fb80188037004c008800921120a940168003000e56c406783970e520f441218b0900ee1c3c00280190db238f453e88af1156)) (q (ReplayFast.packedGroup 3 0x147c008802d0a76001c006801b06a60e0c93d8568800f004c00880010006001628f802d0a7601dc24680732c8a19fc9708533001e1b1c225825b019d000e0098077000214ec38d80070022000c2b18177145a050c08283830a4e003c2839189037220743b790ff02d9000e0098011000a00b400180090019000e0098011000a000429d848d00e614cc13083c100862c24017800a8003004c00a8003005a0034000802300262f145e3805d002f56bc06740158d16004c001802d001a0044002800989e205b2001c013000200b4001801500121f1c00c40158026005400483cb000600b4000807700323f54ad780cf001e) (q (ReplayFast.packedGroup 1 0x59142b1800f002d0016009801100020014003c68b0007004c01680010a7601dc001851f000e158cad780cf001e0174b2280250919001e00980010006) (ReplayFast.packedGroup 0 0x26000429d8077002200b400180070a3e0bd4012848d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33308 : (runProg 6 (evenMask 217) (s33308,get4 s33308 0) p33308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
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
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h58 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7730 u116 116),(R u1 Z3 1)⟩,⟨Z711,(R (R Z4786 u22 22) u86 86),Z711,Z711⟩,⟨Z1783,(R Z5520 u90 90),Z1783,Z1783⟩,⟨(R u102 Z2796 102),(R (R Z6730 u58 58) u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z165 u20 20),Z3930,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z888 u20 20),(R (R Z4950 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2009 104),Z5731,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3096 u44 44),(R Z6973 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4262 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1277,Z5137,Z1277,Z1277⟩,⟨(R (R Z2289 u106 106) u112 112),Z6032,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7244,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4432,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5365 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6462 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7574 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R (R Z7768 u58 58) u122 122),(R u65 Z31 65)⟩,⟨(R u15 Z732 15),(R Z4815 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,(R (R Z5547 u90 90) u112 112),Z1822,Z1822⟩,⟨Z2855,(R Z6818 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z999 84),(R Z4984 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2086,Z5752,Z2086,Z2086⟩,⟨(R u127 Z3151 127),(R (R (R Z7030 u44 44) u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1305,Z5186,Z1305,Z1305⟩,⟨Z2344,(R Z6158 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3291 127),(R Z7283 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z604,Z4532,Z604,Z604⟩,⟨Z1542,(R (R Z5391 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2577 113),(R Z6552 u44 44),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3540,(R Z7633 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R Z7840 u116 116),(R u65 Z64 65)⟩,⟨(R u79 Z757 79),Z4857,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1892 u38 38),(R (R Z5583 u90 90) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6843 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z247,(R Z4096 u106 106),Z247,Z247⟩,⟨Z1075,(R (R Z5073 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R Z5844 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3199 u58 58),(R Z7114 u92 92),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z465,(R (R Z4306 u22 22) u86 86),Z465,Z465⟩,⟨Z1393,(R (R Z5326 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R Z6221 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3351,(R Z7339 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z633 15),(R Z4652 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1627 u24 24),(R (R Z5411 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2664,(R Z6618 u116 116),Z2664,Z2664⟩,⟨Z3613,(R Z7656 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z790 79),Z4916,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1959 102),(R Z5656 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3037 63),(R Z6896 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4152,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5102 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,Z5978,Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R (R Z7172 u58 58) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4372 u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1467,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1467,Z1467⟩,⟨(R Z2478 u40 40),Z6336,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3417,(R Z7450 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z688,Z4733,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6699 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,Z7688,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7735,(R u65 Z19 65)⟩,⟨Z715,(R (R Z4791 u22 22) u86 86),Z715,Z715⟩,⟨Z1796,(R (R Z5528 u90 90) u112 112),Z1796,Z1796⟩,⟨(R u63 Z2814 63),Z6754,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z175 84),Z3980,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z934,Z4955,Z934,Z934⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5736 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R (R Z6981 u58 58) u92 92) u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4267 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1285 u90 90),Z5147,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6062,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),Z7253,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z567,Z4452,Z567,Z567⟩,⟨Z1504,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R Z6486 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z7594 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R (R (R Z7790 u44 44) u58 58) u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1849 104),(R (R Z5562 u90 90) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2880 u40 40),(R (R Z6824 u44 44) u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1023,Z4990,Z1023,Z1023⟩,⟨Z2099,(R Z5772 u106 106),Z2099,Z2099⟩,⟨(R u127 Z3162 127),(R (R (R Z7035 u58 58) u116 116) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4292 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1356,Z1356⟩,⟨Z2349,Z6174,Z2349,Z2349⟩,⟨(R u127 Z3297 127),(R Z7287 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z613,Z4548,Z613,Z613⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5397 u22 22) u86 86) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z6566 u58 58) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3566,(R (R Z7640 u92 92) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R (R (R (R Z7847 u44 44) u58 58) u116 116) u122 122),(R u65 Z69 65)⟩,⟨(R u15 Z761 15),(R Z4887 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),(R Z5604 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z6854,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4106 u112 112),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1151 u24 24),(R (R Z5077 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,(R (R Z5849 u106 106) u112 112),Z2145,Z2145⟩,⟨Z3212,(R (R Z7127 u58 58) u122 122),Z3212,Z3212⟩⟩,⟨⟨Z475,(R (R Z4311 u22 22) u86 86),Z475,Z475⟩,⟨Z1400,(R (R (R Z5330 u22 22) u86 86) u90 90),Z1400,Z1400⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6231 u58 58) u122 122),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3359,(R Z7359 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),(R Z4672 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2705 49),Z6666,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3617,(R (R Z7664 u92 92) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4937 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5671,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3051 127),(R Z6912 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4172,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5108 u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z5992,Z2229,Z2229⟩,⟨(R u63 Z3241 63),(R Z7199 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4384 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,(R (R Z5350 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6402 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,(R Z7465 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z693,Z4740,Z693,Z693⟩,⟨(R Z1734 u38 38),Z5462,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2755,(R (R (R Z6706 u58 58) u116 116) u122 122),Z2755,Z2755⟩,⟨Z3668,Z7695,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z7747 u58 58) u122 122),(R u65 Z23 65)⟩,⟨Z719,(R (R (R Z4795 u22 22) u86 86) u112 112),Z719,Z719⟩,⟨Z1809,(R Z5536 u90 90),Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R Z6761 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z182,(R (R Z3988 u22 22) u86 86),Z182,Z182⟩,⟨(R u84 Z948 84),(R Z4969 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2063 104),(R Z5743 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3124,(R Z6996 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4273 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1290,Z5156,Z1290,Z1290⟩,⟨Z2304,(R Z6090 u116 116),Z2304,Z2304⟩,⟨(R u63 Z3267 63),(R Z7260 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4484,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1512,(R (R Z5374 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2542 49),(R Z6522 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R (R Z7611 u58 58) u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7804,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4838,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6828 u58 58) u92 92) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4060 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1045 u22 22),(R Z5008 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2108,(R Z5785 u112 112),Z2108,Z2108⟩,⟨(R u127 Z3166 127),(R Z7050 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4297 u22 22) u86 86) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z5317 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2355,Z6196,Z2355,Z2355⟩,⟨Z3318,(R (R Z7292 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z617 u92 92),Z4580,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7644 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R Z7851 u58 58) u122 122),Z88⟩,⟨(R u15 Z765 15),(R Z4900 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),(R Z5610 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2961 u122 122),(R (R (R Z6877 u44 44) u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4125 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1156 88),(R (R Z5082 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5868,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3223,(R (R Z7144 u58 58) u122 122),Z3223,Z3223⟩⟩,⟨⟨Z484,Z4324,Z484,Z484⟩,⟨Z1407,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6292 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,(R (R Z7389 u44 44) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R Z4696 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u92 92),(R Z5419 u90 90),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2719 49),(R (R Z6672 u58 58) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R (R Z7677 u58 58) u92 92) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z146,Z3884,Z146,Z146⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4941 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1975 102),Z5709,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3062 127),(R Z6920 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4253 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1236,Z5115,Z1236,Z1236⟩,⟨Z2237,Z6000,Z2237,Z2237⟩,⟨(R u127 Z3250 127),(R Z7228 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4404 u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1483,(R (R Z5355 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2525 113),Z6434,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R (R Z7480 u44 44) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z703,Z4750,Z703,Z703⟩,⟨(R u102 Z1751 102),Z5508,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6712 u58 58) u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3684,(R (R Z7711 u58 58) u122 122),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7763 u116 116),(R u65 Z27 65)⟩,⟨Z723,(R Z4799 u90 90),Z723,Z723⟩,⟨Z1815,(R Z5540 u90 90),Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z6784,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z4976 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2075 104),(R Z5748 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3128 63),(R Z7006 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R (R Z4282 u22 22) u86 86),Z406,Z406⟩,⟨Z1296,(R (R Z5174 u106 106) u112 112),Z1296,Z1296⟩,⟨Z2340,Z6110,Z2340,Z2340⟩,⟨(R u63 Z3271 63),(R Z7267 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z593,(R Z4500 u112 112),Z593,Z593⟩,⟨(R Z1526 u22 22),(R (R Z5379 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2548 49),Z6538,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,(R (R (R Z7626 u44 44) u58 58) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7815 u116 116),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),(R Z4852 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5576 u90 90),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6835,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z4075,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),Z5035,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2128,(R Z5833 u112 112),Z2128,Z2128⟩,⟨Z3186,(R Z7095 u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4301 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),(R (R Z5322 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2364,Z6210,Z2364,Z2364⟩,⟨Z3325,(R Z7332 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),Z4632,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5407 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6594,Z2652,Z2652⟩,⟨Z3589,(R (R Z7649 u92 92) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4909,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5646,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z6883 u58 58) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4132,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1162 88),(R (R Z5086 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2210 u44 44),Z5915,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3227,(R (R (R Z7166 u44 44) u58 58) u122 122),Z3227,Z3227⟩⟩,⟨⟨(R Z507 u106 106),Z4348,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1420 u20 20),(R (R (R Z5339 u22 22) u86 86) u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6316,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z7424 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z671,(R Z4716 u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5427 u90 90) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R (R (R Z6686 u44 44) u58 58) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,(R (R (R Z7684 u58 58) u92 92) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3910 u22 22) u86 86),Z156,Z156⟩,⟨Z864,(R (R Z4946 u22 22) u86 86),Z864,Z864⟩,⟨(R Z2002 u40 40),Z5715,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3080,Z6961,Z3080,Z3080⟩⟩,⟨⟨Z354,(R (R (R Z4257 u22 22) u86 86) u90 90),Z354,Z354⟩,⟨Z1259,Z5128,Z1259,Z1259⟩,⟨Z2276,Z6022,Z2276,Z2276⟩,⟨(R u127 Z3254 127),(R (R Z7235 u92 92) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4419 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1494,(R (R Z5360 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2529 113),(R Z6450 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z7486 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z707,(R Z4764 u112 112),Z707,Z707⟩,⟨Z1770,(R (R Z5514 u90 90) u106 106),Z1770,Z1770⟩,⟨(R u102 Z2787 102),Z6721,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3701,(R Z7725 u44 44),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R (R (R Z7731 u58 58) u116 116) u122 122),(R u1 Z4 1)⟩,⟨Z712,(R (R Z4787 u22 22) u86 86),Z712,Z712⟩,⟨Z1787,(R Z5521 u90 90),Z1787,Z1787⟩,⟨(R Z2801 u86 86),Z6731,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3946 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z889 u22 22),(R (R Z4951 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2010 104),(R Z5732 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z6977 u44 44) u92 92),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4264 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1280,Z5138,Z1280,Z1280⟩,⟨(R (R Z2290 u106 106) u112 112),Z6034,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R (R Z7247 u58 58) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z6470 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R (R (R Z7577 u58 58) u92 92) u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7783,(R u65 Z32 65)⟩,⟨(R u15 Z735 15),(R (R Z4819 u90 90) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R Z5548 u90 90),Z1828,Z1828⟩,⟨Z2859,(R Z6819 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4987 u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2087,(R Z5764 u112 112),Z2087,Z2087⟩,⟨(R u127 Z3152 127),(R Z7031 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1312 u58 58),(R Z5187 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2345,Z6162,Z2345,Z2345⟩,⟨(R u127 Z3292 127),(R (R Z7284 u44 44) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z606,(R Z4538 u112 112),Z606,Z606⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6554,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3542,(R Z7635 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R (R (R Z7841 u58 58) u116 116) u122 122),(R u65 Z65 65)⟩,⟨Z758,Z4858,Z758,Z758⟩,⟨(R Z1893 u38 38),Z5598,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2930 49),Z6846,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z249,Z4098,Z249,Z249⟩,⟨Z1129,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1129,Z1129⟩,⟨Z2135,(R Z5846 u106 106),Z2135,Z2135⟩,⟨(R Z3200 u58 58),(R (R Z7115 u92 92) u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z466,(R (R Z4308 u22 22) u86 86),Z466,Z466⟩,⟨Z1395,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1395,Z1395⟩,⟨(R u102 Z2383 102),(R Z6222 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3352,(R (R (R Z7342 u58 58) u92 92) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4656 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5412 u22 22) u86 86) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2670 u20 20),Z6624,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3614,(R (R Z7657 u92 92) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z792 79),(R Z4917 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5658,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3045 127),Z6897,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4160,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,(R Z5982 u92 92),Z2219,Z2219⟩,⟨(R u63 Z3234 63),(R Z7185 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,(R Z4376 u90 90),Z512,Z512⟩,⟨Z1470,(R (R Z5346 u22 22) u86 86),Z1470,Z1470⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6338 u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3418,(R (R Z7452 u58 58) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z689,(R (R Z4735 u22 22) u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z6700 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7692 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7736 u44 44),(R u65 Z20 65)⟩,⟨Z716,(R (R (R Z4792 u22 22) u86 86) u106 106),Z716,Z716⟩,⟨Z1799,(R Z5531 u90 90),Z1799,Z1799⟩,⟨(R u63 Z2815 63),Z6755,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z176,(R (R Z3985 u22 22) u86 86),Z176,Z176⟩,⟨Z935,Z4964,Z935,Z935⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5737 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z6987 u44 44),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z390,(R (R Z4268 u22 22) u86 86),Z390,Z390⟩,⟨(R Z1286 u90 90),(R Z5150 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3264,(R Z7254 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z573,(R Z4456 u112 112),Z573,Z573⟩,⟨Z1506,(R (R Z5370 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2538 113),(R (R (R Z6490 u58 58) u92 92) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R (R Z7596 u58 58) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R (R Z7793 u58 58) u122 122),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),(R Z4831 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1851 104),(R Z5565 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6825 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4057 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1037,Z5004,Z1037,Z1037⟩,⟨Z2102,(R Z5779 u112 112),Z2102,Z2102⟩,⟨(R u127 Z3163 127),Z7043,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4294 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R (R Z5314 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2351,Z6182,Z2351,Z2351⟩,⟨(R u127 Z3299 127),(R (R Z7289 u58 58) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4564 u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5398 u22 22) u86 86) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z6567 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7641 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R (R (R Z7848 u44 44) u58 58) u122 122),(R u65 Z70 65)⟩,⟨(R u15 Z762 15),(R Z4888 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z5605,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R (R Z6855 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4108 u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1153 u24 24),(R (R Z5078 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z5852 u106 106),Z2154,Z2154⟩,⟨Z3213,(R Z7132 u44 44),Z3213,Z3213⟩⟩,⟨⟨Z478,(R (R Z4312 u22 22) u86 86),Z478,Z478⟩,⟨Z1401,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1401,Z1401⟩,⟨Z2401,(R (R Z6232 u58 58) u122 122),Z2401,Z2401⟩,⟨Z3372,(R (R Z7361 u58 58) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1646 88),(R (R Z5416 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2706 49),Z6668,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R (R (R Z7666 u58 58) u92 92) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5692 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3056 127),Z6913,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4176 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5110 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z5994,Z2230,Z2230⟩,⟨(R u63 Z3247 63),(R Z7222 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4392 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R (R Z5351 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R (R Z7467 u58 58) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z694,Z4746,Z694,Z694⟩,⟨(R Z1735 u38 38),Z5463,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,(R (R (R Z6707 u58 58) u116 116) u122 122),Z2764,Z2764⟩,⟨Z3670,(R (R Z7696 u58 58) u122 122),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R (R Z7758 u58 58) u122 122),(R u65 Z24 65)⟩,⟨Z720,(R (R Z4796 u22 22) u86 86),Z720,Z720⟩,⟨Z1812,(R Z5537 u90 90),Z1812,Z1812⟩,⟨(R u127 Z2840 127),(R (R Z6763 u58 58) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3992,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z949 84),(R (R Z4972 u90 90) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5745,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3125 63),(R Z6998 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4274 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1291,(R Z5165 u106 106),Z1291,Z1291⟩,⟨Z2317,(R (R Z6098 u58 58) u122 122),Z2317,Z2317⟩,⟨(R u63 Z3268 63),Z7261,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4488 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1513,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2544 49),(R (R Z6530 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z7618 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R (R Z7807 u58 58) u122 122),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),(R Z4842 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1859,(R (R Z5569 u90 90) u106 106),Z1859,Z1859⟩,⟨(R u88 Z2889 88),Z6829,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4068 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z5009,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2109,Z5788,Z2109,Z2109⟩,⟨Z3175,(R (R Z7052 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5319 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2358,Z6198,Z2358,Z2358⟩,⟨Z3319,(R Z7320 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6584 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3582,(R Z7646 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R (R (R Z7852 u58 58) u116 116) u122 122),(R u1 Z90 1)⟩,⟨(R u15 Z766 15),Z4903,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5611,Z1923,Z1923⟩,⟨Z3018,(R (R Z6880 u58 58) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4126 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1158 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z5870 u112 112),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z3224 u122 122),(R (R Z7151 u58 58) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z486,Z4332,Z486,Z486⟩,⟨Z1410,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6302 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R (R (R Z7391 u44 44) u58 58) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R Z5420 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2727 113),(R Z6674 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z150,Z3885,Z150,Z150⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4942 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5710 u106 106),Z1977,Z1977⟩,⟨(R u127 Z3063 127),Z6923,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4254 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1242,(R Z5120 u106 106),Z1242,Z1242⟩,⟨Z2238,(R Z6012 u44 44),Z2238,Z2238⟩,⟨(R u127 Z3251 127),(R Z7229 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4408 u90 90) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6442,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R (R (R Z7482 u44 44) u58 58) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z704,(R (R Z4752 u22 22) u86 86),Z704,Z704⟩,⟨(R u102 Z1757 102),(R Z5509 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6713,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3686,(R (R Z7722 u58 58) u122 122),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7765 u58 58) u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z727 15),Z4802,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R Z5541 u90 90),Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z6790 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4008,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z960,(R Z4977 u90 90),Z960,Z960⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5749 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3136 63),(R (R Z7008 u58 58) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4283 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1299,(R Z5175 u106 106),Z1299,Z1299⟩,⟨Z2341,Z6118,Z2341,Z2341⟩,⟨(R u63 Z3272 63),(R Z7269 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z595,Z4504,Z595,Z595⟩,⟨Z1529,(R (R Z5380 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R (R Z7629 u58 58) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R (R (R Z7816 u58 58) u116 116) u122 122),(R u1 Z45 1)⟩,⟨(R u79 Z752 79),Z4853,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,(R (R Z5577 u90 90) u112 112),Z1885,Z1885⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6836 u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4076,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),(R Z5040 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),Z5837,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3191,Z7097,Z3191,Z3191⟩⟩,⟨⟨Z455,(R (R Z4302 u22 22) u86 86),Z455,Z455⟩,⟨(R Z1389 u92 92),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2367,(R Z6214 u44 44),Z2367,Z2367⟩,⟨Z3326,(R Z7333 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),(R Z4636 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2653,(R (R Z6599 u58 58) u122 122),Z2653,Z2653⟩,⟨Z3591,(R Z7650 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4910,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5650,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z3025 63),Z6884,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4136 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1167,(R (R Z5087 u22 22) u86 86),Z1167,Z1167⟩,⟨(R Z2212 u44 44),Z5954,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3228 u122 122),(R (R Z7169 u58 58) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4356 u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1447,(R (R Z5341 u22 22) u86 86),Z1447,Z1447⟩,⟨(R (R Z2475 u40 40) u44 44),Z6318,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3397,(R (R Z7431 u92 92) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z676,(R Z4720 u112 112),Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R (R (R Z6687 u44 44) u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R (R Z7685 u92 92) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3911 u22 22) u86 86),Z159,Z159⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4947 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 Z2004 104),Z5716,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z6970 u58 58) u122 122),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z364,(R (R (R Z4258 u22 22) u86 86) u90 90),Z364,Z364⟩,⟨Z1260,(R Z5131 u106 106),Z1260,Z1260⟩,⟨Z2277,(R (R Z6026 u58 58) u122 122),Z2277,Z2277⟩,⟨(R u127 Z3255 127),(R Z7236 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4420 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1495,(R (R Z5361 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z6453 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R Z7567 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z708,Z4767,Z708,Z708⟩,⟨Z1771,(R (R Z5517 u90 90) u112 112),Z1771,Z1771⟩,⟨Z2790,Z6722,Z2790,Z2790⟩,⟨Z3703,(R (R (R Z7726 u44 44) u58 58) u122 122),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R (R Z7732 u58 58) u122 122),(R u1 Z9 1)⟩,⟨Z713,(R (R Z4788 u22 22) u86 86),Z713,Z713⟩,⟨Z1788,(R Z5522 u90 90),Z1788,Z1788⟩,⟨Z2806,(R (R Z6747 u58 58) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R Z167 u20 20),Z3950,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4952 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2013 104),(R Z5733 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6978 u92 92),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4265 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1282 u90 90),(R Z5141 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6050,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z7248,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R (R Z5367 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2535 113),(R Z6478 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z7578,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7786 u58 58) u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),(R (R Z4822 u90 90) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,(R Z5550 u90 90),Z1834,Z1834⟩,⟨Z2860,(R Z6820 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),(R Z4036 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4988,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2089,(R Z5769 u106 106),Z2089,Z2089⟩,⟨(R u127 Z3153 127),(R (R Z7033 u58 58) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R Z5189 u112 112),Z1341,Z1341⟩,⟨Z2347,(R (R Z6166 u58 58) u122 122),Z2347,Z2347⟩,⟨(R u127 Z3294 127),(R Z7285 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z609,(R Z4540 u112 112),Z609,Z609⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5395 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),(R Z6558 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R Z7637 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R (R (R Z7845 u44 44) u58 58) u122 122),(R u65 Z66 65)⟩,⟨(R u15 Z759 15),(R Z4864 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R Z5601 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z6847 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z4100,Z258,Z258⟩,⟨Z1141,(R (R Z5075 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2141,(R (R Z5847 u106 106) u112 112),Z2141,Z2141⟩,⟨Z3201,(R (R (R Z7117 u58 58) u92 92) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z471,(R (R Z4309 u22 22) u86 86),Z471,Z471⟩,⟨Z1397,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1397,Z1397⟩,⟨Z2384,Z6226,Z2384,Z2384⟩,⟨Z3353,(R Z7348 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4660 u106 106) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1629,Z1629⟩,⟨(R Z2671 u20 20),(R (R Z6627 u58 58) u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3615,(R (R (R Z7659 u58 58) u92 92) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z810 u112 112),Z4918,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5659 u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3049 127),(R (R Z6900 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4164 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u63 Z3237 63),(R Z7190 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4379 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1471,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R (R Z6346 u58 58) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z7458 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z690,(R Z4737 u90 90),Z690,Z690⟩,⟨Z1712,(R Z5457 u106 106),Z1712,Z1712⟩,⟨Z2750,(R Z6701 u116 116),Z2750,Z2750⟩,⟨Z3661,Z7693,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7739,(R u65 Z21 65)⟩,⟨Z717,(R (R Z4793 u22 22) u86 86),Z717,Z717⟩,⟨Z1800,(R Z5532 u90 90),Z1800,Z1800⟩,⟨(R u63 Z2826 63),(R Z6759 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z3986 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z940 u20 20),(R Z4966 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5739 u112 112),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6991 u58 58) u122 122),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4270 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1287,Z5152,Z1287,Z1287⟩,⟨Z2300,Z6080,Z2300,Z2300⟩,⟨(R u63 Z3265 63),Z7255,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,Z4460,Z579,Z579⟩,⟨Z1507,(R (R Z5371 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2540 113),(R (R (R Z6492 u58 58) u92 92) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R (R Z7604 u58 58) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R Z7794 u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4832,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1853,(R (R Z5566 u90 90) u106 106),Z1853,Z1853⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6826 u92 92) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4058 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1038,(R Z5005 u106 106),Z1038,Z1038⟩,⟨Z2104,(R Z5783 u112 112),Z2104,Z2104⟩,⟨(R u127 Z3164 127),(R Z7048 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4295 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5315 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2352,(R Z6186 u92 92),Z2352,Z2352⟩,⟨(R Z3316 u112 112),(R Z7290 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z615 u92 92),Z4572,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1553,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R (R Z6568 u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R (R Z7642 u58 58) u92 92) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R Z7849 u116 116),(R u65 Z71 65)⟩,⟨(R u15 Z763 15),Z4896,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z5606,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),(R (R Z6873 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4112,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z5080 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z5859 u112 112),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3218,(R Z7134 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z480,(R Z4316 u90 90),Z480,Z480⟩,⟨Z1404,(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6264,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3373,(R Z7365 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z656 79),(R Z4680 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1647 88),(R (R Z5417 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2707 49),(R (R Z6670 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z7674 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4939 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5704 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6914 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5111 u90 90) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨(R u127 Z3248 127),(R (R Z7226 u58 58) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4396 u90 90) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1481,(R (R Z5352 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6414,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7475,Z3451,Z3451⟩⟩,⟨⟨Z697,(R Z4747 u112 112),Z697,Z697⟩,⟨Z1736,(R Z5469 u112 112),Z1736,Z1736⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6708 u58 58) u116 116) u122 122),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3680,Z7701,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R (R Z7760 u44 44) u116 116),(R u65 Z25 65)⟩,⟨Z721,(R (R Z4797 u22 22) u86 86),Z721,Z721⟩,⟨Z1813,(R (R Z5538 u90 90) u112 112),Z1813,Z1813⟩,⟨(R u127 Z2841 127),(R (R Z6778 u58 58) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 Z184 84),(R Z3996 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),(R Z4974 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5746,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3126 63),(R (R Z7000 u58 58) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4275 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1293,(R Z5172 u106 106),Z1293,Z1293⟩,⟨Z2318,(R (R Z6099 u58 58) u122 122),Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R Z7262 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4492,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,(R (R Z5377 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2545 49),(R (R Z6532 u58 58) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7622 u58 58) u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R (R (R Z7811 u44 44) u58 58) u122 122),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),Z4849,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1862 104),(R (R Z5571 u90 90) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6830,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z5010,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,(R Z5818 u106 106),Z2121,Z2121⟩,⟨Z3177,(R (R Z7067 u58 58) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4299 u22 22) u86 86) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1383,Z1383⟩,⟨Z2360,Z6202,Z2360,Z2360⟩,⟨Z3320,Z7322,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R Z4624 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6586,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3585,(R (R Z7647 u44 44) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R (R Z4905 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5636 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3019 63),(R Z6881 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4127 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1159 88),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,(R Z5871 u112 112),Z2189,Z2189⟩,⟨(R Z3225 u122 122),(R (R Z7162 u58 58) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z496,Z4340,Z496,Z496⟩,⟨Z1413,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6310,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R (R Z7394 u58 58) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5421 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6682 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,(R (R (R (R Z7681 u44 44) u58 58) u92 92) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4944 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z5712,Z1989,Z1989⟩,⟨Z3068,(R (R Z6931 u58 58) u122 122),Z3068,Z3068⟩⟩,⟨⟨Z349,(R (R Z4255 u22 22) u86 86),Z349,Z349⟩,⟨Z1247,Z5126,Z1247,Z1247⟩,⟨Z2240,Z6014,Z2240,Z2240⟩,⟨(R u127 Z3252 127),(R (R Z7233 u44 44) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4412 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1491,(R (R Z5357 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R (R Z6446 u58 58) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7483 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z705,(R Z4754 u90 90),Z705,Z705⟩,⟨(R Z1762 u106 106),(R Z5510 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2781,Z6714,Z2781,Z2781⟩,⟨Z3688,(R Z7723 u44 44),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7766 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z728 15),(R Z4813 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,(R (R Z5544 u90 90) u106 106),Z1818,Z1818⟩,⟨(R u127 Z2850 127),(R (R Z6792 u58 58) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z189,Z4020,Z189,Z189⟩,⟨Z969,(R Z4978 u90 90),Z969,Z969⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u63 Z3137 63),(R (R Z7026 u58 58) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4284 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1300,(R Z5177 u106 106),Z1300,Z1300⟩,⟨Z2342,(R Z6122 u92 92),Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R Z7278 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z600,Z4524,Z600,Z600⟩,⟨Z1530,(R (R Z5381 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2573 113),Z6546,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,(R (R (R Z7631 u58 58) u116 116) u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R (R (R Z7836 u44 44) u58 58) u122 122),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4854,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1886,(R Z5580 u90 90),Z1886,Z1886⟩,⟨Z2912,Z6837,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z5054,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),(R (R Z5839 u106 106) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3197,(R (R Z7106 u58 58) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z459,(R (R Z4303 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1390 u92 92),(R (R Z5324 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2373 u38 38),(R Z6216 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3327,(R Z7335 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),Z4640,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5409 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R (R Z6600 u58 58) u122 122),Z2658,Z2658⟩,⟨Z3595,(R (R (R Z7651 u58 58) u92 92) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),Z4913,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1955 102),Z5652,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3030 63),(R Z6889 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z300,Z4140,Z300,Z300⟩,⟨Z1168,(R Z5088 u90 90),Z1168,Z1168⟩,⟨(R Z2214 u44 44),Z5962,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3229 u122 122),(R Z7170 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4360,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1452,(R (R Z5342 u22 22) u86 86),Z1452,Z1452⟩,⟨(R (R Z2476 u40 40) u44 44),Z6328,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3399,(R (R (R Z7433 u58 58) u92 92) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),(R (R (R Z6688 u44 44) u58 58) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R (R (R (R Z7686 u58 58) u92 92) u116 116) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3918 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z4948 u22 22) u86 86) u112 112),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z2006 104),(R Z5725 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6971 u92 92),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4259 u22 22) u86 86) u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1273,(R Z5134 u112 112),Z1273,Z1273⟩,⟨Z2278,(R (R Z6027 u58 58) u122 122),Z2278,Z2278⟩,⟨(R u127 Z3256 127),(R (R (R Z7237 u58 58) u92 92) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5362 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R Z6454 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7568 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z709,(R (R Z4784 u22 22) u86 86),Z709,Z709⟩,⟨Z1772,(R Z5518 u90 90),Z1772,Z1772⟩,⟨(R u102 Z2791 102),Z6727,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3704,(R Z7727 u116 116),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7733,(R u1 Z18 1)⟩,⟨Z714,(R (R Z4789 u22 22) u86 86),Z714,Z714⟩,⟨Z1789,(R (R Z5525 u90 90) u106 106),Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R Z6752 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z172,(R Z3958 u112 112),Z172,Z172⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨Z2029,(R (R Z5734 u106 106) u112 112),Z2029,Z2029⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z6979 u92 92) u116 116),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4266 u22 22) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1283 u90 90),(R Z5144 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2293 u112 112),(R Z6054 u92 92),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u127 Z3261 127),(R Z7252 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨Z1503,(R (R Z5368 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R (R Z7587 u58 58) u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R (R Z7788 u44 44) u116 116),Z35⟩,⟨(R u79 Z742 79),(R Z4825 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1845 104),(R (R Z5559 u90 90) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2870,(R Z6823 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4989,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2093,(R (R Z5770 u106 106) u112 112),Z2093,Z2093⟩,⟨(R u127 Z3154 127),(R Z7034 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4290 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,Z5192,Z1343,Z1343⟩,⟨Z2348,(R (R Z6168 u58 58) u122 122),Z2348,Z2348⟩,⟨(R u127 Z3295 127),(R (R (R Z7286 u44 44) u58 58) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4544,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1550 u86 86),(R (R Z5396 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),Z6562,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R Z7639 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R (R Z7846 u44 44) u116 116),(R u65 Z67 65)⟩,⟨(R u15 Z760 15),(R (R Z4885 u106 106) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z5603,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6851 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4104,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1150 u24 24),(R (R Z5076 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2143,(R (R Z5848 u106 106) u112 112),Z2143,Z2143⟩,⟨(R Z3203 u58 58),(R Z7123 u44 44),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z472,(R (R Z4310 u22 22) u86 86),Z472,Z472⟩,⟨Z1398,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1398,Z1398⟩,⟨(R u102 Z2394 102),(R (R Z6230 u58 58) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3357,(R (R Z7352 u58 58) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),(R Z4664 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5414 u22 22) u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R (R Z6628 u58 58) u122 122),Z2700,Z2700⟩,⟨Z3616,(R Z7663 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z811,Z4920,Z811,Z811⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5665 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3050 127),Z6907,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4168,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5105 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u63 Z3238 63),(R Z7197 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4380 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1478,(R (R Z5349 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R (R Z6348 u58 58) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z7464,Z3434,Z3434⟩⟩,⟨⟨Z691,Z4739,Z691,Z691⟩,⟨(R Z1733 u38 38),(R Z5460 u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2753,(R Z6702 u116 116),Z2753,Z2753⟩,⟨Z3665,(R Z7694 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7740 u58 58) u122 122),(R u65 Z22 65)⟩,⟨Z718,(R (R Z4794 u22 22) u86 86),Z718,Z718⟩,⟨Z1808,(R (R Z5535 u90 90) u106 106),Z1808,Z1808⟩,⟨(R u127 Z2834 127),Z6760,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z3987 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),(R Z4968 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2062 104),Z5742,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),Z6992,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4272 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1289,(R Z5153 u112 112),Z1289,Z1289⟩,⟨Z2303,(R Z6084 u44 44),Z2303,Z2303⟩,⟨(R u63 Z3266 63),(R (R Z7256 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4476,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1510,(R (R Z5372 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2541,Z6512,Z2541,Z2541⟩,⟨Z3500,(R Z7607 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R (R (R Z7795 u58 58) u116 116) u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4836,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1855 104),(R (R Z5567 u90 90) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6827 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4059 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1044 u22 22),Z5007,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2107,(R Z5784 u112 112),Z2107,Z2107⟩,⟨(R u127 Z3165 127),Z7049,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4296 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1367,(R (R Z5316 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2354,Z6194,Z2354,Z2354⟩,⟨Z3317,(R (R (R Z7291 u58 58) u116 116) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u92 92),(R Z4576 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6570,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R Z7643 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R (R (R Z7850 u58 58) u116 116) u122 122),Z87⟩,⟨(R u15 Z764 15),(R Z4899 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),Z5607,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4116,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1155,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1155,Z1155⟩,⟨(R Z2158 u44 44),(R Z5865 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3219,(R (R Z7136 u58 58) u122 122),Z3219,Z3219⟩⟩,⟨⟨Z483,Z4320,Z483,Z483⟩,⟨Z1406,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6290 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3375,(R (R Z7387 u58 58) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),Z4684,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1652 88),(R Z5418 u90 90),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2717 49),(R (R Z6671 u58 58) u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3620,(R (R Z7675 u92 92) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4940 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1969 102),Z5707,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3061 127),(R (R Z6916 u58 58) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4188,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R Z5114 u90 90),Z1235,Z1235⟩,⟨Z2236,Z5998,Z2236,Z2236⟩,⟨(R u127 Z3249 127),(R Z7227 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4400 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1482,(R (R Z5353 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7476 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z702,Z4749,Z702,Z702⟩,⟨(R Z1737 u38 38),(R Z5504 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6711 u58 58) u122 122),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3683,(R Z7702 u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R (R (R Z7762 u44 44) u58 58) u122 122),(R u65 Z26 65)⟩,⟨Z722,(R (R Z4798 u22 22) u86 86),Z722,Z722⟩,⟨Z1814,(R Z5539 u90 90),Z1814,Z1814⟩,⟨(R u127 Z2846 127),Z6783,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z185,Z4000,Z185,Z185⟩,⟨(R u84 Z951 84),(R (R Z4975 u90 90) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5747 u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3127 63),Z7005,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4276 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1294,(R Z5173 u106 106),Z1294,Z1294⟩,⟨Z2319,(R (R Z6100 u58 58) u122 122),Z2319,Z2319⟩,⟨(R u63 Z3270 63),(R (R Z7264 u58 58) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4496,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1519,(R (R (R Z5378 u22 22) u86 86) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2547 49),Z6534,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R Z7623 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7812 u116 116),(R u1 Z43 1)⟩,⟨(R u79 Z750 79),Z4851,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1868 u116 116),(R (R Z5573 u90 90) u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u88 Z2900 88),(R Z6834 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4073,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1063,Z5011,Z1063,Z1063⟩,⟨Z2125,(R Z5828 u112 112),Z2125,Z2125⟩,⟨Z3185,(R (R Z7081 u58 58) u122 122),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R (R Z5321 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2361,Z6204,Z2361,Z2361⟩,⟨Z3324,(R (R Z7331 u58 58) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z620 15),Z4628,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5405 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2645 u116 116),(R Z6590 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3586,(R Z7648 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),Z4908,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5639 u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3023 63),(R (R (R Z6882 u58 58) u116 116) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4128 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1161 88),(R (R Z5085 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2209,Z5872,Z2209,Z2209⟩,⟨(R Z3226 u122 122),(R Z7163 u44 44),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4344 u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1415 u20 20),(R (R (R Z5338 u22 22) u86 86) u90 90),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6312,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3394,(R Z7423 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z669,(R Z4712 u112 112),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5424 u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6684 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R (R Z7682 u92 92) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z154,Z3902,Z154,Z154⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5713 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3071,(R (R Z6945 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4256 u22 22) u86 86),Z353,Z353⟩,⟨Z1254,Z5127,Z1254,Z1254⟩,⟨Z2241,(R Z6018 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z7234 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4417 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1493,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R (R Z6448 u58 58) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,(R (R Z7485 u58 58) u122 122),Z3462,Z3462⟩⟩,⟨⟨Z706,Z4757,Z706,Z706⟩,⟨Z1765,(R Z5511 u90 90),Z1765,Z1765⟩,⟨(R u102 Z2782 102),(R Z6719 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3697,(R (R Z7724 u44 44) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R (R (R Z7767 u58 58) u116 116) u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z731 15),(R Z4814 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R Z5546 u90 90),Z1821,Z1821⟩,⟨(R u127 Z2852 127),(R (R Z6817 u58 58) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,(R Z4024 u106 106),Z194,Z194⟩,⟨(R u88 (R u84 Z997 84) 88),Z4980,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2084,Z5751,Z2084,Z2084⟩,⟨(R u63 Z3140 63),(R Z7027 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z5183 u112 112),Z1302,Z1302⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨(R u63 Z3274 63),(R (R Z7282 u58 58) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z602,(R Z4528 u106 106),Z602,Z602⟩,⟨Z1536,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2574 113),(R Z6550 u44 44),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3536,(R (R Z7632 u58 58) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R (R Z7839 u58 58) u122 122),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),(R Z4855 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1887,(R (R Z5581 u90 90) u112 112),Z1887,Z1887⟩,⟨(R u49 Z2927 49),(R (R Z6838 u58 58) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z244,Z4080,Z244,Z244⟩,⟨(R Z1074 u86 86),Z5055,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),(R (R Z5843 u106 106) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3198 u58 58),(R Z7107 u92 92),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z463,(R (R Z4304 u22 22) u86 86),Z463,Z463⟩,⟨(R Z1392 u92 92),(R (R Z5325 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2374 u38 38),Z6218,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3328,(R (R Z7338 u44 44) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z631 15),Z4648,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1606,(R (R Z5410 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2659,(R Z6612 u44 44),Z2659,Z2659⟩,⟨Z3602,(R Z7654 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z4915,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1958 102),Z5653,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3031 63),Z6891,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4144,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,Z5100,Z1181,Z1181⟩,⟨Z2217,Z5964,Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R (R (R Z7171 u58 58) u116 116) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4368,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1455,(R (R Z5344 u22 22) u86 86),Z1455,Z1455⟩,⟨(R Z2477 u44 44),Z6334,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,Z7444,Z3412,Z3412⟩⟩,⟨⟨Z686,Z4728,Z686,Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6690 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R (R (R Z7687 u58 58) u92 92) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3926,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4949 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2007 104),(R Z5728 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6972 u92 92),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4260 u22 22) u86 86) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1274,Z5136,Z1274,Z1274⟩,⟨Z2288,(R (R Z6028 u58 58) u122 122),Z2288,Z2288⟩,⟨(R u127 Z3257 127),(R Z7243 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4428,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5363 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2532 113),(R Z6458 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R (R Z7573 u44 44) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z710,(R (R (R Z4785 u22 22) u86 86) u90 90),Z710,Z710⟩,⟨Z1782,(R Z5519 u90 90),Z1782,Z1782⟩,⟨(R u102 Z2793 102),(R Z6728 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3708,(R (R Z7729 u58 58) u122 122),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33308 ok33308)
