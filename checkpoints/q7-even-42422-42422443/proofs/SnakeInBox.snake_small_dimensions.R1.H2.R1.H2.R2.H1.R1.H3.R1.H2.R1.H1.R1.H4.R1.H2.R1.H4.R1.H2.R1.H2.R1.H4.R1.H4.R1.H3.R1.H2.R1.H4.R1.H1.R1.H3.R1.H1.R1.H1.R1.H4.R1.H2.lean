import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s29468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 1062942977796276266) (lf 57349)) (node (lf 4362346521) (lf 6420151563962208682000) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964745) (lf 8855274924974350483510) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 74770549080072) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205143286557491204) (lf 3277173) (lf 108864268189756) (lf 9740205143286557491204)) (node (lf 11142112669538808283150) (lf 810731499300290584) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472097464460) (lf 8265123242996786741326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974903) (lf 7748398199865981878284) (lf 974903) (lf 974903))) (node (node (lf 1224996691971784716) (lf 963877532842246168) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12617949362) (lf 8855419023669752184856) (lf 12617949362) (lf 12617949362)) (node (lf 12691792317210438467608) (lf 107764957872164) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056415) (lf 91269397528596) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252200188107210760) (lf 878307492667850806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 8855247898978539700270) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 12617244732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1062952873400696868) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597575) (lf 3539279) (lf 7453367409167124955186) (lf 1597575)) (node (lf 417827) (lf 900799095143366672) (lf 417827) (lf 417827)) (node (lf 127556839309448) (lf 7527172404258653405242) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676941) (lf 1062924286098341896) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 3408255) (lf 8707755023276515573828) (lf 5033271307)) (node (lf 16174669969) (lf 8264925054926368129048) (lf 16174669969) (lf 16174669969)) (node (lf 63228026216531) (lf 105012487716872) (lf 63228026216531) (lf 63228026216531)) (node (lf 7047159865) (lf 1062926485121597452) (lf 7047159865) (lf 7047159865))) (node (node (lf 10134659219) (lf 109964249595932) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 918833285130780700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 1004400584578973734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105569) (lf 846758101591228436) (lf 2105569) (lf 2105569))) (node (node (lf 981886983751221386) (lf 981886984287633466) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248559293) (lf 8855337970971087274030) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 1062958376529264710) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 15838576676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 1062952873400696888) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7600869285471334072336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 8043699256020504772672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 129751499767816) (lf 1974385) (lf 1974385))) (node (node (lf 5167620109) (lf 878301992559493136) (lf 8707773038774536716358) (lf 5167620109)) (node (lf 133602945179827) (lf 8264961083723387158552) (lf 133602945179827) (lf 133602945179827)) (node (lf 14765670596) (lf 860268902083624972) (lf 14765670596) (lf 14765670596)) (node (lf 16846315707) (lf 882782498684698636) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931263069331460) (lf 864786796906020910) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 1080966172666970140) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1044940128319766570) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 1062940778772611108) (lf 3482023) (lf 3482023))) (node (node (lf 270363) (lf 1080969474624847936) (lf 270363) (lf 270363)) (node (lf 11953940559313576148996) (lf 7379535397975390371892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 15570821224) (lf 7449927719) (lf 7449927719)) (node (lf 3424565) (lf 8707709970787567370278) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 990907372917112888) (lf 11208302727)) (node (lf 1053944578863022218) (lf 7527172381168909221904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124496039062568972) (lf 8265069196502723313736) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8255348851) (lf 909804095509135372) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 1080971122617221136) (lf 14764703832) (lf 5301723147)) (node (lf 64325524299827) (lf 7600959361861928157208) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164759) (lf 105012756643852) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056891) (lf 8707809035685718540300) (lf 1056891) (lf 1056891))) (node (node (lf 14429659287) (lf 878304193998700596) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 1008918473160097820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695256) (lf 107764957872184) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522833) (lf 97862440861732) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 8265042163909842763828) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145191) (lf 129755190820972) (lf 16175145191) (lf 16175145191)) (node (lf 3473729) (lf 1062942977796014122) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 891810587452309554) (lf 548869)) (node (lf 6510092321) (lf 7084234350616960499728) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 8043645207327418089526) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 9127100424) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907719) (lf 3375481) (lf 120958896275516) (lf 9731907719)) (node (lf 91277957943849737030778894) (lf 900803493189877784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 8855446079352376918102) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781975) (lf 801717703244398604) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 1080947480969109528) (lf 9731956873) (lf 9731956873)) (node (lf 12617949332) (lf 837765192095219740) (lf 12617949332) (lf 12617949332)) (node (lf 51133398212635) (lf 111063492804644) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023615) (lf 801722101290909716) (lf 2023615) (lf 2023615))) (node (node (lf 84122707067016) (lf 963870386754863158) (lf 84122707067016) (lf 84122707067016)) (node (lf 516143) (lf 8855256906177794457646) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 13154902084) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 13153894436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3277139) (lf 7453376416366379712562) (lf 1335443)) (node (lf 10773348927598900822020) (lf 6715398548333900709904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 8265060181606887161914) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 8560136001704948105224) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 107212584542232) (lf 909834884653596740) (lf 11476770955)) (node (lf 16174817425) (lf 7379508360984463310872) (lf 16174817425) (lf 16174817425)) (node (lf 12470512453668770955282) (lf 891817738707189768) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056315) (lf 7453331359479384997900) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 113262784528412) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1008905279020367900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 14966636582) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 9932832788) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477269) (lf 900825489529700416) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 14966931530) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 7785349156) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 990899676335603768) (lf 13221568645)) (node (lf 15570616456) (lf 8855247882485865283600) (lf 15570616456) (lf 15570616456)) (node (lf 1679437) (lf 8265069192104676802624) (lf 1679437) (lf 1679437)) (node (lf 1657386792662171752) (lf 1062924286635638792) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79174300680324) (lf 878307490117713936) (lf 129755660517446) (lf 79174300680324)) (node (lf 6863008549520194945170) (lf 7527109335172172431384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120960373522580) (lf 860285394758287372) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846266589) (lf 7748524300655548481548) (lf 16846266589) (lf 16846266589))) (node (node (lf 99516071190661) (lf 918829992434565166) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 963875879145439260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810637) (lf 860290894866645042) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 882798990016725028) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 918844288233209928) (lf 221207) (lf 221207)) (node (lf 15369576645) (lf 8855274923874838855732) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 15838576735) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 129753513033766) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 7785349176) (lf 11208417415)) (node (lf 7315218469) (lf 8855337954478412857360) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871749) (lf 8855401035659521736776) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332403) (lf 1044912086343516172) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 878300893584719896) (lf 127558113624156) (lf 9731956875)) (node (lf 33538930286629) (lf 8855337958876459368472) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 122605479067668) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 8707908114877520871436) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 4094124085) (lf 1008923970718318620) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450662432) (lf 1564728) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326229) (lf 107756703383588) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 8855355988668131672116) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145161) (lf 7231754255613330292744) (lf 16175145161) (lf 16175145161)) (node (lf 3178821) (lf 846770194340085802) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 97862440910898) (lf 1106053)) (node (lf 12953329809) (lf 7895891089861657165840) (lf 12953329809) (lf 12953329809)) (node (lf 110514274869385) (lf 7896125297933001785398) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 765686707202113544) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268778629) (lf 3506553) (lf 1044938474623008828) (lf 10268778629)) (node (lf 11745419407) (lf 1080947480969052184) (lf 11745419407) (lf 11745419407)) (node (lf 12322920488879339913230) (lf 1564767) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913385) (lf 801717705391882252) (lf 7986913385) (lf 7986913385))) (node (node (lf 10805715081) (lf 98966985670684) (lf 10805715081) (lf 10805715081)) (node (lf 31339772698647) (lf 963865983540641820) (lf 31339772698647) (lf 31339772698647)) (node (lf 104575551798932480008470554) (lf 115461539381284) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 846758097833099284) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 7379562416274619760686) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1044942878508122180) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 13288128548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3424599) (lf 945853786067976242) (lf 872488965)) (node (lf 10846928735012479320070) (lf 7895990169053459496976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 7527172407557188288576) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 882780299661443080) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 734170311808974864) (lf 129755526299716) (lf 13624500363)) (node (lf 63225610018867) (lf 8043591147639215128600) (lf 63225610018867) (lf 63225610018867)) (node (lf 16309248211) (lf 14966390792) (lf 16309248211) (lf 16309248211)) (node (lf 8255266875) (lf 8117414146134136815628) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161436819) (lf 123156241842204) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 918834384642424860) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567305453124927564) (lf 105014769418282) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3260675) (lf 9933062164) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 927847087293972544) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 14093639762) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 6567806593440074252326) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3490145) (lf 990900775847247928) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 8855256889685120040976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625469003) (lf 8265123235300205346880) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507192107241) (lf 81373255860236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112159649513604) (lf 927831143100301328) (lf 120959835799626) (lf 112159649513604)) (node (lf 8929061901273685835922) (lf 7379562404179991855128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 891817738975625228) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248788669) (lf 7748542315054057996300) (lf 17248788669) (lf 17248788669))) (node (node (lf 810731505810817156) (lf 963877534318641198) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001394393267) (lf 918844280247222300) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 12819251250) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 1044928579017981988) (lf 3326217) (lf 3326217))) (node (node (lf 516111) (lf 981894683016511560) (lf 516111) (lf 516111)) (node (lf 8412634141899923931268) (lf 7896071253637961613364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1826932) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 8707664936990316838954) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3408241) (lf 7305793462074738245692) (lf 1122313)) (node (lf 4093943821) (lf 8265069165716397735952) (lf 4093943821) (lf 4093943821)) (node (lf 130305886871693) (lf 8043708269816829296716) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 6936723446222775697420) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 864780748853870616) (lf 15838642284) (lf 13892706443)) (node (lf 64325255864341) (lf 8265060162915189489688) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 14966489108) (lf 6510288983) (lf 6510288983)) (node (lf 115457138689183988937637950) (lf 801722100888141844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 963877534721294388) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221977629) (lf 1080987063388209180) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 12818513976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 120952453529636) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 8486430125394151096454) (lf 8855364995867386429492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 630578722407284744) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 8707746001783609655338) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 97864319959090) (lf 1597573)) (node (lf 1335331) (lf 783705503086903312) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 7527136375461634375738) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177963) (lf 97865662087176) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490069641) (lf 3277179) (lf 1062952873937961020) (lf 13490069641)) (node (lf 1581231) (lf 7379481339386699038744) (lf 1581231) (lf 1581231)) (node (lf 1071978770998050958) (lf 122604673597448) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852597337) (lf 882782497342423052) (lf 7852597337) (lf 7852597337))) (node (node (lf 1812111379) (lf 102265520603164) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 819754091852234780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 129755190755364) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969249) (lf 1062930883168108564) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 7527172397661583638574) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 13288333382) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1062960569982205988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 12616958008) (lf 1409392645)) (node (lf 11745419399) (lf 6862999522521609830416) (lf 11745419399) (lf 11745419399)) (node (lf 120410282221707) (lf 8265042170506912530496) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 111059801817096) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946296333) (lf 783715955024183312) (lf 1062957271447437380) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 7084369463003828371480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832787653) (lf 1044940126038065160) (lf 14832787653) (lf 14832787653)) (node (lf 2056427) (lf 7305793435686459179020) (lf 2056427) (lf 2056427))) (node (node (lf 29139004497941) (lf 878300895061114926) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 900822184887795740) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977997) (lf 891817740988891178) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326211) (lf 91263223513124) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 981891934036115520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530505183301) (lf 7527091336166825705524) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 1826904) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 801731996895559718) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 14764703800) (lf 4764803079)) (node (lf 129205167022219) (lf 7527136352371890192400) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458639373) (lf 8043699260418551283784) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 76969572335628) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973575) (lf 981891930814890000) (lf 1062960570519355466) (lf 1140973575)) (node (lf 31339638579221) (lf 8043645190834743672856) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 14966423564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754267373756) (lf 120955675049996) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 1080973869248479260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1044940128856637490) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 846774590507466788) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 927853684363739212) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 7527172400960118521908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 14966227032) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 891806189405798442) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 8560172059089269456956) (lf 40133852274697)) (node (lf 1351112876378849292) (lf 8855401004873196158992) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 130306960629901) (lf 8265123241897275113548) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564533) (lf 6936741460621285212172) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 918823944382414872) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 8043744270026546003992) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 105014769303588) (lf 6510288969) (lf 6510288969)) (node (lf 2105567) (lf 9932406804) (lf 2105567) (lf 2105567))) (node (node (lf 48932092846089) (lf 1008913530995081268) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559227) (lf 7527082325669036064814) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 12818743352) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 882808885621522468) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 1080983768276009050) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964805) (lf 8855419039062914973748) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 81372987424776) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 120957688315946) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3490121) (lf 8707908131370195288106) (lf 90117)) (node (lf 6509830169) (lf 6641512492847125954576) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 7379562420672666271798) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 846751500763168776) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740205143287027277830) (lf 3309941) (lf 7748542341442337062972) (lf 9740205143287027277830)) (node (lf 11142328850567594852390) (lf 819738698689249304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 8855419053356566134862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 765688908372852748) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 981891931351760920) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103366241173652) (lf 8855446045267516456984) (lf 103366241173652) (lf 103366241173652)) (node (lf 1794139) (lf 122608700391460) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 765693304271880212) (lf 2056383) (lf 2056383))) (node (node (lf 720660063086346376) (lf 900827140072210486) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 122608163684412) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 103361878130724) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3162451) (lf 107764085456946) (lf 1204363)) (node (lf 1368227) (lf 918813493921284112) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8265042167208377647162) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 74774575775752) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5033517067) (lf 3506559) (lf 111063828348996) (lf 5033517067)) (node (lf 1581201) (lf 8855220865286147522584) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 122604673761288) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528069060857626680) (lf 76973599031308) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 10403094675) (lf 112161125400604) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 927840484519739420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 122606687027238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105537) (lf 882786898610257940) (lf 2105537) (lf 2105537))) (node (node (lf 33537051025429) (lf 1008908582051905594) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 7896125293534955274286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 108864469893190) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 950308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 103361878130744) (lf 4630814725)) (node (lf 1368201) (lf 7896017190651223769104) (lf 1368201) (lf 1368201)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856946281) (lf 9127755784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000833945388945089052676) (lf 837759150552727568) (lf 909835984165224518) (lf 81000833945388945089052676)) (node (lf 133603213615283) (lf 8855256894083166552088) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960373522580) (lf 105012755988492) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846250203) (lf 8707745985290935238668) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516071190675) (lf 878307492130979886) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064487979) (lf 900825483422728220) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305037) (lf 105014769909802) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 801734195516096548) (lf 3514795) (lf 3514795))) (node (node (lf 270359) (lf 1080969471201927232) (lf 270359) (lf 270359)) (node (lf 11953940561512599404548) (lf 7600896326860307644468) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 15570108511) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 107763280150566) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 120952453791800) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 7896107262643771342864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601153036) (lf 8855365006862502707272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 9395535884) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239495) (lf 107212584484888) (lf 15570108504) (lf 3154239495)) (node (lf 29140480991253) (lf 7896107267041817853976) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 105013292859412) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056879) (lf 1044912086343942156) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 864790088797028387) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 1080976068271767580) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517664) (lf 122608700391480) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178773) (lf 1062947375842476068) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 981897979403911246) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 8855337974269622157364) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257865) (lf 630578717038575624) (lf 15638257865) (lf 15638257865)) (node (lf 3506497) (lf 93466273447978) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 909824986230226994) (lf 155655)) (node (lf 10805780625) (lf 7379382255796850196496) (lf 10805780625) (lf 10805780625)) (node (lf 57730333745161) (lf 8265006136212335362102) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 74772696563720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778631) (lf 3408249) (lf 127555966140476) (lf 10268778631)) (node (lf 11745452199) (lf 918817891967795224) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339946054) (lf 8855446081551400173658) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577781943) (lf 6936777489418304241676) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 1080947480969371672) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 900815587817930780) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1564708) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958111) (lf 6936777493816350752788) (lf 1958111) (lf 1958111))) (node (node (lf 87971199107208) (lf 963877534855512118) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581247) (lf 8043618181331607306286) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 13154115652) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 107758045659172) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3293523) (lf 891810590539431986) (lf 1597587)) (node (lf 1368103) (lf 6862972500923845558288) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8265069188806141919290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 8707709954294892953608) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 95668450910254) (lf 13154058308) (lf 13624254603)) (node (lf 131954281660560) (lf 7527082313574408159256) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698602707) (lf 909832137216704520) (lf 14698602707) (lf 14698602707)) (node (lf 8255332443) (lf 103363488743436) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161207443) (lf 117660831105052) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 1080962874132037660) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 122606687518758) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 120956211920916) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521685) (lf 900827140743299136) (lf 51129505521685) (lf 51129505521685)) (node (lf 614467) (lf 8855401021365870575662) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1044946177043005514) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 1062977062656868388) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 1062957271447273528) (lf 10000375941)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 8855365002464456196160) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 666609713080860684) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918813498284261508) (lf 900827137522073616) (lf 13288505414) (lf 918813498284261508)) (node (lf 8929061901273753084066) (lf 8043618169236979400728) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14765555860) (lf 860290892316508172) (lf 14765555860) (lf 14765555860)) (node (lf 16846266557) (lf 891789697939456012) (lf 16846266557) (lf 16846266557))) (node (node (lf 10268876933) (lf 918841538044854318) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 981890277923356700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 891806189405683748) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 927851485340483656) (lf 221199) (lf 221199)) (node (lf 13490495621) (lf 7379562419573154644020) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 15839518828) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 11141021734) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 1044956066809086008) (lf 13355901063)) (node (lf 4093992973) (lf 8043699229632225706000) (lf 4093992973) (lf 4093992973)) (node (lf 112713566560397) (lf 8265123239698251857992) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 1062926485121433612) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 819744752580083736) (lf 129757136912476) (lf 9731956871)) (node (lf 64325524332597) (lf 7600977376260437671960) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553853078) (lf 882810540257738772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007679) (lf 1044912087149379596) (lf 1007679) (lf 1007679))) (node (node (lf 14429905047) (lf 900827139937992756) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 1080981565829988380) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 778296) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375385) (lf 108856349229092) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 1080977171206242382) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 7896134304032744914996) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461640) (lf 76974940848136) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195205) (lf 8707709972986590625834) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 990889780730855474) (lf 1138821)) (node (lf 15100813457) (lf 8043465042451602014224) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147913) (lf 8265060179407863906358) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194637) (lf 6936741458422261956616) (lf 7584194637) (lf 7584194637))) (node (node (lf 13490004101) (lf 3539321) (lf 1062952873400926268) (lf 13490004101)) (node (lf 16040452263) (lf 6641611576436974796824) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 12818743391) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986815065) (lf 8707664920497642422284) (lf 7986815065) (lf 7986815065))) (node (node (lf 720655664502898824) (lf 107214463729692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30239992635415) (lf 981880382318559260) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 12818513956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056881) (lf 9932570644) (lf 1056881) (lf 1056881))) (node (node (lf 6107144219) (lf 878307492936286266) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 107764958265412) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 108857557303332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1062947375842787378) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8264925050528321617936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 7600959383852160712768) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 8707745983091911983112) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 878285499884830736) (lf 13154287684) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 8264952076524132401176) (lf 63225878454323) (lf 63225878454323)) (node (lf 14698569875) (lf 945860934235734024) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 8560136003903971360780) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 123158389325852) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1008906378532012060) (lf 4362543159) (lf 4362543159)) (node (lf 12839366271999406604316) (lf 93464864161834) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3285391) (lf 1062930883168370708) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 927848738507571264) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 6863008549512073887796) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 14966997074) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 765703199876530214) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 13556596792) (lf 1006706695)) (node (lf 102816082649227) (lf 7379535378184181071888) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 8855419045659984740416) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 8707529812508821061644) (lf 16175194349) (lf 16175194349))) (node (node (lf 112159850864772) (lf 963859940119330832) (lf 127556905664586) (lf 112159850864772)) (node (lf 1482805) (lf 7527136356769936703512) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 909832137485139980) (lf 65426915254343) (lf 65426915254343)) (node (lf 15906611389) (lf 8707773006888699510796) (lf 15906611389) (lf 15906611389))) (node (node (lf 1237015) (lf 981880387217866798) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 927851479636181020) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 11946156082) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 1062942977795899428) (lf 3178765) (lf 3178765))) (node (node (lf 778255) (lf 1008916278633300040) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 8043645206227906461748) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 122609640079442) (lf 16577781959) (lf 16577781959)) (node (lf 3473723) (lf 801734199945347114) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 107764756545596) (lf 13745036271623)) (node (lf 7315365925) (lf 8855364976076177129488) (lf 7315365925) (lf 7315365925)) (node (lf 130306960629957) (lf 8265069198701746569292) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 91268860657676) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 878307490654584856) (lf 1062970465587003480) (lf 11745222791)) (node (lf 33538661720085) (lf 8855355973274968883224) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348761) (lf 122605479329812) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 81367618846740) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 981883685752750132) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 6862999539014284247086) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668512) (lf 14965997624) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522841) (lf 127550328602660) (lf 3522841) (lf 3522841))) (node (node (lf 8191210140627507527822) (lf 1080981571400237142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 8043744285419708792884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 666607514057605128) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 108863060230186) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 846774592386596914) (lf 1138823)) (node (lf 303139) (lf 810727101253779472) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 7600923351756606799930) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 9127264264) (lf 15906726093) (lf 15906726093))) (node (node (lf 13490135177) (lf 3416479) (lf 7453376426261984362564) (lf 13490135177)) (node (lf 1433745) (lf 7527055291976643887128) (lf 1433745) (lf 1433745)) (node (lf 1071978770998018190) (lf 860280996443275272) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852597305) (lf 9395699724) (lf 7852597305) (lf 7852597305))) (node (node (lf 3422724115) (lf 107214866432028) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 837768490630152220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 12818743332) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969217) (lf 103364025614356) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 7896107279136445759534) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 14966898758) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 720932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 103359999082552) (lf 2483134469)) (node (lf 15503581351) (lf 7084360451406527102992) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243915) (lf 8855337980866691924032) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040911023) (lf 9127526408) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 810737552788455440) (lf 107759924871236) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 7379517368183718068248) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787605) (lf 1062954524547579912) (lf 14832787605) (lf 14832787605)) (node (lf 2056411) (lf 7453367388276404027404) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931263069331474) (lf 819750800632234030) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3825639449) (lf 918836583665713180) (lf 3825639449) (lf 3825639449)) (node (lf 15101305051) (lf 12819185706) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 846767993437601828) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 1008911880586788928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512800755778) (lf 8043600170231632674868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 14765514844) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 11140530214) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 15570108472) (lf 4765048839)) (node (lf 837765199679471754) (lf 7600923328666862616592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 8265060189303468556360) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 846753699786424332) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 14093582418) (lf 3154255887)) (node (lf 64325255864371) (lf 8265006119719660945432) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038389123694614) (lf 945860934504169484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058959399813308) (lf 127552744914956) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 10268893331) (lf 1080959579020197934) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 927853678659469340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 1062954527366152242) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 891810587452260388) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 963882483530252364) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 7600959377255090946100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 120959097798748) (lf 7584161895) (lf 7584161895)) (node (lf 3375425) (lf 11408965674) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 8707746011679214305340) (lf 9739988966106397196292)) (node (lf 1351139265865924620) (lf 8855419019271705673744) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1062970472097464516) (lf 8855419052257054507084) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1675403390463279156) (lf 7231889365801174908940) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10035172900632860393480) (lf 918841536568459288) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93091568025198314593222676) (lf 8265105198911463276568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287234073) (lf 105015306240036) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105535) (lf 81369766330388) (lf 2105535) (lf 2105535))) (node (node (lf 84626873552489231146975240) (lf 1080971125033140276) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107381) (lf 7600869301964008489006) (lf 12685107381) (lf 12685107381)) (node (lf 876647) (lf 14966227000) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 909830483788398628) (lf 3473693) (lf 3473693))) (node (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 8855446060660679245876) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 8117233999950018412552) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 127554758180906) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 846774590507515954) (lf 155653)) (node (lf 4362346513) (lf 6715299469142098378768) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745221) (lf 7527136373262611120182) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 882780298319003656) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740205143287027277828) (lf 3342709) (lf 8707773033276978577468) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 837753097467166744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097415308) (lf 8855446074954330406990) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880279) (lf 8560054939110678544396) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971768328) (lf 1008895936929988632) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12148162708) (lf 810743593928343580) (lf 12148162708) (lf 12148162708)) (node (lf 51133398278219) (lf 108864469516324) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 93468420816916) (lf 2023663) (lf 2023663))) (node (node (lf 720660063086346376) (lf 918841538581725238) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516155) (lf 8043600166933097791534) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 105015977869372) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 891820483057057828) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3195219) (lf 7748515314347014651954) (lf 1335435)) (node (lf 1400995) (lf 1008885487810871312) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 8855337977568157040698) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 7231970428395444469768) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3539327) (lf 7748542345840383574084) (lf 9597722763)) (node (lf 1974465) (lf 6715425574329711493144) (lf 1974465) (lf 1974465)) (node (lf 12470512453668972421186) (lf 882810539452432392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872483031964266987576) (lf 7231970430594467725324) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 12013707411) (lf 112163272884252) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 963869282075574300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 11140587558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 7453376399873705295892) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237069845) (lf 1008913531397734458) (lf 51129237069845) (lf 51129237069845)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 13557555274) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 127550328864804) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 13153894456) (lf 9463472261)) (node (lf 1908903) (lf 8043591143241168617488) (lf 1908903) (lf 1908903)) (node (lf 8634058123378647646346) (lf 8855355995265201438784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 1062924286098604040) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 878304191582781456) (lf 13288276038) (lf 112709673787531)) (node (lf 102816619585683) (lf 7084387477402337886232) (lf 102816619585683) (lf 102816619585683)) (node (lf 14765670548) (lf 860280996711710732) (lf 14765670548) (lf 14765670548)) (node (lf 16846250171) (lf 882782500563746828) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 900815593925050414) (lf 10268876947) (lf 10268876947)) (node (lf 67623924949035) (lf 918839882200645660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843421) (lf 105015306289202) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 93462246801444) (lf 3383707) (lf 3383707))) (node (node (lf 270351) (lf 1080971125838446656) (lf 270351) (lf 270351)) (node (lf 13758963909) (lf 8043618184630142189620) (lf 13758963909) (lf 13758963909)) (node (lf 6912794663) (lf 15571083368) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 108862791794726) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 127550328864824) (lf 11208351879)) (node (lf 4093992997) (lf 8043681215233716191248) (lf 4093992997) (lf 4093992997)) (node (lf 12249124504285601103884) (lf 8043744296414825070664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 945832893064970252) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 783715955561054232) (lf 15838576728) (lf 5301723143)) (node (lf 64324987412517) (lf 8043681219631762702360) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 860285395295158292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056863) (lf 1062926485121859596) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 864790095440904244) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 1008919572671741980) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095537184) (lf 108864469516344) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3277077) (lf 97864319909924) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 981897981551394894) (lf 1564827) (lf 1564827)) (node (lf 127008023060679) (lf 8043699249423435006004) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 6272523563778688778248) (lf 16175145189) (lf 16175145189)) (node (lf 3522881) (lf 7231970447087142141994) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 11945836594) (lf 155659)) (node (lf 12953329817) (lf 7526956208386795044880) (lf 12953329817) (lf 12953329817)) (node (lf 12101532535098123534344) (lf 8855301946572114755638) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941613) (lf 1062924286098178056) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3424633) (lf 129754989428796) (lf 13490004103)) (node (lf 11745452175) (lf 963853888912588824) (lf 11745452175) (lf 11745452175)) (node (lf 12322848423038629232654) (lf 122604942254092) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577650871) (lf 7305712370893166362636) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 95668450738204) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 918829986595848220) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 778276) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958079) (lf 97866467393556) (lf 1958079) (lf 1958079))) (node (node (lf 87971199090824) (lf 981891933365026870) (lf 87971199090824) (lf 87971199090824)) (node (lf 1564859) (lf 8264979110216524578862) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 14966882372) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1062957271447273508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 11946098738) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 7379481334988652527632) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 8265123232001670463546) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 7305793433487435923464) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 107214463729699) (lf 120959433146436) (lf 11476787339)) (node (lf 1466419) (lf 7600869289869380583448) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 12818907144) (lf 16309215443) (lf 16309215443)) (node (lf 8255332411) (lf 7748479264659274694668) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 119857706909724) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 864791188308672540) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398229021) (lf 860285396771553322) (lf 51133398229021) (lf 51133398229021)) (node (lf 3219847) (lf 127553281785876) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 918839888039215168) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 8265123225404600696878) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1062960575552520266) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 127551134302244) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 107759924707384) (lf 13221601413)) (node (lf 3959808043) (lf 7379517363785671557136) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 8265105220901695832128) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723048) (lf 6272559594774731063308) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918813498284261508) (lf 918823943845543952) (lf 1062958370959065158) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 8264979098121896673304) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1004406080392364044) (lf 1761367) (lf 1761367)) (node (lf 17248919773) (lf 8707754992490189996044) (lf 17248919773) (lf 17248919773))) (node (node (lf 12147957909) (lf 927837191689322542) (lf 12147957909) (lf 12147957909)) (node (lf 103916399648939) (lf 1008911876090232860) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 891817741525762098) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 11408850980) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 927851487487967304) (lf 778267) (lf 778267)) (node (lf 15369609413) (lf 7527136372163099492404) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 1564788) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 801734195918815274) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1062977062656868408) (lf 13356032135)) (node (lf 7315365931) (lf 8265060158517142978576) (lf 7315365931) (lf 7315365931)) (node (lf 130306960629963) (lf 8855419050058031251528) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 76973598867468) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 878301993096364056) (lf 129757942218856) (lf 13892722831)) (node (lf 31339638464533) (lf 7896125281440327368728) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 12819005460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 1062926485658894348) (lf 974959) (lf 974959))) (node (node (lf 7896026202252887867526) (lf 918841538447507508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094124061) (lf 1008926169741606940) (lf 4094124061) (lf 4094124061)) (node (lf 123709958095008) (lf 1826872) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408153) (lf 458788) (lf 3408153) (lf 3408153))) (node (node (lf 1826967) (lf 981902379597906006) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 8043708256622689763380) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 630578720528236552) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 107763548586026) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1044932977064607794) (lf 1204357)) (node (lf 15101075617) (lf 8264825971336519286800) (lf 15101075617) (lf 15101075617)) (node (lf 128106595131529) (lf 8265105215404137693238) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 93467615510536) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268844169) (lf 3187075) (lf 103361878360124) (lf 10268844169)) (node (lf 131403384971407) (lf 6715398552731947221016) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998051014) (lf 860264503768612872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8658002025) (lf 801717707270930444) (lf 8658002025) (lf 8658002025))) (node (node (lf 1204243) (lf 100066497314844) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 1008901980485435420) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 14965997604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056865) (lf 945837291111645204) (lf 1056865) (lf 1056865))) (node (node (lf 6107389979) (lf 900827140340645946) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 8265006131814288850990) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 122608700784708) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1062958370958917668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 97864320221234) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 8855220860888101011472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455051) (lf 7896107289032050409536) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943823) (lf 108860778528776) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 89619861569552) (lf 945863679793578052) (lf 1155085)) (node (lf 32439284424723) (lf 8855247886883911794712) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605361377491) (lf 105012487979016) (lf 133605361377491) (lf 133605361377491)) (node (lf 13946292525157864652858) (lf 8707709956493916209164) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 15944596496403) (lf 131952334995484) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655833) (lf 1080963973643681820) (lf 3825655833) (lf 3825655833)) (node (lf 1567303803656044572) (lf 846770194809847850) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3293443) (lf 81371645804564) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 963877535526600768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1564760) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 6936741474914936373286) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 14093533240) (lf 1543577607)) (node (lf 129205167055019) (lf 8264979093723850162192) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 8855446067257749012544) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 765688905285795852) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 963877532305375248) (lf 129755928952906) (lf 1171471)) (node (lf 33538930286643) (lf 7600923333064909127704) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 12818939916) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754267504860) (lf 909804098328018956) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3691192343) (lf 981891932828155950) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 963880277192015900) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 14966734898) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 93466273333284) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 1008916280780783688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 8265006135112823734324) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 127556167467096) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 846770192461004842) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 7748515319844572790844) (lf 13745036271621)) (node (lf 7315169293) (lf 8043744265628499492880) (lf 7315169293) (lf 7315169293)) (node (lf 121509793800333) (lf 8043744298613848326220) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 6567806579146423091212) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 900809545872900120) (lf 1062977062656868440) (lf 13892706439)) (node (lf 64325524299813) (lf 7896134288639582126104) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401673) (lf 105013293514772) (lf 5973401673) (lf 5973401673)) (node (lf 2105591) (lf 846758097832935444) (lf 2105591) (lf 2105591))) (node (node (lf 48929945329673) (lf 981891933230809140) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 7084360467899201519662) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 127556167467064) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 129749620293668) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1008926174237950042) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 8265105214304626065460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 666607515399782408) (lf 8255266859) (lf 8255266859)) (node (lf 3162439) (lf 8707755008982864412714) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 846774594265645106) (lf 1204359)) (node (lf 319523) (lf 819734300642738192) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 8265006138411358617658) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177957) (lf 74772696727560) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 108864805060676) (lf 7379382255801213173892)) (node (lf 1974447) (lf 7895990173451506008088) (lf 1974447) (lf 1974447)) (node (lf 8781650092016033906830) (lf 860285394489851912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852466233) (lf 76971719983116) (lf 7852466233) (lf 7852466233))) (node (node (lf 5570207763) (lf 105564055535644) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 864790088797028380) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 14966226980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 846758099712180244) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 963872585778118714) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 8043681231726390607918) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 945864786217418822) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 14764703780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 990895278289027128) (lf 4630618117)) (node (lf 12282290311) (lf 7379508356586416799760) (lf 12282290311) (lf 12282290311)) (node (lf 129207314768011) (lf 7600977398250670227520) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 120955406614536) (lf 16040714415) (lf 16040714415))) (node (node (lf 5167521805) (lf 878300893047848976) (lf 1062957271984472132) (lf 5167521805)) (node (lf 102816619602099) (lf 7527091320773662916632) (lf 102816619602099) (lf 102816619602099)) (node (lf 14161584277) (lf 105012488208392) (lf 14161584277) (lf 14161584277)) (node (lf 2056379) (lf 107761535320076) (lf 2056379) (lf 2056379))) (node (node (lf 10182836929063844724740) (lf 837765199141748782) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543129) (lf 927843783054671900) (lf 4362543129) (lf 4362543129)) (node (lf 14832853197) (lf 11409285162) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 11140382756) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663780156267462668) (lf 1008913531800387648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953832472922519257092) (lf 8264961099116549947444) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274567) (lf 14764728412) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 990883183661088806) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 15838576696) (lf 9597689991)) (node (lf 1053944579064422562) (lf 8265006115321614434320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 8855355999663247949896) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153054011731837160) (lf 882782497342259212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301739535) (lf 1008913528579162128) (lf 127557442535506) (lf 5301739535)) (node (lf 33538661834789) (lf 8855301930079440338968) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 1044940126306500620) (lf 135804116164807) (lf 135804116164807)) (node (lf 137454792966332) (lf 129751768203276) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 10268893319) (lf 819754099167117364) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 963882476215304220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 105015306780722) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 11945787428) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 1008918477656555596) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 7896107282434980642868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161865) (lf 1062977068226936936) (lf 7584161865) (lf 7584161865)) (node (lf 3408193) (lf 945849385739550762) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 3178869) (lf 882808888842813500) (lf 79791760533807327459983364)) (node (lf 1351139265865875468) (lf 8855446040869469945872) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 990904631520952460) (lf 8855446073854818779212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103915996995733) (lf 8855401009271242670104) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 12818251812) (lf 6510288921) (lf 6510288921)) (node (lf 2056439) (lf 1062930883167944724) (lf 2056439) (lf 2056439))) (node (node (lf 84628054144109948558278664) (lf 837769597188259894) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953559221) (lf 8043591159733843034158) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 882810542942093372) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 12616957988) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 7084387493895012302902) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 8707529810309797806088) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 129753781469226) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 882803388063350834) (lf 286725)) (node (lf 6509830161) (lf 6862873421732043227152) (lf 6509830161) (lf 6509830161)) (node (lf 48933166948361) (lf 7600923349557583544374) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 891787497707962376) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432583) (lf 3252619) (lf 12617187388) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 864774695634042904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 765688910251900940) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 1008913529116033048) (lf 9731956877) (lf 9731956877)) (node (lf 103366241173652) (lf 819750793317302300) (lf 103366241173652) (lf 103366241173652)) (node (lf 67626206978123) (lf 122608834625572) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 8707628896098669903892) (lf 2023647) (lf 2023647))) (node (node (lf 87971199107220) (lf 927848737836482614) (lf 87971199107220) (lf 87971199107220)) (node (lf 516151) (lf 8264961095818015064110) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 909834881834975268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3227987) (lf 882803389405626418) (lf 1597579)) (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 8043699252721969889338) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 103363220307976) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403029131) (lf 89619861889040) (lf 909834882774548548) (lf 10403029131)) (node (lf 1974417) (lf 7084360455804573614104) (lf 1974417) (lf 1974417)) (node (lf 12470512451469747699730) (lf 1004410478170505224) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528069060052320312) (lf 7305757406889440149516) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 14161191059) (lf 113260637044764) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 981883680853491740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 12819152934) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 108861583835156) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237069837) (lf 1080966176089964602) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 8265069182209072152622) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 13556768842) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 129749620555812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 107758045659192) (lf 10000343173)) (node (lf 1908873) (lf 8264952072126085890064) (lf 1908873) (lf 1908873)) (node (lf 8634058124478159274122) (lf 8043708263219759530048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 74774576037896) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787525) (lf 864780748316999696) (lf 127556637229126) (lf 112709673787525)) (node (lf 133603213631667) (lf 7379535382582227583000) (lf 133603213631667) (lf 133603213631667)) (node (lf 14094467220) (lf 765688908842614796) (lf 14094467220) (lf 14094467220)) (node (lf 16846119099) (lf 7453376395475658784780) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925139) (lf 900827139535339566) (lf 12147925139) (lf 12147925139)) (node (lf 94902964506261946789871642) (lf 927847081589604380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305037) (lf 122607492333618) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 846770192460890148) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 918844286085726280) (lf 778273) (lf 778273)) (node (lf 112713432342661) (lf 8264979113515059462196) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 15839256684) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 11140792358) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 129749620555832) (lf 13355835527)) (node (lf 2885984269) (lf 8265042144118633463824) (lf 2885984269) (lf 2885984269)) (node (lf 121509793849541) (lf 8265105225299742343240) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896947) (lf 76971719819276) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 878297595049787416) (lf 950360) (lf 5301985295)) (node (lf 64324987412501) (lf 8265042148516679974936) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 105013293023252) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 8707854071681992327180) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 864790088998453300) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 981902372551442460) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 122608834625592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293461) (lf 103358120001572) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 1826971) (lf 1826971)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 6936606350433440595976) (lf 15638241481) (lf 15638241481)) (node (lf 3547567) (lf 103365502009386) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 945853783786061874) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 7600743184681767469072) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147973) (lf 8855337975369133785142) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 74774575611912) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731907717) (lf 3449251) (lf 12617416764) (lf 9731907717)) (node (lf 16040452267) (lf 1008889885857382424) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339945998) (lf 12818571300) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1112522164304265398) (lf 97865930522636) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10805715085) (lf 107214061027356) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796951) (lf 927837185984806940) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072629275) (lf 1826852) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445859000902036996286) (lf 801722105317441556) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 8855274920576303972398) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 122608700555332) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 107759924707364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3359063) (lf 11946328114) (lf 1089541)) (node (lf 56628540203047) (lf 7527055287578597376016) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 8855446063959214129210) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 107761266884616) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 107215269134371) (lf 127556503011396) (lf 11476885643)) (node (lf 32439284441139) (lf 7896017195049270280216) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134419) (lf 9127583752) (lf 14430134419) (lf 14430134419)) (node (lf 8255266907) (lf 846753701665669132) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161240211) (lf 119859854393372) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 900819985864507420) (lf 3825655861) (lf 3825655861)) (node (lf 53332555702301) (lf 801734198536060970) (lf 53332555702301) (lf 53332555702301)) (node (lf 3252619) (lf 129752305074196) (lf 3252619) (lf 3252619))) (node (node (lf 51129237020685) (lf 918841539252813888) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 8855419035764380090414) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 111063493148746) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 129750157590564) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13288128568) (lf 13221666949)) (node (lf 7181131819) (lf 8264961079325340647440) (lf 7181131819) (lf 7181131819)) (node (lf 42336231399437) (lf 8855401031261475225664) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200706664) (lf 666609714423037964) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 112159850864778) (lf 918841536031588368) (lf 13556711498) (lf 112159850864778)) (node (lf 8929061900174174208146) (lf 8855274908481676066840) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 882810539720867852) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248919741) (lf 111060070252556) (lf 17248919741) (lf 17248919741))) (node (node (lf 12147925125) (lf 963865988708352046) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648923) (lf 1080969471201902620) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 1004411580500721714) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 93464394285092) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 963880284506996808) (lf 188431) (lf 188431)) (node (lf 13758931077) (lf 7600923348458071916596) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 950367) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 6936777505910978658346) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 129750157590584) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 8043708236831480463376) (lf 7315218445) (lf 7315218445)) (node (lf 121509793849485) (lf 8855446071655795523656) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 6272640659568023879692) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 837759151089598488) (lf 15570206824) (lf 11745222795)) (node (lf 64325255864357) (lf 8043699234030272217112) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 9932890132) (lf 53332287348809) (lf 53332287348809)) (node (lf 909407) (lf 765693303332306964) (lf 909407) (lf 909407))) (node (node (lf 1253401) (lf 927848737702264884) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 1080983764853276700) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564941984) (lf 122609640030264) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424537) (lf 5906038820) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 1008923975214694486) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 8265069185507607035956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 8707493781512778776584) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 882798991359115306) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1062947375842525234) (lf 1335429)) (node (lf 1008911880453030032) (lf 8855121781696298680336) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 127556839325892) (lf 7379562422871689527354) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429734148749317144652) (lf 8707628889501600137224) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110511187435657) (lf 3219847) (lf 1044938475428446268) (lf 110511187435657)) (node (lf 8781505959233624260750) (lf 7084333434206809341976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 105012487553032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8658002009) (lf 846753699786588172) (lf 8658002009) (lf 8658002009))) (node (node (lf 1543675923) (lf 107214597963804) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 1080959575597105180) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825607806998102042) (lf 127556167467044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056833) (lf 990873288056438804) (lf 1056833) (lf 1056833))) (node (node (lf 12550627475) (lf 918836589504331834) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 8855301942174068244526) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 909835989198389318) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 13556596772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 882808885621522488) (lf 4630585349)) (node (lf 12282355879) (lf 6715425569931664982032) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 8043681241621995257920) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943791) (lf 8707754990291166740488) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932939) (lf 107212047613968) (lf 8707809066472044118084) (lf 42333143932939)) (node (lf 63225878470707) (lf 6863008534118911098904) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 122604674023432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056435) (lf 846753703544717324) (lf 2056435) (lf 2056435))) (node (node (lf 15944596496389) (lf 810743601377476654) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 864793387331960860) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305051) (lf 882810541734133802) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 765703198936973348) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 981890282822516800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 7379517383576880857140) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 778328) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 8707628905994274553894) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 720952) (lf 2617319431)) (node (lf 129204361715851) (lf 7379562399781945344016) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468997) (lf 7600977402648716738632) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177961) (lf 801717702841630732) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973579) (lf 981874338628845584) (lf 8707809069770579001418) (lf 1140973579)) (node (lf 31339638579237) (lf 7896071238244798824472) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 9396019212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754267504828) (lf 9395961868) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5838675991) (lf 1008901984982138926) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1008916274136809500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 105015306551346) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 97860293378084) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 1080973874818842696) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 8855301945472603127860) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 12818743384) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 882798990016839722) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 882808886963765308) (lf 40133315338245)) (node (lf 7315365901) (lf 8265105194513416765456) (lf 7315365901) (lf 7315365901)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 1126035163082014898) (lf 765688906225369100) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892968591) (lf 900827138058944536) (lf 1062977063193772136) (lf 13892968591)) (node (lf 64325524299797) (lf 8855364980474223640600) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973401625) (lf 122606686879780) (lf 5973401625) (lf 5973401625)) (node (lf 2105583) (lf 882786895388770324) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 1008905283517022260) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557187765) (lf 7379508373079091216430) (lf 106115557187765) (lf 106115557187765)) (node (lf 876645) (lf 129755190755384) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 7785087012) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 1008926176385433690) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 8265123228703135580212) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 7231790284410349322248) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 11409227818) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 7305793456577180106802) (lf 1335431)) (node (lf 352291) (lf 864770297587531792) (lf 352291) (lf 352291)) (node (lf 127556839325832) (lf 8855301948771138011194) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175177933) (lf 990866690986672136) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 3383707) (lf 891820484265033796) (lf 1138699)) (node (lf 12953444497) (lf 8043564126041450856472) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 1004400582565707784) (lf 1728595) (lf 1728595)) (node (lf 8657772601) (lf 990868890009927692) (lf 8657772601) (lf 8657772601))) (node (node (lf 5570453523) (lf 107215269134364) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 900818886352863260) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 765703202493775910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 8707709960891962720276) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 14698373275) (lf 14698373275)) (node (lf 12953559201) (lf 8265042160611307880494) (lf 12953559201) (lf 12953559201)) (node (lf 8929278100447367282850) (lf 1044943978019749958) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 15570108452) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 1044938474622779448) (lf 2483200005)) (node (lf 15503646887) (lf 7527082309176361648144) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456770) (lf 7896125303430559924288) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 127552476479496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946263557) (lf 819744752043212816) (lf 7748542346939895201862) (lf 1946263557)) (node (lf 100617462112403) (lf 7600878297068635340824) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832672917) (lf 122604674252808) (lf 14832672917) (lf 14832672917)) (node (lf 16846315739) (lf 7748515293456293724172) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 878304193596047406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11511056563710617616408) (lf 1008908577555300380) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810651) (lf 14966669354) (lf 1810651) (lf 1810651)) (node (lf 3449251) (lf 91265370996772) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736230924) (lf 1080969471201902627) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681079912863791333380) (lf 7084387492795500675124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 14967079004) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 103365233573926) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 950328) (lf 10134560903)) (node (lf 1053937981793255562) (lf 8855301925681393827856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249052438445024641036) (lf 7896134315027861192776) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1990771) (lf 891789696731217932) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 1080953530431176720) (lf 14093811794) (lf 3154239499)) (node (lf 33538661834773) (lf 7527172385566955733016) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1062954524816015372) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753327849660) (lf 9396191244) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 12282175639) (lf 837768497676632116) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 981896874993221660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800609) (lf 105015977410616) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490065) (lf 945853783786012708) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 1008918479804039244) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 8043681235024925491252) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 127556167565416) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440961) (lf 93464394399786) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 3228021) (lf 7453376421863937851452) (lf 9740205138888510980100)) (node (lf 1433647) (lf 783709901133414424) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 8265105228598277226574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974935) (lf 93467883945996) (lf 974935) (lf 974935))) (node (node (lf 1224988445433233416) (lf 963859940656201752) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103366241173652) (lf 8265123213309972791320) (lf 103366241173652) (lf 103366241173652)) (node (lf 5973286937) (lf 14965735460) (lf 5973286937) (lf 5973286937)) (node (lf 2056431) (lf 81371645378580) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210772) (lf 864791194952532022) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105565801365684) (lf 8264952088618760306734) (lf 105565801365684) (lf 105565801365684)) (node (lf 942187) (lf 12819333180) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 103359999082532) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 684626310076760080) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745223) (lf 8264979114614571089974) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 765686706262540296) (lf 15906726059) (lf 15906726059)) (node (lf 3375433) (lf 11409457194) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p29468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33e067801301a5201e41490b1100e428a414c829089e113476e4829a1aa116c76748259c5e39042268e389027072c080480d83261452403c455089a3af2402c62b0c991a462ad80f70d211fee05584448fef38bc720845b1bd51fd62da85fd0c451f2e2a682090f76159c3e0c7e30f7b214c42847bb84120e723d3c04b00ee00b23d2c15f041a062a3d1c6b3032a0d223d0c38d0d8a18bc387479f809e0f423cec67502620b323ccc5a704511e5e2e2805b07b91de603f87658f1a1d2644b87488e8b1c7c36a43bb874e0eea3a1c3a707851d06443886a8217042c064473f85ea19ea399c733110219ea39ec68d02d60c9239dc805112a1e2a39bc5af00820f0a397c68d02d613a2396c1fd03aa15943c0889f10911cae1d68663023a12a236fc13f0dbb1e4435ac86d0ec91a9602683d08d3f1aec29046978152032234ac5550ae515ee1d986090162110a28bc0a90516097a090c151004601dc08780c880ef048c09081f2801300243cb4007800e036c03b80dd01f2035417d857b0a2e00d42358d0f078a2d4c58586918c7a1262330c55b0c7a127230ac6dd0de61b7a2fac15f030517ce2ad84988bb71cec3ce45c18f3615d642387fa85631bc4326889d04a3227c43741d1912a2012018c72b0fe9002644a8862800f03e401a802f05f615ec00380d308ee3e82003c0351f4615d4224803505f615ec2358f970bde000c00480dd08562024397885b100a1cac434803304a2168407c81cb038a00c40178617056209b40da87750e8a227434886950b42074c0e88009000e190c2ed86f10cc216022bdc037006a3e222bac0f905f6145e01780d285670acc403439b8e6620a21a2c5bd07b50cfe396886484a3094401a8f9f048a3cf2159c72d0fed094607c8035005e094417d82b1819202a47a6425181b601dc0e981d10396071401b80310066001c00082b1056616fc11987970f321cac396883f10c61e84412885904a215dc2bf85f10be617d42fb85df0e26192c437887110ea1d1439e8741106e22743bb8811109e1bc40db84610cfe1a4c35a85690a2e14c2128c0db03a2072c0e28035006200cc0048007000609441b681b50eea1dec3a287410f9a1eb41a4827d0d5a16842c042b381b6037407c8035005e0024003800300020acc11987990e5a201c17d80d3019211240558f970bee10aa159c0db01ba03e401a8031005e002400380030af60acc1b682510f4e1cdc406879f1cc50ace2e0857b0aea0ac406d80dd01f207440e581c5006a00c4019802f0012001c00181b50eea1ddc3bd87450e7a1d043e688710f5a09f415982fb806a00c473142bb8e6e2032159c0d3019211240558f9708562014406872b0e6e21a43d3825106921b84326861685630ac417d80db00ea072c0e28035006200cc0038001056608cc3cb87990e561cb43e582bb068606d47b6877d067e1d0c3f142b381b6074c0e881cb038a00d401880330b82170c1598343068a06d43ba8745113a1bc434f8f6c85f70ac406d800700020bec11987990e5a0aec1a1839a85771eec3d08007000a000c15d857f04a10e6e17d800901ba000406d800704661e6439688070f2e1cac3e582b100ea03e40e581c5006a00c4019802f000606d43bb877b0e7a1d043ee87ad04fa17c419f879f1cb10cfe0e881c5061a0cfc38b839a85f70ac406d81cb038a00d4018803305660bec1a1827d036a1eb443b877a85f7036c15882b3068a170c2e0807501f2074c0e881cb038a00c4019826d036a1dd43bb87450e7a227444582fb0de1136e44a879685f7170c2df857d0af615d400380010e2e0bec352830d04620cfc3cb88950f950bee3898031005e0bec224861710d61cbc43f867a85f7034c76b42b38afa15ec003800500060aec12887bd110e1e8a158c0db0396071401a80310066001c001800106ea06d43bd87410f5a09f42f882b104621e6439687a104a20d1415987a50002036c00382310f321cb442c8807006a00c41ba8033039607140da877b0e821eb413e80dd01f200bc004800305f6160430a842b09b6398a17dc03500620dd401981cb038a06d43bc873f0f821dd43a2889d03a607442e085c30de21a7c34b82fa8f4b000406d800704621e64396880701f2037401a8031005e00240018e670f3f034c224842b09b51ad60048005094d136e06480ab1f2d0ac601a803106ea00cc0e581c5036a1dec3a087ad04fa17c440987790e7e1f043bb873d111621c442587750e8a227441b882f01b6001c0018001062a0c3415882af05f609442d4879f0f421e8c3d287a70e561cb439787330e6e20d44348799104e226440682330b7e17042e284db0d6a185c389864c8d6b03e40e981d1006e00d4018802f0892117c069852d0d6a1bc434b8e6689b701dc03a80dd03a6073c0e581c50012000c215842f08a2445428984db0dc2159c28086a6a22b074c0e881cf0012001428586f1094e1a5c26c5113909e1d7643b875ca22305940b4802ca21f059c0b1802ca21b05740ad802ca217036c081510987060e6a883c089011e00b207dc0b901f5441619c833b065e2ae2881c4571c79440611180210b22090287fc2230b1e0b1c12042d5a1fe0b548808f8305ae407216ac2eb05aa0ba47b2510185b60bbc7ac50ffa01a3db416e9038a1fb019403481f2a1f7057c0c443bd874e0ef287cc2090731) (ReplayFast.packedGroup 6 0x1fba8bcc1e9031545de8898102a2eb083c34a514f8fe21e1a89fc02d028a061a896c85d1091017e02e805f03e5448e39a8786a1f3040432588a58ec221ea451c633093516064368580914312ec397489f8a4e132a44ec6330cb9226e1ef84ea912f037408148958fae2152447c1310cea0b3a443c227227d048602581209103012c064472d8a9a1cb218ac21d062921960fe88648e7f16c439f47cb87061f2a07dc1f901f521de01b912c90a7088c8a745c38712170a423c55522450f0e1d383c2903f0e9c44b480d8a9e20321a2c3a906891e6610d8798821701140854517844a145a1cec38307390a161c48284885f0eac21745678a9a159a1eec3a907b90c6e1c3831a846b087411a4233843a08ca118c21d04610a1e1c4828685030e24140442b875610aa144c38905110a0e1c482828453086c11447e7870643e21ccc38307310e5e1c18396872b0e0c1ca43bf874e0efa253c3ad094d0f661d483d887b70ea41ed44a5875a1292288c54f0a2114562a78514891f154c24747818fce1e023f2c7e70fc91f5e3f387d68f931f9c3e447b78fce1eda3b9c7e70ee51d863f3876083ab214c0ea477d90a61df240ac8531029200e429881e8ebf214c3af47d990a6200a3b8c8530ee1003e3ec800e8f2b1f643ca47518fb21d4239ac8470e69211642388449057211c415487590ee21d240ec8771039200643b88008f6721dc3d947ad90ee1eb2418c88f106120e644d88389023226c40847cf91361f3a3d5c89b0f55217644f885c8e73227c39c4837913e20da417c89f105d205e44f88168f9b227c3e647c3913e1f0a436c86d1101210e43688429083221c4204809910e20223abc8870ead215e44a88568e5322543944823912a208a378c8a50de1218645086f090bf228c378485d913a1bc22c0c85d0b01215e42b85808f1321842c0478790be16020eac78703a91e163c281d48f031e240ea47398f020752007c739001d1cd639a800e8e631cc400747298e52003a1a3c385068d0d261c2834886970e141a545138a9e144a26bc55109ad13662a884d8891b154c246448b8aa6122a248c553092110a61d58428885b0eac21644278756109a254c3ad095115962a685648ac315342b045638a9a158a8b1c22522c5456e104915aa2ab0e348aa469f8aae1a7a2b9c5550ae544ee1c5913aa28315548a0512b8ab244aa8a2c225228944f61c6913ca2e7081c88e47bb8e3a1eea220c3b30881435633a90d48ff70ecc3fd4737874e1cda3d1c3850f451e5e1d487968f3f0ebc3cf46a5875e1a9214bc391052d12762ad849c84b7089412d425f844a097a12ec22504b90f461d783d08a3b155c28e44478766111a21fc3b3087d125e2ad8496892b156c24a449b8ab6126a191c38f06450c9e1c7832686530e3c1944361871a0d821adc38d06b50d661c683588483088c1204261844a0982164c22705910b3611382cc896f0ed425b43f387620fca276c55909d913ae2ac84ea89d315642744321871e0c82192c38f06490b4611382d08597089c16542cf844e0b3a131c22504c50fd61d883f487e30ec41f843ed87620fb21f7c3b107dd110e1d98442888b0ecc22244e58ab21392273c55909cd0e8e1c583a28a4b155c29245218aae148228fc5570a3d148e2ab85228adb15542b6456b8aaa15aa2b8c5550ae1457e1d8915ea26b089489a472f8ab21cba3cec2270f391cf61c7873ca2e321343b7c88f0edd45be0e581b48f071e0c0ea516d80820f028b5c11d0ed145a602781509067214c41947c5911e1f12032c06503e5459e3f88882a2cb046c3b45163851a02b412f51618ece220a8afc06d0bae0fd28aec0f301de00b21e0c3a70781456e2a6871d0ac945660fd8367032206e28abc1fd10aa06e43bfc7e70efd451e1049146a2ab1af41ad45698a9a15a2318c6310c5e167a8a9c38f02be0c828a8c84d111b223c446514f8516097276ac44d08b63b528a6c6f50dfa1b523b4c3a7008204f43b483c0a2970ed41d784c6a293156434483e509d5451e2a6871d0aca1f048845145876618242cf514380961a5a2b7c555041e1c842b7435d871a0d728a0c20f0add44fe168802d04a6066c1af45d58baa174438742b984420ae289ec6bd06b944ee39183a290cf219c3a7c8470e9d44e6105818a8f5f0e2c106837d0745094612887ae8b87036c14343158b86199c18a8581046a176c430435f871a0d7a89bc38d0d7a0d7a89ac60901620982899c63b0c6e167a2b9c7250ae544c653080b916a144be27f8c66a25b10242d283c0a20b384478181751fbd2a968828aa5066a0cf45da4aa5a20a2a941998aa6a2570584274512983ae07840c243c38b560f0a3f8c8470fe1449e0eb81e103151d9e42387668ed31fcc3ec8768893315540768498a24b0e2c39382150745448e3938570a2431c8c36d511f8c560e2406d8284a23b153438c8566a2370ec42ad855907e9446639391188f7322543dc51198aaa08542b95117841644560768112831b063485885af21e106362d485ab216506260c481d90319435609884b686330e1c18c48998e921faa3ddc3830f75225e01b83be911742ac22b90e090ff42ac22d8ed6888302ac22048718fb621ae44f87ae90d307740f7811290cb15342b381b710b7212c3bbc89b0eed2166106885182c2062a414c6b90d6e167a069c6010c7d)) (q (ReplayFast.packedGroup 6 0x1642218799090e1e2c018834499a733746608cd11992334c64a8cc3198a0ea411082e30236016405187990e6a1e4a98ec38f0722375e2eb806d0481375698e931f1bae1a6c6ea531f8d421a746ef531d9ae235d434c8d78a637163400d82408ff717f43fd520585a648143a153198f2a08a298bc17901014c5603183f2a627028c2fb842c97072e0c19a8a96a6230e341c7930f826219d4168530d882a4c2e02483d0a61311dc1e85307866a3032982c38d07224bea981c38d0722487a980c38d07160dfa97fc60904c54bf620383c0a5f702a412d52f9880616f497bc05907b91b7601f813d0dba08a297ac04325914bce2e583f2a5e319ac08f84a6a5df05340c352ed8c56192a967c4f7259d4bae38d91eb840a47aa91bc673246d4ba6789905f05f23db2973c0bb03f206ea93ec5d924fa107291cc0e724714a6610380dd253215a2972c0350b620bbc971c08125c31d9411452df80ae00dc040889907794b760cf86c70a4103a607480eb00594b6e10791bd8e4246f2423d1b30739085610a8846a5b314a421290d0a5af1c7496852d5840e494a969c3c509914b461038568a59f055c33f84d6a59b1f3c43052cb855a0c1a964c5b307814b1e887802d057e0c923d3c0a9044a1e9a962ce2102ea3c62961c1fd032614ac8d5d1ab0ac94aa60c98acaa25f07f4954412f866a04ba18dc33502aa1a0418d506da25e41b434e90f6a25f1a64350906e95f744bc57384f515f544be27b912e95c713e457152c182d613b2571c4f109fa2b8a909c67f0d4504be0aa9212825704bc09581f2a57f13c454651e183264782909c715040613f490952bd846e0a5a934c25f0c6a49a28d8c2090fb646c295dc63d01ee126a943c159250d4ae61b2824d23c54ade2f58248a56b0b4c94782d4a5630d2c9589108a567082412683650d6606548d8834b25631f3c3ee52af81521eb62ff825e8f5318ac1b2824d04f61ea43d6886b0fc20a140e291b4a55b08248d851d78d66475a955c24d06ca09ec3d487ad10d61f8414286e3221149d63599274a5530644359852b24ef0d2c93b81baa3a70f142a486bb086247148d7851d08f6078c258861b23a6125a919c85d246547460fc875f0efa4742953d1130201493638c82072499490e9218100a54b011406452a3895613a2950c07903014a7e3038260a53b04e40fb81b8a537058c1905299891e4a5e40e884ea52b0c8434382cea5270abc3d15291855e0d22947c12505914a360b584eaa51705842755275849a447c93a834aa513093488f52878d060c62942c439033a148a89fd13f031606240a5910ca27f022c048910d227d491631487590ebe205c43c9244a50700740a8527b886249ea3b6c76d03694a0605c90f8a4ff1e04410527d80e2040a93dc6f30dee49e629181e30be549de3be87d4a4eb1f3c3d8527382c2226a938c2ad064949be04d88588577124424785bd057610b2936c33f0fd549ae1b99254a4d318242f952678ba60fca8e2c6bb2389499610a87272379498e0af8186a4c3084c915525f90622132912d225091d49761398f9ca4b7092c1af5259a226488a92bc8391095495688481bb0efa1f8a929c0dd020149462a48484a49f480c1e0524d8c52037487c524b905e21242b452498f7a159a923c2510c95491624883ff0c99490e3ae8784a46721bc32547b78c56036c41088170ec21edc4379232a48318ac06d8849109e21ac3ae88752467447c91981008db71bd437e86daa47f205c247523d8d0a1c3a91dc425247318b424752378cde1c3a91ac62d050948ce137864aa4631f8c917c7bd0ad10aee15d8786a45b12ac29086fd09d148ae3908694a453036c31590f8a44f06441b381baa44b4614080522381b60402910c7250ae1487e2ff825ca43b081405e91ea90032004427521b849a0d2a90cc3c50841485e293856ca42b01e408151a9841246a28c6d18d0c95484e2b491710301484631591e8a41f1c84906c5470ad5482e211848ea41302e48ff51e98e3647a2903c7210a8e464a902c22924071e543f95201a22615a28ffc0db049a040488f91fd90d61d628fdc6b3084a14528fcd10f064d47de0738490a3eb1b1c29251f383fa02e48b991ad109e072c3ae8100a3e3057c19251a58c5246928f7c0dd0922100c32651ed8096032a8f5d109236604028f4d1b723cf465432551e584ea39fa8f1c19523c31acc1a551df9d0609d480051dd837645f408051db878a10628ecc3c50981475e0ca8514858b0b1419051d582be0c9a8e9c3e10b3d474640981baa39f46cc88451cd82ae06028e5c629091d47262eb83f2a38f078c08951c58862148a8e1c097222d46b60fe91aca38310c434851bf840e0374314864b10f21d7c4018103092201c41e98418a37b150c2b851bb8862193e0cf86c70a45192632786e30c9146e60fe8566a36f07ec8dac71b221146ce3af87e2a3631c7488451af8c421b528d6d1732357216c0dd51a98e3a44248d3c7c10acd469606e848ea34703748bb51a190ea19328cfc1910375467605580d0a33706ec42d8566a3331aec29151978dc244228cac7e510f5464e1098570a323084c34a518f8182184c13e476d8eee1db28c6d1870ad1462e1ea840ca313159c8c3c7bd10f122964528102a30b205c3ac51838c5a0a1a8c0c8a50c9945fe0dd810522fb1d743bd517b8736) (ReplayFast.packedGroup 6 0x32ac6594c95805e010c07c82ed04521e4c3a78c1119ba091c64a4cbb85f21cca608c05702e601ea442c3910716195c155473f871a0e3c608928f0b2a0bf439f8ccf1afa32ec1328d368e7f0e3c1c6928f05a6010c39f931911092a56199833d152932ee1c6839119751cfe1c7838d251e0bf4608865f1b9a1cfc6bf4cb980ae020265acdcd0d3635a2655c6630cf51fee23887fa84370e441c5810d055502de282842c80c30e441c582aa805f342c6938061005e33541338d3a805f342c05b8d2700c200bc23b8dc704d234ea05bcd27048632d46c48d271a1632ac2d3802f08924c7405b83bf0fe61e546938cb51a1632ac10d8798996b349c1218d0b006a32b2655d31f1b8132a62de85de993b047409e4c9b82f24b92647c22924060efa017cd27048a00ba43bc335180516ee44c83c0868b0bbc114433f806e0f0444c807e816f0fec2048ca880c30e341c7839104ba4c6c12d402f805e018405b85a70b4a340205bcd910b66345a030c02f1a4e086c68580611b22010c98e8d9f04521e4c3f8824319720ff41e040619a4e00bc685821b191e0d141d3804304521e4c3f88877016e086c685804304521e3419f931d071e0e442dd8c9b00c209042c1858d193a32963208622993b177c34d83fb1ac9326e02182290f261fc498e8ca907f60f021a2c02f0689325e2c1858d0c45323e693802f263a32946938d0b04361fac0178d9298230e341c78787824a0b42333d2ed04a2170a321c05901010ea601f817325c5086e1698d75043633ec67e82db1a35086e169866704360b5c6bc421b9aea357205bc0b704360b4c6ba86430752345c1728d5887530b4c6ba931d0cce341468c8cfb0cca0ea2333c2d31aea0b941778d448c8734041728d4a843702dc10d8d91068b1a6c6b0421b816e4c7410d866518220d146828da10c8610243338cc31b2e1e4c22687f1103d190e98e8da125fe326c65585f11b5e34e21a2cc11068a1a6c6bb4345982219941a283a98486325c64785bd04420e9c1c083a91a1236bc67c85f10c861e1a10dc0b71b824c7410d8d051a9a010c9888d9d0e67198c10fc2290e661e4210dc3fb0436087c68c87eb8086045210fd31107f616f41d3838d071e0e441a28d110cc61fac120858d0b1e0b44011812504c6338c67c8041043e17c48a783c08fd70fec1d3838d071e0e44028801b003a01841688c970b2a21dc13187e919f2087c65a434580860fec08ad24f045102de98e87eb1b8234c405b82d3022a01846c98da3197a346c6f08037068a08a208ac0b705a6086c6c9838d071e0e44120858f05a2049408a82d3193a338c3b48cfd02e6355a64ec043249e1e6210dd31d1a96353467d8d5b008632743cc40b7871a0e446ba8cfb1ab6086c2c68269016d32761a282431939086e1c6838f0722090400d8269043535d61c6838f0722350616582c90b1e00741204d31a63a32966988d8708063292698d31d07f6102491247eb8fd63644608cd171bba090c65c931d1b3e0ff40218c111b56113440f87f30f2a08a416b8d74997702a41314c119b5e09a46a047eb8fd630446ef4ca584863292608cc11048632ea608d2ff182232ae1218caa982336bc1218c109937010c1d385bb04420e343c487950f320b5c1348c9b226a34c297fc423193516ee98e838f072216ec2de824100c232a264dc703071a1c341c783911936163430582410036096a912c2431951326e1c6839104d209741218c9a9bbf1fac6abc243192d1fae98e8d568ccf4c746d782691a710ea601b85bd080601641d48221089a17bc1df87e90fe61fac01888570ea2199a321c03708061fc41e04345806e100c3c987f1103e116c22685bd080601643c587930f1a00c43a7833f068a020403f85df03fe037432192249b5f0e341c88dad8c1202c41314d57871a0e446c98da31a363784021840900b209a46a18d57103e116c2268ce11b5e02ac97f4d578fe61d443ca80810f320cec6bc4667867e0d141ee866b0cd2199c04085df0c524b3c389883310bd330e01a82e50f3132d62de83a9196900be01785b71ba932d60188857068a17dc2f88487088636b2608c269193500be608931f005e0f440248cc2805f4c7c693802f0136355a017cd270e124c740f58cb509d600bc37d81dd0d2a2bb66ef8c7709fa2bb298fc2451a4d32d66088cb51a4d33262fb842a996b090c65a4c11805e349c6648c10a45f1ca43c58228999301c40f586fb03ba1a54664879f030a377c6da4cc980e233226efc4f109ee2bc2689d22f0f8d3046038802f1a4e4c740f581dd071e1c241c584eb187e30440c58aed0662344c6b84d57a63a07ac0ee8185083e1e7a689c7091a4e4c740f584eb0df6077427e869518ed00be693802f07a2090c6644cd3894e1fe61cd87f899a316c417282289993091498e841e94ef13dc27e8a76998732e465a8699197928162a980e703a9173650283331411086e12d8d2c816f0974696402fa63a0e341c783910022004c00a802f009e012402682410b1a163c2e6826305a2330c05b8d3904ce341205bcced071a0e4413180b7192e099c64d40b787520e341c782d100b2086c05b8d171a261a6468d421b9ab2355c34c8d5c816f086c171811b016e1e6411485b11bbd02de3c587930e521d9c05b813e99870e341c8826319ba33046688cc9192a330c669840305c6))) (q (q (ReplayFast.packedGroup 6 0x1e5a7b5c3fd1ed52006400856887bb1fa401883dca66f1c4c99b535d806638126a2cd4510f94d6e1a98260a6b308249a1535787aa13629aac17f039206d29a9c12505994d462a480cea2b7456c3e087e6a69f1c7491887e690cf219c03f534d8a8a1b529a5c6b322594d260a8802301914d1e09584b6a68b0534184534389f235866b08568a68308dc193533f846e475299ec6810d4d4cee01b933a8827104c0318ccaa67701fc99cc899103d45468a88568a66f1a0432286a7111a21ca99ac84f10ea1912754cea9089a3a92999d3331f0e115472e533388b611347305331889e3ad2997c01b0139436685e90d9089e3bb2996c35f03360342995c0570e7e36ac03f52ff80c60fc266dccdb077d04562d2811499c713d46714cc185ca3302333c62b0ccd0ea617683a8a4ff171c97f526da4fe49b2480c1fd120148be103922ea2c314ac8b052a5821a4a9263ac4f118e9377601f8ddc9aaf00f46ab4d37807a34da502c389140948ee073923aa3f706548fd51af8a9246ba994c205244538b60b38e2ca64f0dcc8db41a38086068a8e2c54123891f9e38e87e6914703b445147af8e461eba992c04d08d6467297ec5af25f94c8e28c8444a40b010c902528d8d1a4a32990c5c70b921c3a986c5b726194c7e2db86a4a63b1a0418c531b8ace4a5c248531985da0bc470753098b2216242f5530180d60fba300c601088d4bfe2fc85b50b3d4b8e2e783f0a583019c0f94e2d847a0c9a36fc6df1c5a49fc20190ae9c5b49b471746df8dbe49b471646dfa4fe427208dc11b0dbd3c3678682e305f240ba786cf3105ca3c3293fc40907fa431a936ce3f07f638d2935d237059d4956100817e920314ac2b248ff91fe24042cf524f83f6081410089fe9bc313c46f0524b9082209a8f7c62901ba1f8c3f0875f100621d48f78102a46b18d42cf522f81b64a9c8b9522783fa1c7493547cb8e3a1f2a912c0dd0c5212428e4c0a904c1471e37b86ff0da9468635e82bd06f60d740f08320a2c3064c86ac1fd037537a60fd92269bc31c549094c758e2a080c92592ce96d315642ab852f0a5631d25b3c5550ab2155c5ae8b670a522da2375c5130dd61ce26efc17702ea328a36fc03f0dbe08a26eec2ed0451376e38a92c28953141425480b69b5f008c00a80c899ef15642ad8cf69a5315642ad8d2922be366a675c03f19d5348625b84c68e8315642ad8d208c2f1d0430b4d4f8136062a08ac043080a0452690cd4f22be3482691c5590ab6359c8af8d229b57136c3a34da38152097a28bc5ff0a2d1ff63a887fc99f300d402b92e2955f2abc67c8ab2955f13c427e8aae9b4316e402693089b3f183423d4d9d82f24b7a6cbc02302a1364e25091229a7f099c69f4d91824a0542683c5ff04c133de67b915f1a0d361e104871d073a1f048ad4d85a4fe123a6bfcdc51afe1a646dc4d7f9b8a37643508d7a9afb15642ab8cfa9aef04941674d7588de11021edc05b0b8a0f6a398c39b0e61359610187150aca35868a886a69abb080c6adc17f0ede21342b44003889a17bc413839b10121fbc2168003078535662ac855b1ab12f965f38b210a562f926acc06308220fba6abc44f0e8535362ab855b1a9702c430484469a93006c0644d4581c203943944d438ab2155c67a4d39869a0dfa69bc4590e8504f609e91610cf534c61928327058234b611f859e9a4f07b40ef80970315346e07392349a3334442b34d179a020e72688d1870c99342635992cd252534160e185689a0346843f04cfb824e12da67cc4f717e933d61da90d499d70be4114443f8aae156c2fe843e99cb018c1f74ce38cfe055c38b833d073a1f7c3b78831111a060426c84030d4d3386363819f06bd337e03691c899bb0dec89e4cdba4da177a2bfc1d7238d08ce02d8232816f028422980b6895315fc2544ccb8b960fc2662c34d226920ae41587be99770d341304c958d761472649c5ff0c451eb614587ac96e71824222473f8b7e015c119422d814217bc11642b78d7a1b5a116c4550855087e22d83be83531a3496041a3807600d46f4409f9a161cdc6628cdb060e0adc65d809f192a352204fc5b300860e9c017838d07020e441c5821f19ea3614649811b04521e2c3c987950ece04fc0d881a903461cfc6ed8313013e2efc5b9822d01be15143c08bc710aa0d0e38e8566813f1cfc1a1809f1a85087e33285b30086087a65dccbb1995336e39b83052601333e2d9804304510ade15b8ce505f23572662cd0b0e6e00bc6a58ceb198a0c346b04cc5807e0b8c08d8d93198316c4332822905721ee43c54cbd83f6495215bc2e505c633d2116c5b300860e9c10e822d245d098e08f866b0951027e017821d071a0e441c582b706ce2dd4117822d0f121ca42f6809f04c532ee1328273198a4c0c66f4cb382ea020264ac265260a34b2608c7e511252ed6100839c97671c5c1ce473f871a0e3c1c58bb3176a0d9c58c457d8afa0ae239bcd0b0e6e16cc2d88d928e6f1cfc6c48c110e6e33846c4873f18221cdc660931119b6010c65d473799da010c64a82f904521e4c3f88cb30e6d32560218c9504521e4c3f88743196711240674c9585da35e2608c73f19da00bc6b480f91b12010c65a82ed04521e4c3c8874f10da304464a8cb3005e010c07c82ed04521e4c3a78c11021a32f2661c01500460342659d311021a) (ReplayFast.packedGroup 6 0x292a9acc71726b1517e0eb8570a6ab07dc09c9354a8bb07eca2e4d218a7a3482a2ec37118214cc6382933124692ea627e84f71751049e09384c0a8b7005c01280caa8b30cec5e5545783b20c9aa1bce3b286e415aa2aca8706662a0aa29c19121a92ade5628333156d5146a04833311d9513e887870d0e161c14194944f03e54e26386870b02524e229bcc19b26f12006400840c93a713f427f89d2a89f089c0969106a7f70ec49fd544d8a563102a25c6ff0dee14fc36c4afda8962bf4581544b89fa13dc6444afd89e22bf29fdc3b327f651260768496a88f1c5438b8c5498231c5c608544581d601baa21cac306662b72983c33d260d4da638b936880d301a468254419c76431420190e2a87f30ec19e8ae896df14bc2948b6ea87b08240fe8203150d433671692c6a0f343347224e2999ea1312712ce29080a102c7124e29a0f2101c714543b9c7642ac1fe90c4a87338ec855840921c550de0b98f28a86b4a3457153ed8b6e4fb29bbd37717ad50ce62a820315b950c62e783eca82b160ca0a542f803e006c008823d221e01baa16c6ff0dee1b5aa06c70509da50341da9234a8570cf45734afba78a2bc2571cae315f54f5e9ef93d692d325a419c833d11d125a64b4833b11e550a656d81f71699509e19e833915515096a12942709e2273aa13c4f928492e6e27c84f1173550964f884f513a9508e27c84f1186950862da93eca82b161431f53fb8b224fea682c70d0dfe1c2c37b9414903726ac490837112d512461ea84911036205c41888491a0a4d5aa0fc70d0e16507605380a503e5506e02680c8869f04b41a782c8a72b19fc1ea939509b15066301825ea82f02bc0f954158baa0902634c4f909e231a2a09c09b2809056627881590e59504615e8cdd03c20c929dbc3b5075e13028cfd3b7233d4dae260812702a14d2e008801b01a126de1128227136e4dac4c846b18a7a147225ac4b50a391ab600d83f08b0315349a5890085131a041c480e7140a1ed4448885f05124cf435186ad0d6208bc2d18580a25b44b42b4472d8a56064c39653c1a7821592a07c60304b922560fe8191273622541a3540d895a13b29ddc12f18194cae10193bb109a223427e871502aa344c995812ea81714bc432540991e60cd44c0540790061f8a94bc3d50ad24a5c8fb5405829a0622a01c09502be44e29f7c1fb06e20e628adc33922b547ee2a991fb0d664fba891c19b04bd0f5e1eb9122a803152436a53ff895a13a29fec1e10d3d4fee2cb863ea7f307841b053f7896210c428e53f5809605429f9c223044e0c8a9f8c6ff0dee1b6436b854927d54fbe41c8860a7db171c2f553eb8bf2188a998c3df27a948d631c92348a1f143c2475085a10a4cc483d53e98032009c06853e3846e4f8a9f3c6ff0e0a12b433b53e58bba4a1a9f1c2c106454f8627484e502d20fc29efc3b507621392995d32b26794f7611383b50cea167a9edc2c106494a1e199933c8d071a0c0ac86ff0e0a20c43e29286a7b30bdc7d453d7a22213aa943c4d7250e127c1568676a25712b489553d5895a13929e9c20f0ae54d0e0fe8a1e9113150429141c38d024cf415793431112070c3e1931ca7a3058495153cb83fa4f2a86ad0d50ac54f3e56f8a89158e4f0c57253cd81824b0a9e5c563109603043bb9160a79302b412f43fba1c642ac1fd90c4a78f13fc63553c589fe316a9e1c24d018244ba9e0c84b01821ddc8cf53bfa0b6413c1fd9044a77b0d3412e4d098a9e34229ddc4fd27731c542b453b790b6158a9dac2bd0e794ece7fd84091fd94ec60b58328a6574cac6ad4d09870e34228abd1570acd3d767868fa31df20b9c7ae50d590b643529d7c05925f21ff403f53ad9db61a6c76f53378bba4cda9d5c37906fa0b3a119c57504654ea60eb8520a31713f427f8c6e8fb3151426546458e26177427a86450fb2462a9d3c13309914e9615e8cdca7470304297919ea34f055498e519f83fa0db48cf47e78e3a469c3f353a182721db29cfc67f09b14e761018d12a7371c642b453998e3215823b6c1f70eda05fa2c0c5810cf54e362ee938ca72f14ec2915395839e1242689c31b09fa344a970ce091f1210247cf407ba5c201ea9c6c4f927194e4e021874290cf01644338ca8a7230d5c0f9538f8d020cd4353538d8e324cd42b4538b87be18fa9c4c12d03e5456e1b8915aa70f05ac19347d98fb221e29c2c0a91c2903f688980fc84671714119538383b213aa9c0c1d90d294dfe8228e1b07fa413a7f9cfed1fe60ff470a53678802431a71bc12d26cd38ce8668e451c6e0fe471950cda19a428420090b8a19b0ff420390cc837f0d3418241bd837a07040df537d95be0cf4618537b94960cbc51d5379832e441a9bbc33b15b94dd605380c8a6e7012404e4f999f1a39ac2278f98a6e31c549a1536f8a821b529b6cf9b1f12101c704536b833e0d8299dc89901091cfe27e8a168bbf015c99d40098b7e1cfc00485dea6d30804608c39918221a9a9a6c6ff0dee4d329b3c34f059d4cae019932aa6cb13f46ed53498e2a080c27e85689a9300446a44f859f460b6c7ae4f6b9ed23dac7004e0580964d222bac79b0aea1e5a417c82f1f0a38141fc8e069f0b10042038f84a39b13dc8e6534f84124d3a9b1c0a701a14cbe009932e905f382c7c583fd1f251ffe41787fea6c30bf439e535f89ee)) (q (ReplayFast.packedGroup 6 0x462e8328a8715b607f47595123a20e50f47598715231a4eea883cadb18160cd4883511782221bdc34a49c384923414008801b00da034420d86df15a2300c6188b43066a030474d49bf84061b9e38c918c85131c54101854d06f60b4c37f8625172e30344e089c3137e2d3c60f83890d0205540c8824d0b020a2462986e71895441e62a8c0b266e30e2835cc450a5e2d3a832c4fd09fe30e2759cadd271a2b42475c33d066623aa611cd2d219a07840594b8984122db638e85690f824ab2032c06515ff0254a024ae786e60d9459f4ac381324862373d3f7246912d621884b482f71c6c3238069a32a46d2032c2a3290651ec032862105360a9c9fd85f90c1a1894382871700d2026438586e702f60d8c88487e110ea48642ec864715fa4e2c8ed470b9a5a4fcc6988e248dcf01a438b82a3290651ec03282a705361834312817b06c60dec88487db0fc21f3443a870b0bb251843238b3517122b0c600833d26d2064412686e706951c2e15385f901320a6c1e2841b0b9e18fc1f18d05049105ee03282a702f50c1e59f8b6d25722c520bdc62127e101a638b82a3290651ec153860d0c4a01a41ce9109067a0dcc3854069854e508438b82a3290651ec032862105364fec2fc860d0dfe1bdc31287050fbe1f843b7887515fe2b8c8c58c2f06e6152418380690db20dec1248071011204240888c23060a4f9c0bd84fd09f22a649088ae882f72b8c0bd923513a624120bdc1330e0a4b8c27584e502a612f40bd93bf15cd308e9c482fd0cea131257fc7e30f7a0a9ca1087170546520ca3d80650c420a6c9fd85f90e0a308ca0893f304ba30bc69681e103b207a40b18d3102262bfc88382c1016648d42348ce50ad2415c1fd942a9a630314063910e9a5b4fcc6984c2fa7e605ac9c393db1a59308e38b87e30f7a0a8ca41947b0ad2308a034c0691d65308e312860d054e520c151947b060e1f7c4469421053617e49548373207641941bd825d1fbe308c2ee8c2f049a2ec2611cb9f049a308a183c33d06660c1a824d155224644f27b8ced7035e3ca2759c2230ba2341431f806d281938960ec81e902250196153829b0bf2188ca0a85b500ca2ffe1058095222e0924a318183283e052406848a186e64ab208ac71b0c95019615385f90c4616d42dc806500ef0264210406580ca0a8ca41947b05360a9c2fc8623282a03b42da85b90c1a189438280770da6045419e8333060e228457fc32506460764121811291430bf42654115854651ec03b836306f60a9c14d82d31142415c57184c1095604545ff8aff09f24f3c54c4aff95f614b457f4bff89fa4f1429693c6822b41247b8811520d5228638b836322121f8443a86252316415a03bc717054651ec15386ff0dee189438286d90a4e01dc19e833306120c1c09994110e160dcc88487e30efa45640de80c115911c2e5449361151d01de37f86f70db20a6c153941501da162c2c380770612415c4508ae280ef1c5c151947b073a1f8443a86ff0dee1b6429382a705360b4c31280770e16462c1b98bff0222389498e8e5b1d4a04547594bffa7120c02385c7e30efa1ef43ef888d0e2e2ffc2b292a901821c2c13dcc29049a2e9203bc717054651ec1ce87dd0f561f7c3e2876f0dfe1bdc36c8527054e189403b81d7022244dc89e824b055a51fc38583731c4a09ec98ec0c115bf316c27e8ade8e171f743d587e30f7a1f7c44687170aca0dcc13d80c118b6304c9f28c7c80ef0a6c15393fb0e1a1c2c312811300e24de4184830103e604cc1568153263a05ec18340658bf20a9c31185b50b72043421085f9054e188c2da810d00ca0ccc19e810f0546520ca3d829b282a03b42dc85870c1a189418387a90da6132c38686ff0e160bf402580770e7a03449b184c10156148c25b5361a71a2a42183cabb15824e345614065821e17e414d8da3021a0a8ca41947b054e188ca0a80ed0b6a16e42c385830c1a0c1c36980650842415c571936109950196087810d0536132c025824926c601925ffc7170aca4aa46f48bff18464f9461752a98e2e2ccc5ab93e516e10c1e3d48421060d1ea618482490602012c18e941f01a10c1e37f86f70db2149c38b839d0fc221d43f1877d0f7a1f7c3e2876f016a1894a25948122aa0c1c099804b01a2507c0a987a9231637a40db94792551462e325918aa90b2d5c27e8a88a317462c54847a98e2e15940bf8b0315421ea456654818dfe1894156938906be063ca43947fa8fe52049c69484a90f0dcc0dd5485951e469c59954838dee4642a40ca89234e2cbaa3fca91234e2cd2a3ec3b1075e1062a3dd43d040207ec547547989fa13fc61154778262131a9c4d38905a1513e047944ea8eb113c829538b8b9e4e2a896c4f10cfe44b28a8c71509e245446f047c987fa3b020e4c3850d020cbc15786f10f921f5c98e81c9069151ce29f86d4a337081c05d852f233551c62128ecea8df016c11a4eb1817614b4758546da7ae2b8aa35c2f31e61287e10081f7143d51a682d869920bd519e82b90e70d36438a9f7c33927dd4016788900505c63d9aa32c2090ad10196386870b00d2019412040fd81fa159a6b0c7150cfe13c46b05459a8b22b429bdd37b06720cec504537b94760cf45014a37a6f60ce41998a36a8c7057c0345383a7061a52a30c68106663042525c045013917362e6833d066a) (ReplayFast.packedGroup 6 0x47bc88442518c560a1c1288bfea8a318ac3258251050d2ffe3898bfea89718a438985dd0c9a21cc43c88312895513e4238100a56f088c2c9858b256d512e4019394a88f18a49cc53578cfe13d49ab51cfa39e0412a1ec629028150ce1f683f300ce17caa14c6ff0de61972958c73d111e1cba604c713181148c638b82090f7613e491841c186ca093438d862b03820a140e281cb256107063d8886b0f9e1f6c1a581c12369508668d923910061ed28f3c5e10bca20a20a0c71b23ce0e5a09dc141000a04eaa0fd045080a416a2b2c6bd0ac9287e0ff8a1ea7ff1a149ff54158e26511a9cbc6bb272d19463289420a7b71a1c9ed53e38d0e4f8a8d3c335234d4f5634293d4a3ef18b48fb52fd806e4bf23ccc0350f3144ae342912aa70f1a349c34d858aa63612719ce33273550366378c6d0a562d62a04c6d306114fee82e8e9b08b641129f8c26f1fb54f9663e84fd15e54f1674d93b39fb6099c7b649efa766241427b89eea76713f427888fe9d6b395475a52e381ce03049555003a3ca4f1476e82671f4139ee237919c9cb7396c13a826f1e91396e73d82691cb9395672a8e5a9f573eac8018ee89cab09dc13682731ca9396e9718e5b04d239e2971c2752765431e863909d07fe42ba031c06325c5431e1fc8405218d4f3e7cd8ed704ce3fda420c3df25191fb629888410fd93b3e2258ecea78f099c7f34c8f8b66010c64751df815611c40684c1da3be30729e0d3c1277d4f168f28ffca3131c648c4864aa32b465434153c3857a455299ac719266a159a9e0cf4504de39628f2d3c104d247929e0ce6304de3d32249c5a70806016424953bf9eea3a841338fe0a76709bc13b8f469bcb4ecc6f251dfa3be3d3c1378e66a77709bc13a8f4ca76709bc13a8dfe983b400477282671f4d2b9e5738c1ca73346548da4ce38402338a8cad195022933260518cc8a71b16c490853899d5e3dfc1338fe89ef73de42278f7aa6d308441be913aa6c316e49f5533d9f4211347cb533b86fa1b6299bc6650cf51da60058768a1ab07f486a533186e6341268cc7191a314c768228e1b0812416a954d3b31c2949de713908b081241ca6f2cde504d2378a55fc333157d400e1339002a423015c24951df84d2477a3bcc0570b5a124e01a87790451034e24980d2a3f73e347f8826520f54786886818aa30f207c01b933a860f0994849406580ca461c1834df7807e37da8cfc5ad0451307660e8b4ca31738441348e009faf3f5c1348f689f8b016402b8fc4a30f1bfc37b940095ff2bfc5a1836d182d44a6a3d9186a0d70cf45784e338e3234426f4c1fd28a5341638d8d01236d30b67f98e3304d220ba60ec36d18392bfe1b9836516710c1e57f8306972f05348944ad9866a301a2b2c37b06bd0c1ea41918b06f60d8c153829b0546019437f86f70c4a1b5429383070a7e1592562c7191a0915968c3837b06c62e5c2b284fd15a62a5c56c8ac527862a1a2b2c36306f6461c5cb906b0e26159442487cd1a0a2e4c5a28c19188209348f04b9798a230745a68c43172a064c35980c1049a49da183c6f70dfe019436a852705360a8c29f8b970fc61df43ed947b23521f341838c2d0182467a616cde90376064c616519f98f230a495c8ba4a3170194a165187a87a50a2835cc552866511c8354eb59d6a3fac1338f80a2473b74846826b1ff944561b68c1896830dcc1b28b40a20f0cf4a2a4eb3802e00940684d058c264632611c24d1a3530269cd85dd1a212ffe2ee864c972f51ec38b9108957b0ccc19e8ac093f308040fd8a88938724d429589f88f531bfc38286768e17263c4f4893313be26944fb86810a5a47ea341c71b0739191e62684f715b51916199833d15791746a28833d281112d69cc91870c910a2691887ba80cb2bfc03240eb84460922032c7a90c42481c14d82a727f6019415185f90c1a189438280eb282230bc69693f30e1609740ec81e91a6201c4121808f0132513c611843515c60a24a1e8715231a2e5c61d8c4f252e312a144cc55187231343228c4881d71ea4310920705360a9c9fd8065054617e407585c70c7e50844e1828909fa23c4278933115ad0a262fc86210b8e18fc2e885d90c1a1bfc3128289152e2b744788a8715722b141c487150d0249fc0c8824d06da1604323868315b22b5c2a084b485131bdc312854905121c64323887310f222343de8bff12024e3c4bf91d318112ffe9c78b2c8ba30dec82485d1044e48d24e1c5d90c1a189462a8adb1376302c389927f066a191c43987c5111a469c99e82ad09ee4f9c62646838c4a21cc437868310d61f34141830d068d17461bd82c3209103ae3d4829b054e270c04c80eb04910a2637f86f7260e0a2436c40eb8bf21744682863f01d601b420d8469092d270e3d48621240e0a6c15393fb00ca0a8c30686252316441ca1e87151d664634983854905124fc23d4c2a7053617e431194150b6a2ffc2fc82a70c4616d4032829b0546183431287051386504412e87a9222a026430685f90c4616d412e8625222a445e2dc8420a0d731145a7906b2782307a88ad18b222a50f438a918d188a2d3c8358c1f0182467a88acc55172a30e460e85dd049a3fea3d4c9c30bf20a9c31185b50536505437b82130ae2445c88a86d30f51270e2fc82a70c4616d42dc829b00ca0a8c3068625138601c404c91172246)))) (q (q (q (ReplayFast.packedGroup 6 0x247c06589b9017651c203ad48900ea26bc46492d7136627141d789bd0e32260430991be930323241038629135623ce27c8c0880eb271496b89b3119209fc1d783b11b3e01c4a7f807513564c2436f4075937a1c64103862901ba0ebc1d88075115e26d42788569109e1d7443a927d0c9922be1d883b5099b0584273407587ee26f438c82070c520ebc1d883b3076a23cc9a484fd00e601d4424884f231a4a6440b875d10ea18342f7922525aa193405a80a10b7a168424188af099a06a41198d13130122be47989bd115e0e944da8c750a7a26e42518d92a9ff01c4a3e89ab00f24b6c4794d9f938a367c38c920f1379367e46489c525ae26cc31480dd075e0ecca8089bd29fe151c081875f10f2367c325550181ba081c081875d109e45cc29393b6a9ff07e448f54fd8e4245d296bc63d25ad4cce8fa89b8a5af0ec41d980f709391f0638e92d70f82460a909c6330929459e96a91fd1a35198607b86609f3316bc8b34f8185ea3d8216cc19103fa1c542788901109a2124425888d0f9a1ddc3d181b905b20b9c90941bf837e0c227b2d3331f313c8e82f8fa305d2423a78fc161030d3bfe7c7904d05da3c8a778cf1f1f020be484c42df85be0bd478742df85be3bfc1708ef085bf0b7c17b8f64a69f1b34364870e95532aa427f84f915652aa65f084fd155146ae27c8339269d3e1e2e9868d26293aee0c8852f06da03048d548018e32177427c88009cc33aec730803d1f0d3aee01d80431d754c6e101931a8bf317e42fd870ea637039c316931aa7230bbc17490949ee717f47b95323863a4e427b9d32308da132a3f5c1310e5d1cfe22690528d3f150434f46af9f4a1a6c7d442b78e460ada355cc4309e230fa247c73f14f9122e7b986991eed118e22690e488bf16cc3f543d781da52c20dbc4250326203406085110dd21aac357845f036e118c251848f091616ac02080e101ca0f5a92bc19324ad53ee8af8418a9f307f42958566a9ef4f1c7be54f58c2614bc8c453b9840e4ee29d8c68d276153ce1ef94aea9e308342fa41c38bba070aa77c6c506c153b60bc8642a62f015c98b45d78bae1cf4120451b8c0a146c222501d8162182412f47fd8ffa190a790c58f0b0e17aa785c2e505ea0be47854f0f9e1e0b8c179901c9e1f3c8416e8f0e9a9f083c0af8d4ea39f08141b980b9239d46ce8d980fea9d70d9c8db54e986624652a73c0c92005495e0fe852b223a495c28954e588e64c32905c7e3100618a406e920b01ba1f8c3f0875f10ea0404a4580b50c1a120291ec5592479538e0608cbc868f06441a3532389964c8c26344b3833212cc28f548389c60fd224cd48309315386309811481ff03fc0e281048a1b1c4c3ef87e1111a21d428686a6838713e438c81c2a9bf07841ae54dd81ba4baa28ac56724ae14520acc71502b1536e35e9120a4931c64924541784b602b4a0b44fb89f615a2688c62b0e323444a4354d98e324904a43520983f24822a69d4d31dbd23ee4d789ad005923e647d88f90059535e1219386a9ab0ce419e8aaa8cd7047c33554d3a166116c87854d18bfa1112a3ace9b28ea4112a40c47d29021212a67c5930b1617aaa66c2771cb1532e87290cf08aa3b5aa64c58d0b0a17aaa3cc22528f10afe15f83209fe3026c0c44e5b9cb63fc47c682671d85531e1008205142953162ac855b081e52eaa61cd7d0981459e6ab916719551cce2d88732a983521c3e08682a97f036c92154bd872218ec38751ab83fa46aaa5dc5cb07d94a1629d856a8d631504942419d833a1ac2a5cc2130ad952de218847aa96b02d423e54b3841a0e8a1f4c63907d2126a44dc6f70dea226a358c199005910de21b86b0a9131c84a4443e187c218e424d44ed892a125c38281e909d9517e2e584eca3eb067c8fa53978e4214eca2f93968d7f1afc361859ea96318cc2f94d378b5e34daa57c0ed093545ee2d7917a8ca71724342859e8bef194c387442f8aa6153c05185f7085d52b6213925f0a011cee39d842ea957012c8ef524b815647b2214c5530a9e10a28bdc3c122f61296331854f0aa2129241ac54f0aa2198c280924b094914062a7854d0a610f0e2a785510cc60f0c8bd84a487b3140402c883500620f62a54c0a5015617ca213c5530a9e17bc2134429814210a292fc1d1107d44e623b80ce913b1c9444e466b8cd60ae2043c087227110b62f7842c89b34e6c92f84d88fcf08243f354a78a760852a52c4ff271d2dce0588b72a94701b4a5150fda1fa0902a51c5d707e1528634484eaa53f0d5494f549fa46e0b2a338c6710cda1c3aa4ec5b907a1526e0fb81f914194fde35f93f6a9331af41b0549783f24a028c1c20506ca44226b9c0e7230535c66b98d7103e50a2638e8288a92b1bb435354938b6a17aa144c209051152461ce81cf0fbe1dbc950548f87a64aeaa46c5ff2391522e314864a908f081442354898a8a15aa44dc3df113607a424d4847908e040a9cfc15709ee4e7aa31c2ab01ee18f4a318690a54307fc95054878e324b42808c3df25751436376864c89af0cf43dd40858c5a0e242a787df0fc61f6c4188a0510ba143426b4083a02241a41728f6e800302140008082a90317f4223547f8ba61c3aa3dd3210bd5512e27a944aa8f3088c14b5463a26a0a5aa30c20527310fbe03383eea8ab18ac5ff5453840a44228f7c2050e36) (ReplayFast.packedGroup 6 0x16442a2854913e250944ed84fd1cca23fa0dcc31903720e6449547c38a9224921ccc1b9073117461d883b3076a435c26790c0837315142e881b91d021344060894689a313443e1844f133d3a06278854913bd174618c859b0b12165c2c88545284a27c427e871511fe17444f88e659cca1f1c46a4e658a7e27b40c9852701762194099914a928f009c2cb83b5128e133c732837304ca01d412f8e80928f009c2cb83b11cbe09941b989471cf92ece85284cf2135267e1d783b1076a41d426790708f8f025ca3e47c387620ed475384cf1d5913461d883b3076a41fc2679082863306e41d883b5035222bc9ef86f509ce076479a899f09fa238c45784fd07620ed427381e907664f7c382849d11fa078437e8525120619f40a983dd06321f0c3ed87c703fa064c50284d111cd267e0dc86eb27be19f41d883b5035222bc37a84e703b23cd40a983dd06321f0c3ed87c703d20ecc382849d03c21bf4292890713ee27a449981f70326134450289588dd74f7c37a83b1076a4e0427344d1976601d21eec3b1076a22bc0d488ed09fa15144c741b9875e0ed426882d3037222bc37584c68373452c0dc892b073313c42a2893283731344010859103720e4c03a83990482166c169802b059a0ebc1d883b3076a267c34e8fb9200e3a248059009201e3d5c02d85c507f23d8426783dc933f166c169802b059a4064746832f13150e661698019005605442cd87a527560e62368cf771fc6099c75143998486454a0dcc2d3003200ac0a8813306c6149c06583390e2e07ec1cc87e30efa06e427886d083730ecc1da91590372267c8fa89ec8da30d8c29386d122ea14fc49989f7037307ec0c981b89d1b0ec41da9031099e40aa375c02b003205422e8c54913b513468a5852709a21bac2e885970b2205342c4859b11fe13f42a289f08ba3452c29384d10dd6053417e8e8d07620ed40d483b31d923d7c2e890191d123e648054ec987620ed40d483af200e17461be85d09d1b0ebc74683f920453a3676483b1075e407c7ad8e8d0b66113c9024ec9875e0ec41d9902107f240a2375c02b00320544457897089a30d8c2cd802b00320ecc1da902505fa364448982cf23ea25d427a90b503261544099896b28fa025c45e81f91c8e06e43ba86eb0e72134476450b587060e24853c07512713b261d883b501723b22375c8370aa2133c26a86eaa04b13d481283b11ebe133c804869d20553d7e1da845f1ebd40961d783b1076a4094267901ea13f02e465e5077a0ee09c41328e82a0ef399c1358f4ea08f11e4068502784ea3dfa6abc1d10fd2355a7f7c14d098d3d862d98d569e7f091c0a04f3587461742723c0dd1c8e25bc96b893885e70bd41798f349c8f036c07388bd128625ba4a3c07504bd232e03a894682830ebc1d8943b02820b4c465845f1f3538c63af9328932b0af419183210dfa537a465c3af0282411c1da83af216a0ecc853947d004e165c71880750196251c15282a304be275c4658fef049a46fc4ca850506ee449483b89d504d648ba718c3af1f160cf41d78e310762427c02c92e521750506a3e83af12d605047c58f3f1c8e411a79fc3af12d6166c01582cd204e0b9485d4141a8fa25ac2cd802b02824a644c182cd1ec23dbc195830d00ea440479f5299a8fa05044b58f6f1c8f0ce4a3e807501960a9415192a711953876723902c828351f44b58141053a0a9415389470196232c1b792991c3a18b44d789cca5330a9406582a71196081419c83949c3b036c06587e30fb61d7c435828504ce4ca20a0d47d12d6275c70e92d700ea0a6c4e6836f11960ce4a6e862904ea050270ed47d13ae387494c896b0b66251c31592a711960a8ca0180cb11ee0dbc1008337072a1f6c435833f00ae014c14352a7a8fa251c4eb80f905561e9447b81ff29b244644ea52998b3600ac166902d12d6391e17282d720d138767058e1d28fa25ac1778e4698130bbc22f49bda67202024dcc5c528dd26ce37e86d6932702e4911491f8546032a40cc38901ce1cb22a0c62b1589032ea4489bd019600ac0108027075e00641d989431366206447d8541123e07f44c945418042006401580270196250c40c88fb0a8226e4a4489bd0a56247a4c9d4ff1e1d15062a08c0892870ec41d99448903320644dc88398a7e302240cd489136626f403a89430a52109491d8819102e20e4424891f101a1b84a7c40cb80ea0aac01080190056009c06588fb1193187c94c40cba5b2032c4de88c9040e01d44a183b3076a02f491191670eb2093440b899324764cca065c545089230244dc89af254e26cc06589bca8e3081c08052d9935e26ca953c3b3135e4b644d95213840e4a9c2b34ca58c5646224e2c207231126be1d883b3242501d603a829f00ea27144d789b91812150465249af935e247ca3889bd0a5607f496b89b300ea53fc65289c585422712652c9af0b12165c65254ff8c1a187c4e28629231151c69308074935f009c1d7801907664a644d780d1100d4a661d783b31e1f152423d4f0b9e163c3a93ec3b1076a15442a988fd099a27828dfc3b3076a26548fa89d09b3f45f48b04d93931e06a44f848e191c2232c2ee88dd09f2438a689c7130e2a27f203ac29900e930261d983b5192926d631486e680eb0a7403a49ab909e1d7496a4981819211f2065c9af1192009c00c83b3272e)) (q (ReplayFast.packedGroup 6 0x21441c852707aa06dc24687c309431cb405e80752446243a246c20701c202e48ad8375244601d46ed8954836f081c070896d12ea244c05e81b72446429a1eac0e10e2a4b4442a87e50f5e053406587c10f760ccc956836306e60c0c48d82bd122d0ee638a813d010a20e407088d90772149c2a488b7119e06dc73080cb0f5e22f21dcc13d1072236404280e102fa22f445b852b05b2456c46280cb074b0834288417d875e0ed40a684c8827b02143e394fd074a27541d28839010a53f44fb816f075e0ec41d983b5123e12344bc814d00ca13240be854913d2277c1ea8425217e430c792909b0942128c02083b90279123619c867f01c20ebc1d8893328ba176404a86de874b0214385848d0b020e94489872d81c21c54a3288550fca082419c839c874b038438a946510aa1f9441c83a527de25d21d2c0e10e2a51944248817109a20c4295915b0e5a24e496b896f272a0e9431484251cc91cb6104871501c20ec4473883b12de228c479897a8b031c54042820b0cfe20e407080750196144439687d912ea244c4b0893911ce16023ecc72d0e2a19fc2a887d9125e246c48781950d660da4126834b0f9e2184312862d02fa24a23ecc71501c207f43ec82d912aa20ec4a189e485b30dac29582d88fb307f4070893f1076250c4cd451186f244ea246c70b0e2a1f1c41c80e1004e0ebc4b589d112420dd473092c3139202d42a4894329010e964248817109a20c49ab83d5039e12320dbc373279505f61d883b30371021641c80e100560084013801907620ecc6c9808511d2240c47181930a22205c41b8783120e1c5429581fd02fa212c3bb88110fb2019443288f9036e06e447e41b791520e940db4865875e0ecc1da8549099204cca5a88648fb3238c45980b91166038441c890311c605f4427875d03fa376c911837309dd144641c890301c20ebc1da884902fa1444483417d8e2a2402042c839010a055c3c1817d13ed1e0e1d783b50a231514260417f92661bac46e81930a221ce2042c8ad02fe02143b787df0f061f6448f871717691e0e6c287830e2e0cf41ce478382ae15444b44085915a05fc0ab8551010a1e0c4b4c07501960df4892837d1b0a009c2cb89330dd623744ac81930a221e143d9913b054a097c0eb89fd0aca447c12689a48f07361407083af076a0e0c19e92550266132429385450a9224cc46e89df032614443c1877706e64b9a042c0e1115a05fc0ab867f0b12165c1d783b3076a1f6448f87170402495409984c90a8a152449989df128627a42128085054227f49f486230182184c769408581c22564042839c915b055c0be47d9867a4da4065417d840603841d783b50282452c26080710266149c0be91710ac51cb61c28389127d05fe0ab8d93107203840158019216a0544489817f12ea22f43ec89790e2a391c396417f9b26006401581511226055c0fb87d912f231d438a88ad216a03841d2894312de25a40bf8d5b22a2358409b81350a7e198c2d189750cf635143964969854625a23ecc3af0fb139964b688c912f5356e0ab80e1075e0ed438a8203274e356a730c3752799364e169802b003205448a5417f81c20ebc1da820302fe1dbc264884d0a4e158a6c2c1f703fe22da5d9c20729b1239e1d8862b0c5a25ec451896e91970904124483d8b12164415285ea907718b494b482d866648c240ec20926b23584340898a85530aa4065481b87620ed433f86811b251e061c183891195144606e80db0a211dfe03881408e630d641ad81d70de60e8a277c07511cd13469d5913a81c303849db43dda49221e218cc09908310386070854927d106e6076849c81c303841ee83190da6151427783b5075e131c07084f7120e05344bc893307ba06e426882dd05c20304736470b875e0ed47f744ef81c20f7418c83af076a13cc277870b11ee1b4c36684c709a252cc0a6881a8e170f7407083190b12165c2248623075e0ec420b80e107ba195c18c46eb87060e2403a89588ba31c6c32645738c5218ac288c9e925ae25621eec5490a8a038427889de86330ebc1d883b507ba0c6428884550ae63afa1eec3b1076a0f742e8844f1dc2133c7664573899e3ae2288c3af07620ecc1da8bb28633116c226831887bb0ebc1d883b5216e133c850431987620ecc1da8ec7099e3b42072c5e9082d038618c80e101c90886314933481cb1514457802b0042009c00c80e50a9223e2072c54909fa277a070c3b106324f7c38283b3076a139c0f4849d03c21bf429283dd070e054c45781a90372149c07282211a26399439881f708920ecc1da8525055a0e941d784fd13ee27a44fe8193084a18a473080e10e1620f41ae8cdd0efe0d8c94e897884431bac18c40e587620c649ef83b509ce076437a869503720c642b983b127be1c141d983b509ce07a424e81e10dfa14941ee838702a622bc293873102a60ebc1d984fd13ee27a42128e610326153c0fb8387074a038441d883d103a1e0491c80dd12b20a8446e40e18326088440685110dd2047c9788d85105a0384072800e8e6308841d283af0766241c48188fd24fa1c540fe8193084a53e47308849106e1ce428880e101ca047c39892f08ae715cc732c8af11c613f4499457387620ed427381d90ae5267e04d947c928f1ddc3ee92ac8633151418c871513e10e6613a8f7a863324ac2cd85890b2e) (ReplayFast.packedGroup 6 0x93e08a894909420ee44a0824f12ae46a4297890c849f04544a482a7117202f41d7827d1156089c10c8223044a1c9425186d31cc639fc7478e731dbe15c432b85b10cca0b940eb8edb0cf652642df887d127a093c42b44a389da0ebe08a82a728b5045628783b9075e04544a284a31172481c27c8956894703e415543af87720ebc4ab92070a1e0aaa1d7c3af09420ee45b68940822b0ebc25083b9128204549078b6d12ad045608a920f12ad045608a84fd11c9045628783b9128224344ad93270fc221d425184ed0c1a04544a691c30555143e25182250c3e400a08ac629022913b611290028947005c01280c909420ee44a0920712ae251c00b80250192481c4ab890d016a0ebc13e84a10772089c8b0895302fe24f41bf8191091b06d41dac13306090ebe1dc894103f6243213ec4a10772250401280170946183448681fb09da02d40648eb3208e477c90383af12ae254c1da92ad0d7612343ef87e30fba222428e888d0efa1eac0c784ab04fa06d44a782f91bc10ebe1138599240e255c82483b91282243429583ae8a170a9c31144ed89420894a7b84ec89df18a4104939889db128475544c9a78e3aaa251c4a11efa128425182692119128e1128fe709430ee44a0836506de24f41d88936891b0ee419c894087af14bc8d443b9894224ec2468227004a088c00b82a311720ee448680c907ab02e47388e97061a3a2a1dcc4a112760f5c47283b9065a0df449b43b98546128449d83b9127a089c1be8937055e0f547ab44a187ae239411382232762253c0ab848d077224f40148225002e0c8c19086f503b213dc1d1837d121a054449b819102720cec77993a104ce3c0a1eac3d5044e009411280171fa603241338e94891b0ee449e836d12190f564868227091a0f5449b448d87ae2394014801705a60cec09c8151044e3c241728ef287af0ee449e8227004a088c11280170f5e24dc8a9893b065e0abc7ab8fcd04ce3a2415180c887ab0df418043c1844e053418243b9844e08941bc873082ff067c0bf43b5926e0ece11383008763089c112837b22a90ebe49e890d06ce481c8d48956856318dc14b42a182664b2a0a0c629028106dea1d82a1036e0fe471a42a98cae201a150ce2f036f1004203909c83533aac84481af1e3506060fe81fb03f229720bfc227044a1b1c1b0417d83f607e446341418e36345a09ec5af078104be7b7906704d23f7a072c24d055e3f32070c2072451032e8c58e20813b1bfc36c4085806e26f203ac379055500ae37e86d8804f064c296837329c5008686c8ed5215211547624019840e4ee405e92588013038400480190136050200cc009115e1e0c09e808501c2273c00c88d5040e4ee4427875d004248c419c83d512e1008603a8951132624aa00cc019010a1e0c09e8009115e20e44f6871501c2082c04a85f502660534495897103fa064c295915722b60d8c89d80ca803302143c1813d001222bc4e7898b0042009c0158095003100ae4f080e111aa081c8d193b8804f038496b882d12a2032c15289f3054617740c0402180e200660428009115e262c4e78783027a0ebc1d886df0bb220f40658333103900260db83b1075e03940db88c9076205fc1d983b509da06a43c1813d107200242ec82a70e2a03840158021004e006404e82a1109a21244468817025e05f448188ed11fa23e4943923b09dd05f61d994a5131a23044c3898500f205f2097c0e111ee4e3c4c140098f060ec40bf83b3076a13b40db88c90c8206a409e87151072038401083af00320a9c04e82a10dbe213442488f713a2260c4e689c9111a205c19a8681273a4e3c097923b0d46168c00441b787620ed40bf81a90f0604f40428839076606dc98484ed055203e438a883901c20ac49a48561120614ac47142b181c20ebc1d883fb1092205c426888d0e2a038447b8983139a055419a938f025e3574019932b275e47da154c7150a9a00841d780190762027415088e10dbe212410388f713ae27443c08983139a205c0aa86810c52037439c850f10b90a860709349277222ca0dbc3b1075e105c0708f3e8303344446a417f810a05fc4f98783027a165c2c885890b3623fc101818113b603842c48597075e0ecc85590cf0c46118a0c0c0e1075e0ecc2a4847b0c1a06044da89e0830303841d883b325ae51244a88bb311a905fe042883913da03841d988c9135e276c0db89e082fb109471c413d810a03841d883b5103627c40d488af131e241c19a813d02fe344c4fe893302fa1dc444886a70bba275404c814082fb22bc48381f707620ed40d4898f02aa03840be417f82fe0804154417f87660f5c4f4833502aa20e44fb854f0dd605fc150895901ce1ce40c9893282ff03840bf413d915e241c1d883b50352263c19a8155107227dc07088dd03fe04f40bfc76b02fb1dfc0c0413d8a9e05fa042c83901c20ecc04294fd027a27dc0be88c9135e277c4f481b7884a433a0bec08529fa04f44fe85731a261bac41c89f70cfe15441d983b5133e275498485dd21a6437428582b0827b04f401383af00320ecc0be8549130105f6070871507724b4442a87e5109e1d740428839036e05f424682070172488c25088a100e91286070894b127239844aa448d810a06dc0be80e10e2a0ee4968884f0eba081c48984a1124906de070871507724b44427875d040e))) (q (q (ReplayFast.packedGroup 6 0x26644c886e31341240603592c091ff1c648dc48fd8962130247cc0b923d523de391933a8dc7037410280bd243a109408086e3247e1d6242ac6290c264e6226bc8550fca135a476cf8305ce3d62474c0f50059239e1b991a891cb152430a48a1a4f62282471c4ab254614fc9fe4515832607f428a48e189ca4a3434282cc8a1702ac026846b019a16e42fe850a91bb07f4a7a48d98a6e15c40ec92a2914b07fc03c88a517fd15d62ba89b891ab00cc65945cf8b9e51fa35fc245052d002600486be8ca70024329419d80120672467c00923cd232600491f8918b00248f048c1801234c245ec0091a5922e60048c2e916f00249bc48b3801250ba457c009219922b600492349157002493f40e9801203a2454c009258d1e9e00487a69147002489948a18012474a44bc009227d18c60048630910f00244434829801220a2448c009221d2226004910c90e30024888402d801200b22cfc0090b3d21962ce858b0b32164c4f74771844e088c3b8897e90c310c41ea485789e22e2241ec52b244d20ee11293c08ba318ac2e842df86c60b7a27dc20309f5175e03685d690731aeca39482d8412530240ec5a70689206e38e94649023174ca41480d8d7622223ecc5a71bb9021e0ae80868f8f0824a6342bf82c60afa3e1c479019d1f061bd93c28f0714f49fb478181524a7a3bfc00904fe04148ae472d9a42132a07ec20701f91a8e27a93948b2f0e4c88344ed820a09344af441d832a49d21eac0ed0be50ece05e861321f1038638c80e086cf0ecc113822522aa0d9c48c8105049a1cb21b3c3d5044e08948aa810504fe009400b8597083a0d9c46180c91d6a09341558e790c3e1a8a20ec41d240e3acc2cb8227044a45542c585990efe2644276850b1d691dfe1128e55020a162c2cc824d06da142c7f5459787260a8c1ea8227044a45540828025002e165c46143d5883a44943bf80f9083a089c1129155004a005c3c183d501921e0475a861f132e151475847818f861e021eac7810efe03e401280170f8203243ec8227044a455411183d512f91f0e07c8025002e03243ec47c18f021dfc0fc80f9083a089c1129155020a00941118017276203243e187c70f82154469a824d13391f1e3e387d983f2041406d82250172395495547c78e42089c11291551342267429d8157228223ba3e1c721044e08948aa8191250a26823e0c10501b60e2439c87db0f771c5ca294783820a03e4363478181f2089c11291551322041401280170b2f032412685968eff0db4113822522aa1dfc27689908eff449420e4771a2a623c23b5d2ad10e20a1a398c99103222472385c52b1019107620e8105004a005c12683b30e62099c134870b01923aaa385c2a7044e08948aa8919020a089c1129155134e18ac385473187663df2385c2a323d226421d9c227044a45541d946c784fe0aaa20ec227044a455420e89a30e161b1c4c8470b844e08948aa8105004a005c15180c91186395437582a5134d107620e822506da3f9a20ec70b044e08948aa872d06ca10749b4891c8e5b08947a382271f9e3f5416b830112211c2e113822522aa04140128017019239543638597126222d437589350e160ece1d9841c8e17089475a8e790c3e02f449146eb8c561c64923911e8b2f089c112836d1f9e39e405c88c70b2e22fc15783b311751b1e113822522aa13b47f346a3818223322dfc2a71381166e392920c8b2f089c111832306421bd40ec83a28a1f089c11191528a1b246405c88c28947083489d441d883a0da41ba8918883b257c1b6891086b31c64314918125a90d061e2848284fb17641244115878a1072082c597022a041414d8299118e0a7446f827d118605fc1ac88d706c646a429588b484fb093c468862904120094112801706ca0d049cc4105820a03e42cb8115049e00941128017053a0a644e089b104fa0d0606491e484fb03743148719040e192c926918d10f202f43af8803135a040c912807108020f4c8ed89a8820b165c08a827d0682128c103871d049e46a49568b6d0b7e1f8443a87e30ebe089428780d528f218949cc864d0c2647942ec89d9016a0414038850c8a1f081c38e91a9255a2db42df87e110ea1f8c3af822525d6040c90e80b500e227648f286490bb2143620592191395128e08a83930a190d061a083930d460a7425180dd0e3a47ac05c893484fb165c08a859b04fa0d8c1ac829d134d09f608a85970b3646a414e827d134e05fc28746a3849e0a744f5459b8e3a081c127859b23524ab42df899902fe278c29589268b7f1f8443a87e310061d7c293862929ba47bca23920b112e4894326845d00e20f4c2ec841f138d166e127836306b22664112859b249a09b41398f4c8b37089413582711e99165e13e8115049e279c14e89fb05320a6c4dd88db0b2e0d8c1b283591345165e1028629044a53749dd93988b2343ac7ce82691ff11626a4c837e8b030f1420b4367918e230c1b388b48ae718a48ca4561896e1312287c9c313f514361b1835909da24741b6899089db0d941b9891887730814341427d822a09f4111822507721bdc14b81db2379128e4e08365134d12862ee850c8773483413e4359844e08941ac835b03c61bfca3c43af83d20a5a13ec11505360454a2d829d04f9093e07b863d28f1045612781151d65093e08a824f04fb16642c5862309d9) (ReplayFast.packedGroup 6 0x234c0a9855103a900a603a810507120d9c11380250446089400b80db005205fc4b2837909da257c48880c9032207e405c817d1cea331c0ea8e7702a60c3c190895c82ff1c5c1c9836706c6089c11294530fc61df4488837f017205fca4c8973031e075c8b0909f242e25da014c10501b600a41b38363004a005c1be83b101920c441898919049a1c5ca2987db10d61f3414292b90dd224b490d818f238a4874491431386ce0df41d88025002e0324188834b06261f8a1a5c36706c61eea189c0b91c620412188c311020a036c1c4822704460894398891d132202e4126817d198e39d473781d50626054c190897e862308140fc891c83770c3c1898fb282fb0414126836706c61ed43ea80e5850a1ba490d40a383aa0c447e6407580ea028c152833b065e0ce43b840a380ea0b4c014836706c6089c0128599044a0a941bf817f0d7a1c7ca4c818f03c6028c36a852701ca22d4463817d072a1f8c3be81bb0182152446640e5804a089400b80c906960394169836700ea0a941bf86bd0e3e1664012802902fe0894113949903c6028c36a80bd0a92248a1a5c0b9004a089400b80c901cb039436840a38c66187c05143299cb23a8c1728e8881cb039472c43178d764dba18acf4304de3d8a041c26f1f5d01d603a8105044e0894041832f06760c5c17782db1e86093418a83291cae02e448a4329844e088c112832322a60c8437e93f911dd0c5e041831706760ce4197877106ce04141138223049a0de44be915311dd0c5e11382251fa60b5c7aa4315804a005c0644083804a089400b808301921b42041c10506ce09fc1558083049a009400b80e5019239641bc850c81cb020c1138025002e099c17280c91d11020e11382251f9a3d141728fe280eb0d9c1b181050712089c111822511be18ac389808311ae153c03a88bf06460c8433e86fd03c20d8446186b3032a4b3490d40758106235c46f8713020a18ac1b3836304fe1a0468480751185020e0bf88c3044e088c07288b1062a0cec45f93b111a613dc04140e5820a089c111822522a622fc19780e4862b0abc0828227044a22c4196824d1f990aee41c86f511c5070e19781c2856702e46f441f580e206220d3c1db0d29028e22285f280530d9c1b18105005218ac1a581f501b6069c051946125d64ab43ed886b04de447a0d3c2070e321eda051c02903ea0acc8d2922501460d2c0fa820700521c642a68105044a2ecc92085670a0e14240d380b523ca0f4c082862b0712089c11186670c9648cc43c867d09a628140a98317065213ac4c441a7840e041406d87190a9a18ac1c492d524861d6492284d510d6217414383170ae9028e0fa8029056646941a58207020a1c640d387b510f2447c97680a305764c4c4059241108614d42b342bb88a2115491740a3820a036c31587b5050e489402d911f234a028c38c887925da0eac082862b0e3221e432685a10be21ed4143854d0712089c0128219002e2374137826901920aec72b8669062a217a159c367020a26c41bc8927241226620d3c207020a036c3af8101034e02e449341a7840e036c3af810102061c643de8567290e15341c491a5244a02842298401056613540ea81a70a6a20fc0e8842d26261baa159c0db0c561aa4437886b223e0a1c98982b30f2d1aa631592ed0c9a10b415992f883eb00a41a5871906ce041446881f5118e0de445a88c303fa06441268d1b0f6a1ef44018a05273653e48fb815309aa235c1e988d3088712ac27341f591a20d2c082802906ce0d8c95687db10d6346c0fa824d11850d2e08286a900520d2c1b3836308860de44988919083a529c4964443820a110c01446a9869622d2221c6410d8d0d2e01484430d52234446d88c3032204141b38363049a346c3d8886b0f9e1f6c1a594eb0d66231ca5388d68d5300a422186a9004a005c06481f9020a036c05c81010eb21d6c43587ab223e1b8c12689908dc719041b3858b0b320df427686e30892188c1b38363044e0894309918f1d260b5c9df46e3820a09344d1920f132d1aa608280db06ce0d8c38d88f8888700a40fac64106ce041413f80748053041435480db088607d4014836706c60094112801711f61b8c481891d0e3a4874491861f29cd240e103836706c6041448180b924461d743f092ad13221af44db46e3820a036c1b3836313ce268c49889bb017205fc0fc88f9244627d4388875b03261b8c3bb89dd0d7a06ec30f89078a4e1b52481c20706ce0d8c08280b91b3e488a354c44300520d9c45a88db118605fc46b852b06f20d9c1b191a9118d110e221802906ce0d8c08288b511a2236c0fe8191049a508468d84230f6a1ec43de8803140a1f3c8fb921b0dc21aa435985670ad2235c29384d50a3a12ac46944438052041422189e7126209340fc80b91a3647f49114443820a036c0fa836706c60a944818927088626c2481c36706c6041412691671a3602e443591b1123923ee15281f488871c7447c4215a2fa488a014c02903eb237c49a81f913d60d9c082827f0172488c3ac886b1a36093403a89a68053009411280170192400c012801701921c941b38105044e00a400f8599044a1834365861f0da6110c2b88215272e07d40eb836112062764466892311f6265c07380b92555240e0828903116a234446192e3118d240e1b38363020a089405e8e7f049a)) (q (ReplayFast.packedGroup 6 0x133c25f8cf1023a142425342b597c213c45ee41f18ab2156c07141e783e232dc0f3869d197d07c60f38db902f207c46e881e71a1e0ad4972455f80a236fc2ab855b1ae914260dd84f3904621f465544d588ea4c7a0f8c3f7081610046e284d51b35079e0f881ed0aaa15640ef81e70a1204cc0c1855f07ee13ca2afc1df03da14246518cff03e2079c2af8ddf1ae1157e01a81bb0af2358c2af874d0d6a15f464e8d6e8afb014425c8dbe8abf00d42af86431a4515e60dd85b322d635bc6a18d7b0952351a284cce903da077c0c580511b7e33fc0dd84bf0a12358c2bac3f708bd12a62d784a88ac300d496488990abf00d465c41bb837635b22a5c401062114ee50a84f1142114360089282837706ec68e869d1bb20bbc68a450983e207b42aa855903be079c279cae31ae102fe17e80be89530b9c8b2448d8812117a028c0511afd0eee1158248867f074441184a883770bbc6e8411b861a19aa028c53b0236156c209854b0a1206ec1e283f700a206ec2248d151a0633dc6ce8c9880a314ec2af81bb02360f1427985590ab6457c28680510776104c2a5850907ee123419f8d8f1936329a286c5270ab2155c286455f8ab2156c1a545098a12152e1e9853b8376046c1e28247083114260dd811b078a149c2ac85570a12351c286ccf50981142608d83f703760f146b18d670776156c20985cb2236014427982ad1af60cfc67f44f38376046c1e2889e8697172c1fa4311899e12443fc92f0823735b408d81ed0aaa15640ef8ae3048e062a08dcd15062233cc17685270e021be436a8dd9099616c408d4311862234541a58dd90bd60bbc123858f196e35f401a87331ba510fe2d982ed087d0cb61968c0a89db16cc16b843e8623149c2c385b7062113562ac855b2975134e2f1859e8923133c3cb43bb83760f1429385570ab6172c88d801b2901046e29384c51a8606ec1e28da119b233c46aa81af02350cfe0dd84490b5e0eec3f7886d08ba327c19f8740891b149c26581bb089234ac68e8d95197e16cc19fc33f25be10fc07c816f05a6381222ec5b105ca4cda222c0350e6510fe9c99203199d10b614d92ae8763333c2d9920327250eae316876a8697149c38086f906961b520ddc3ab03760d2e32b8d7e862751345a24219a9aa2b4c19d8bcc83ab0a7458641c9854a2d120ddc1d50aae0724099831304320ec40a6834b085a06ec2958c7b06ea215c620843f01720a8c535443f83fa155c278939b10961ddc0da8191184e0de46c1442d9afe155463e83750c5210b4389855918ee19fc2ec843f088a0a8c06744458aaa155c63c81ed0a961c1c6668c8d06f230a43598d090de2304c3eb92710f4510fe2aa8c7d0e2618a42ac8c77017229b4326887310de349c41888170d46316a216c55518fa310c6bf85d91a090ec6189821903aa149c38086f90aaa10b463e8af10c5207dc21f8c4306e61b541d88d7e887f07542168313039204cc293870111ee0d2c2aa8af106760dd42ac8aed0ab2155463b81570aae31e40c9876d01720a8c536442d862608640ea85270e021be42ab81bb0a5607f463d8aef0c5213cc373860d0da90ec62ec860d02f50c4e0ea8b670aaa2d842788db88393075429387010df2086421681bb06262d8c31486d50c1a072454584f3137d072638086f90a4e086431487190db20d8c36a860d0aae07545af81bb0a9607249cc8b4506f22cec1c286b3225907261b1855703aa2d7c0dd82190a4e1c042a581c5040e08242af8a23168a23dc1bc834b16761acc33f81c909222cc45a8809729e10c4e18983b119e110b6678831303aa15545b083b1835e3362189c3130757149c38086f90da90d2e0ea85550aae2f92189c30f0a4e15642ab8cc30ac10c3e2ca85870c4508660ea85550aae156c6388c730a562d6a0eac21903aa36a210cc1d508a6112c10c844b1afe0c3c9868d8c861f112c1878d8c8623530c265430f9afe53146cd8cb11b72016468783f71ada05e49728dd085731a646e841d5887e075215ac05700b234a210cc2191b1a368466c42199b9611446d441d58aae156c2208dcb08ba33620ddcb6916cd05fe29d919282fb19642fb41539ca60be473540e389fa13c457a40df8a922bb205fc12527e9028e470816509cd01d623780ce805301d41b38363020a00a445d837d0762231c46188b503f6064405187d50fc6465c90d40a3805201d445d8367116a0ec4461819106fa231c0fd8363044e088c3be8833091a02fc05182b5023e22fc9d8850f11a64b3c45840bf80520d9c03a88bb116a0304466837d020a0ec4461824d04fe089c1128f43055609d430f8fd081470864014836700ea22ec45a8225044e0d8c4538025002e03241be88c703f604141d888c3049a064405180e301be123405f87350f7e1e6c394878b01822334111815302fe08a42bc82b902fa4efc1868fb682fb01d401488bb06ce0df4082827f02f905fe03a802911760d9c1be81050762230c126827f044a3d4c0bec61f0555054e11182250c1a09d479b883b061a15f411a40a3805201d445d8367116a0ec4461819106fa05f4082824d118e07ec1c48227044608940a988bf02fe3ec469780a282ff04141c48223044a05fc0dd81d482ff088c1128d1f061a34ca0a9c02900ea22ec1b388b50762230c0c8837d02fa231c0fd81050712089c11193b10642) (q (ReplayFast.packedGroup 6 0x3f9a4d3cfd51ece09a482049a584d209d474248678b4e219a4d1c9a31bfe09b470149a384d209cc7094867806a219a4d0cedd1f4209c484647319cce1cc4757499f9cc609cc75546c58d8a23124cec2651c55266e235931e8bbf13c48a345b38b66177a183c307200126667fe82652119265e1e28aec93273d341368f7c932301341e280d0931f13f46b24051821e20cc0288810931b3cdc1368f3a93173f84132904093133edc1328fc0930f3fb47c482692161261670a82691c11260e3cf84bf09012606303825c92ff2f9c6c38bcc8e1f424c3878fa692fb09c4750497b84e609d474b4979955613f45f3497784ea412a4bacf6d1d3609d482e439987323aa24b9c2751f4925c6734826f1ea125be12d816d0aa925b670582751bd925ae9df93f11cb209a473b46ad82c21a3a04bc3550d5a0e342bc86ad06a6025a4b4c5c90d1d1ab612e825b0b1a1ab24b2c87715760ccc56849618ce60c024afcc591732316c61892b3184121de19e887692bb419456d4917867a2b82322c9170c8a2b4a45dc8bb0f4f1e9c1778f3092b71224440432592220c924acc0af26b5255e1a682cb0b2a47224aac02304b5254e305859e92a307740f58182929f12bc273494d878a131a4a5c5b50c4525265d48aa08d8b012c0c446c186c21b04362494795060cbc5404945865e2cb23e4cded0f923b2a4a1c5b50d9e1b2c253494180964d8a49fc68d115d1fae3f5873c923b172ca5041e7871a077c0f3891c927b1c240f584ea9277182c3294939828e00b249bce1b080e4112477c8ef0aa90d563038354926b04a4223493389120342270c6210c3624420b6c01b02d903f627080fc86ab0d5412e4931886a17ca497c61f019d24b65e78b7526362a9a495c58307f124a605c8b2a924f01441f9492583da0fe2491c06506fd0b9e7bb8f5705ce3bca490c72722e9240e7ba89031e31247e66193f481471e74051432d97aa0cb456d491d8d82167a46fd23d0d12167a1c3c8df181505661c380dd02b1246e1018a088d8b1b142cf48c3918637f40bb8e44923315242414917867a0cd460249159c36416c201904e92270dfc36784472931244634586870b3d14ee53b853a921f00240ce8522921b1654168490385c6405a480c68f03bd23ee2ff859e82db008c0b648f183be0d840f9868e91df0d4c0dd48ed84fe04141c886cf0c361884209859e91d71b2c36781de91c30cbc60148df866a2b6a35ac1db03d21ad40c146eb80d61baa46dcb4f06da307a34cc69911b6425c34e909091b71a6c350909491af1adc2cf48d3818202f451048d181722d0a466d3ad1d35231e2f994a30dbd1a66821903f0d3240ea2bdc57b100d230e0bc81731e6522fe115802f037622441fc48bb8f4e3be245acb5906e630ea458c2ed0db916f617c845e8b4b16f42d247418e82423a1fed0811c4e0ff483945a58b4a336a453cb91067a2a6244cc99515fd21ce0f6824090bf301c19a8ad4907704940164833821e041c0dd47f98ff239ac2d08e688ff3169c2d68ee88faf20a436a47cf949a0ccc52b47bf865e302a3ddc8eb11e20cd44bf47b7801214723d8c2ed05e23ea23d3c2ed05e23e8a3d0d30728851e6e19385c90bd51e5e38185228ee316c4675476d8eda3c5425c8f168edb12fc25e90608e9b1d3489a476b90e2139a3b1c5ff27791d6e70e8f9a8e9b4b746a5474185f23c6a0a9c1531dd91cd617c90948df33b5c302d0e504ea3e6a223c1f305990cfe37c833f1d9a099c7fa433f84d209d473e413f8c0a111a08ec0090a4500e608e81af00720cfc3b1813e8e670c5c0d04707911e193c67a42b58e0e0ad2398c2730e1f09c4772470789f213d45fa443981d200b425b80c5033a10e405947019e260b8c80646f99cbe3e541378f4a8de3066c0cb802c8dd7138c93343fba18e0fea371c36517111b4607481128d8f0e3c0af81ba89af135c9a446b5828605243bf46a99e1623b477a46a389e213f457c4437895610da340c4ab0a7a4b72338c53725461bd42b846698b664e4a333c77f052d1966145901c82370b6c08d464380b2100c0b98033010117e608881ba8bef16bc8b645f18d7a0de436c45d5815e06ea2e7cbd506f22f1a2bec57d02f205d4779457d9c0205dc6f9405180a224022bcc0510b9d05f6028817c8abf0144a4f455b80a217e22acc051269d155e02893228aab0144a0b450980a252f2254c05124d5129e028947a89130144a0e441380a219c21fcc05121f90ae6028932083e7014491b41f180a21e9a095c0510255017e028805e83db01442ea41e780a21e82090c0510241077e028870e837701440f940fd80a219c49a3409780a224041f840519b7203f404b84cf1b6603f404b84a707f201446df84bb1a8637446aa8cf109ee12a207ec0fd0572371207ec1e70ab6104c6cd4097894e0fe407e80971b5235342af8d0f1a7e336207ec5590ab6317c0f3809b03e1025e25383f900a236fc2aa85590912142406f84a707f2077c0f38071037601442aa855917ba2fd438a8aaf012e290c07e80b91649077e0f681df25dd142625385590aae113c2128c650ab2155c2aa8c8703ce01c4028871509fa03f457c809714e9129e0f380511b7e363425394e51afd07c62aa85590ab607c463f44a79b1a37446e58db90b52129c2be8db2894f36346e8866300a236fc0f38d591b36) (ReplayFast.packedGroup 6 0x195c14e82a50b9a0cb44b28e3b1f8e43947cd807904e609a48438b891fee2ae497d830d069a40b2033d38700520fb41f994a90022033403389ea926f01d482b489186460c8448881e90bfa2242482c1e91121157e2af833b06722b6a13dc903171209ea481cb93049a306243bd06b1885157e5ea833d1565138e2f48420887707e450a4433840e07f44ff43eba08a323c7b641e792fa262c4d3407580ea195c12440cb8da6132a03ac249054a17a4571895d270e01d419684f910ee0ccc55d40758bd20a9c49b8075194e2b7c32d82a70052233ca0040758bd22b8c03a8165126e0a9c152895d0f8e179432d8655053a00a40f38aa906de0e543ed886b119e24f42ca82cd1206032c65b8ade819724dc224854908f6407421980cb08763f5c5708a9925be35ca0f3c5e915c601d40b285e10bca196c32a81e70d0a09664eb830883cf0a9c014890480eb24dc2f48ae3054e157c653807515be38149284075854e329c2f085e90bca196c32a82a5053a00a410b807503ce20e4467940112bd01d60a3814f0cb60a9c01486fd0e121a14271865300ea25ac4bd80970aaa09641f5802c80eb195403a455f854e0a942f4895d15c617842f2865b0caa00a465f8aa906de32e40f3837f200a357c2af4cbf854e17a457185e10bca196c32a8029197224160f38904997313742634cb7819e4fea659ce2305f237d23c3c3010f0e0c22653c449194d32c625684c6994f1cfc92593fa80cf0fcca5d8067086617ca651c14909c91cfe39f90448c6333d419041f3854e00a41c681e70dfa18c40f9835a993f11548294c9d9c3605d47894c9b8e421b4c2b54c99a9460fb2646c9690599321e2a28614961f2c3c8064ac186e61a6255ecac1157931fe183870f18f706248a180a904161b12375c6eb093931de31982a7295222023e4c7c904ea41e263ac1dd03d6062a1aac3a106aa077a639c1db22f131c617e8d3884af095c14b4c5f8c0e097262dc911064d0fb69c383ed2602174c193406b864601ac1904c5984ea3b02461c63d118530be6178c59200209ac8494c5984ee09bc7f44c2f9d063b941368eae98533e6c8728af984d23fda183caf9060e09cc1348fe895f32be47d34c279c16100c7c948c381ee0a5a2bec3c5019d10ee461910504d215f203ac2a70cae01d41848301028e053c168914326ea0d7a03ac2a708760c1403a860b069a4c3c48284d5098901d603a899b099510ee153814f1102033c34b843b0c61304e4c1847e93fb244419140839cda020c7aa407d806e01f24c5c26d04e63d124bec98b1ee925ee4bd89fd12fa3dd2605c1e3052d301e26f8832980b1af49964c0392d20b425fac35703412f7605480d0976b1524265497b93fa25eca664ba981523892461c8c3258924e60a7893897330bd481c4b6da0222fba090c10702412da638384c096cf0a3ca0c43dd87ba19225a0cfdb20ba09a47b64b0fa0be0b947b64af99e9e09b47bf4af5915a0f5256bc62b0dcd2b069c88f7f05d63ea255ecf6f20760bd48344a8392d20b3a4fece971ece09d4820495d93b625724d0cf9b1dae09c48434973915a1252398cee312e643d2387c70f13421cc2171cfa71e660b8c81949f585ea51aa3a0c7411ef9149629289fd13e929d67cf8edb04ea43b22c0c5d90b01268613b9026933f26844cf827504ee3df2536cf9708aa3e82535ce55224528463158629161d221e87b82751dd51aa64b4888685bf0b7c35449fd88b23b3a4fdc4f115ad25a6094896893ef2d0446d49ad825a04a44d682ca93eb3af422990a28c73339498a863907a927ce0929476927b24f446f49f1a1123b640d68f2a93df01942ac49eda03a11fa01ccf291dae433c870803921b527ae48888c893d3132c2638537096d279e27089e580ca23aa4f1c2ef0889277e20094ec91f30dcc47c45158a5614524e0c20113bd219e2018866926b0dbc4e048fd83d624d235fc63d0d7d22e629f88fc8ce71a3445c43518ce60d4221bc6c3086d0b160b182c48be31c8c2f8417f8e4205fa408c46f249501ae035881093c3024c0468099005200b20f6c22b03d90cc6198946c93bf18aca7449dd86e6427a2abc38f0aad22a69f988a88af711242bd487f90fe439239fc73f20b9274e6708cf48c630a9c0148630920b0c1498784c6905722ec974466b876242aa131c263105619aa192c32504460c82292d0d11db2113c856411d8a4a12ec08e48f586420c9c113891091934fcc46448e18a4a12e408e43878672238219bcbe70672310a198c9d3120a13e447a432d957a0e1a195c32d06622acc1958ac086630cc419b8bbc92d304b40dd46078b2a181c4b481de92a721c427446318c62254a4edc4fd09f22b424ecc20315a5237e46f81de93af0c141bd82d086a30d44165493b857a41221cbc717072d052637e893a828705240a1802c93ab389c8438401210127463638e3722a5273e17e832083db00bc0f649cd8426044a3cbc1e50f2d272e81d8f6f04e23a72448c1e1016622424e4c36d1639271e1b283731675270e93b92e104ca4aa24e0c36506e62c6a4dfd077271126ee69d82671a1526de15e91f093633fe41338f9c929f2304712416582ca253a4d7c5b9261526b61c681ba933b2674706407b806a01ea4d4c6fb0e1a19724c4c9891e8126364c6826904e63ed24cec99d1c2d264e4c9826904e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c20583ff1c0d26964d28faa9a4f18ac46e4d239f3e43b41348ffa9a3f02540c44d158c563412632cc6f09ea3222628c4f909e22d542958c648a5b14b4645491b9a2a14b45fb48558a5a314464081fb10a90c4e2ae83130a5e2d2a3e3c7c7123524063e38d1f03fe297221dc1f7087500262558009120134861348e869a3f1f1c48d8ada9a3b09a47f246aba3521aaa257c023095e254a051d28d01452ae664b830f27d61a3c475497387be25ca48dc2071235111e55c844696932d342788b489a2f493c5434abf957e2b5268ac92516512ff65fe8bd49a274afc5474d0f979a1f9c5f344e786961062059c0b309cd32de5b78b7096972d342948b4a8753091465b42e985d20ea235fd2b50e810f9634483e484af03bc12b42b786f20ada301c0f70d7d0a5630182949077089c41d48fb844a23ea2dfc5bf005123c61c688f0823b002408e48c787ee231a684c1f923b90526382814891c3002447048bf844622fa4cbc99715c524ee1bd893a80a31c24028492f854e24ba681c2ef206d2b2e27e852b159519ae66d83c50cd533fe1248dd7083d33de2f8921e99e716d426943e38c7a0f8c498466b99b611241fb866b173233cc34e83ea8cd72af43354cbf8a92336a56cccbf0e810ebe1608911064e228c1d74abb867a2b621f1c3e3157533ce8598c8f1f4502ce0f081e9016506c667481b30362393a59bc38b013a17c439184a8926b02e4594436986ea24d41b48b3699e34d040f492bc99d708dc33349f18026365a0d4c1a913e133a6788903d035e3a5a66dc0cf04d6324c66cc5b517d1333680e826a998f17fc824921e82ef05dc0bc8df8997f4d4c16a44338bfe487c9e48c8d20910b2e1018432825b0b34165812d226d32e603883ba996f090c2104c77846e0aaa264cc93019e09ae1358c770991272649a89c9177d329e38d8026994702f450d4295852a4f2263fc24517d131ee11b938698ef09c41328e7e84d7398c7a6826b1ef9317e12194fa98333cf44dc8f90934f1bd44d34bfd840e28ea5cccb991e460bac1778f7c8acb15941684be9a8ce2f64a344b999e462e647b64bd98d3a1a848774bbb840e4d0a5dcd137251d2ede0af88bd922222f2482c90506412de61229386965b262c19e8a9295f72c7419e8a808e6b25a416442f38e6a0bcc9ec8efa95634e2c27243e587ca13924e0caab17722f345bc89c117d12a7678d90871c4e05d43a08a9c924b24945f24a9d9efa389c8478ae11f7d1cd678e87351efd2496294852f164d22b65fc8bd317762ac44e08b7c86a3286c2978a46869f0d441a7892481e303c445685f283532a740d44ae18b6233e24e9d4a30d22274a55dc0f109352ae61c682c88cd719ac7cd49f589f22bea498c02d01e224c2093c4c1024e12da4a4c9f512912a760d881b31ca1049e09384ca80df01bc0164a9983fa15a2325c7130c9527d627884fd153927ae01b80411be5274e66f872f1bad23a6a1c88e9080a102c71748e9a15e101c71f41ed83da077a078c0f111d1027637b809c8c7f274c447402b8dea00aa0f6c1ed0c7d21c62e48558816702cc43849d790521b624e3cbd5177a2dfc55989c117f526f61c494be935b02ec07f45c18b8226e2170c03d1cc50b764d682dd05c23e0216ed03505ba3ea24d6d09520360b947bf49a78dfa1c1438488de934726b416647418e8227d47d182f71df10d6e15e89b70dfa0d6a4c5cb7506762a5a4a8c03700ae26f23dfc7bf17c123f64e3911516891efe19c8c388d830ccc5974607a0da09dc34c405980b209222fac2a917aa0ccc5de43f190521b5a154c3390f7d01be444806e830724448ea405980b2196c8ba818283e70e1c1f841838306181c4c581f30bd20a9432d86570caa016415380290316449c2f285e1053a057c47e899f05521b020c1c05903e6181c0a681828bab02b42ea41838cb6195c32a81830bea25440b09003053a06fc62f498b8cae4944303c98b00b217a40f982a50c0e268a360c6c106fd268e153865b0cae195401481890316449c42885e50bc2057c47e86c106fe31fc95a82b48c0f07cc32d865500b20a9c9829143030617d4303499d8d6a0a5a3c7cd89191e342a303c1610c0e0a746d1474584d23c1219bd01d1e1d07ce02c82a5131607cc1bf829d0bd2195c1538745019e400c154c2a7019e195c80e8d390552454c37c8975066e13e41c38bd88e8b1af432b85490e890fc65db8333179507ce3c7898b0bc2179402c81dd0bd2195c53581890cb6195c32a82a70052033c6a48daf18ee22041f880ab03e611ec25484bb05aa328c15a8c7e8f1f0164153802918f6195c4cf46178c2e1e3a4c5d40500b125f609284a891a7234c8984927866a2ff20d0c3f3124e006c0d04961858227f2467c8cf0e89257e54d8ad315161c5c49ec0db11f124de80e900280b3522402c48d191a2295a27dc079040e45dc27d459793462672241d01d0905138e4b0878687db509ca2c43a985ea413207ad42b1871033619e8a0a80eb02e4033c597165a0cd45434059849224dc27180750cae016414e82a50bc2019c9c380cd036e0fb41f9801b01ea49a460e40cd90fe4df44f68c1c80cf195c801901d055211fc32240598cae195449b84e300ea0a9c2f285e1019a019c86290ab1c7643947cd81b700b216ac1d48f2904d2012c34b8ff6819b0a9c03a84e3126e) (ReplayFast.packedGroup 6 0x15fc23e886923b613042e593dd1052167c36c841301a6019414f828f0b11034e1e2819701320a9c8ed84c101a60d9200bc367002e09141a583c50892065c04c808707ee476c260830305a601943c783658cda23aa1a5c3c5032e02641a582270b3a4ec41b281e11c4a11c4406812686cb089c190434b8c3616d404c894f18b50c0e9b58bb4832f2fa4122819684470a9c60241b986e62d942b98b70832f152404c82a70446065c2ff894b083d065e11186d30372026489b81e1288a0d9c0cb819b005a0f2c18c41b98696088c15384390da60d9c45585490fea06e42ec85450a4e183404382a322520c0c1b243e7810e2a9435f852886cb02641fb8419097e2a721a5c2230132107a181cae713ee08841b242238a8a14fc2a486d30d9a0e8c1118303029e12fc04c82a7087210843698367054e16d43fa8af519260f9c1a5934b04d50f9e1b383e7270e1bc43c34303897e0d9c3068099010e0a9c4f8850d29a210e412485b505362bd42739387154a2b6429442238a921b4c36683a30a7e359c20784c70b6a026415383f719264fac6b6830304462a726b6ccf5262213742ac4d67813209221d1c211074510e62a4830e825704ac21c4d478bfa351a6b2c29f04b9358e41583ea8de31bc489b4c9fa0ba327c74d4d6185fa0c8a6afc59f1146095a6adc3fb25fe23a246bc5fb11ad298e53184f114cd35660438d909aab16c487342538046004c12986668fb3175c66f47658fb205cc3b24d4d85a612321a2c5b1006a0d123b2c7650001351e2dc84690c45351620393169a87048470245f9821217e269fc46b0d492cb68d983b893172cb419c898a8d472bf429d899712921a8c917471f8e3e197269dc10128e2240269ac02d047a0b424d9c6f5136519861cc86609a6708ec14b423984720aaa148c2ab05220922375c1e90dd5122e24586a10d3a3eb2696c6fb0e061b620d3cd2d034d34c625e8418884b10948d24d2f848a0162140c35b132a092c11582809a57036c31588a4913701c41e98d2a834f0f7c44d81a70935211e0ff807909fe1c5c19e9491108d34b61ef86f70e0a4e0a695c5d9083d139e273842092ef25dc7b44d1f84ea3db24bbc9771d31345615e826099ff393472982691c9532de03485d093b32764621820115e1276610489d88ca7533ca6485b52926194ca2f4c8da5e6169a445c88b21c931f621191a4938f444c07f48d98a6e12ac46c85710dfa4ea24e0c5490be122b60eb85228f970714a284121810e0482294c087054e1f2c4e089c70a5222b263acae70d4714a43514c1b8dda4dc25fbc5b707a125fe48d897e97732f9c5fd8bd51652329c5fb497f9b0e2ee44bf4c058c4617f457a4bf58d8e532a5f2cfc91c8248447d04bb997ae15045ba4ba7815249a25d2cfc71f36484471d4b3d98720dcc5ab49d18d9e1b2c30d88de926f24dc24049259f4643c413a8ede8f970a9c3e58924930f50f49cc862b174d1f2e04382a7138e1f2c5538b75040632923f3cbd70fce2fea296ccb716de14b2495c1751df90d964958b3d06ca2d1a495c36d06e6306a42ac52f10a9222654991f7155904fe18b813f0da919b626e85d30cda1a3a363d01d18391b1639086d68b7715e41f94561a67a3e22249c62b03fa23ca1f4c2a729920a6c6d1436987d24512111c2df06d101b6111806d00590da68aa89c885ef43247208fa1092643b2105cfff04d23e8a0f6c2771c050576115802f0ab61b3c36588eb052607b20adcb5717122d0a04ad15323aa1bd433789d10745021ea018095021a021a078ce4905ee37f2043c09504160da41b386c5015606240a5818b0b76056c043885102ba0a9c2b084210832179c2f183f501e252a4187942c8ac30a8c04a818902960da41b3820b031616ec63a8c73010e07c4428815d0d5615846028afe8ac3082c4288369010e0574355829b02de1b1c1228fbf20e63df42b08e268d8f06240a682490482163c9a990731efa0b5422f46ab91d24bcc0db45bb818a031c444451f86de0dd45a14369812a04341518d1f029a0dfc1c694fd041621440a58363012a05740b782a70a3e021c639912703e216243ce883b191a130406280ab061e149c21085d907ee0a6c07c818d06d2209400085bb130d0da615380f906d21aac363451f9a3e05341bf838d012a082c15381070536021c89381f10a3e1622486ce431c120b9470c407d80fa16ee01b85ba8d8f42ac8c38e3a8a3f232c9a94095812a24321b4cb6118fa310c68a8ba480430da401082f51ec90f065ea837316510e6666f8297118650c21b4c39921090c4e1b489c882bb02540ae42a9871e1b1c4b48bf482bb2434992820b0316057c0b0815d03d607a40f082a707820f141e494131fe212fc25e81f10ade147c151829b19fe0aa430a894b061e2ee4a778ad91392246c84442a9897e078425e851f03d60a9c55c82a912361642154c59116820aa419c831287832434026820b0316057c0f581e105460a6c1e08889018a4c7c352892b04910f06112822706ce0f042c4490d841638940c548cb8b1e161c2f588ca8b4f337c12445a3869a24349de45a18b4e168c2d08fae924b2f5c3e58bfa9237249448d8be497eb02bc5fa46c3a5ba44d413086c30a39275e5ab8c39004e31aa4d2cc9713ad0d7616f835d139115961878c930ac925c67d589a512e134a62dc8c92984f)) (q (ReplayFast.packedGroup 6 0xbce126836d225d0b7e310882911bd0b764d88ed88417082c87842d7806a00fc6fc429f8e2a1c5c61c4295840e480469d428b84d23f8a13dca3d01722c7a111c2d7205d08862da865110e217aa0f7c65717d107961dd802e8337352c054847c8317337c46183ef0731059e0b3832080b3101c2d58084802f342c6e680b5002e1cdc6a880171b12010c668879110da117200bc01700b207ac38186fb03ba079438480b5097a12fc27485210ae2062c04d8da10da9062e6da838f07220e2c57180990d460cb46b44017805e08ac12485b7097e07ac0ee818b0df61a546da80590e061c340f781e50e1212f4274852115c621942f183c5081e126c220819b0cee005c2cf419b8e061bec05f86d8802f1c0c386930500c2005c3054059805e08ac0f586fb03ba1c240cd85e9048e01646da8695031612f42748ae2833724bc4d4417b848e34bc030415d935201820a9c59f01e308fc0c140df892a0a5424b40d18516092203bc1e103ca23ba010c00900ee0264043861513662394643853f01a2037c25d891f02ba05ec01082dc81bf50b404c8087054e0b7c06f80f1155e4d2c1838b7307aa139a06fc2df0c2a149c4d9942d010e0a9ca7982a322522ee4a0a85671092205c39e8aa501be272489e81e109d60f4c14d82a71772021c894888909fa25fa06fd0411a1e184c3f340d1990e0d9c47289b30c2a01dc04c8087054e0f2c1e484bf09720b7c06884e509d20f9420781e107e220a434c872306b903460788aaf01a202a418340778012185403b84bf02a501de00486150a7e321c03b8087033633d4263891f02f62af4010c61501be00845b98a6a833700244d98615285a01dc04c808729e6066c25d891f02b9066e05183d30c2a14fc2938c87010e0a9c263879d111e1af415b86d722521c443a09387046e2ee42b38849102e222426b892c82a7002464383671366185403b8099079612e40a9872f12a613a425782c903362ea489b4153810e0a9c07880d101521d04557830681e318540bd82f301be2bf43098ef102a603c41ba82711256344a0bdcaaf0e1d059639183a280ef0f1403b88e4801300245f4415d9c4a13a207ed0e91c7a3e7424690ac80a301dc1e282a701fa0c3c2dc86230b32088c1e593630d9e002404c824902ba014420f4077801201da07ec009032e02640b2921901f90596087913b032e34b40838009013a0d9c04c82a70de60a6c957816502f60c3c1108421083e0f2c2eb932d01a5088614d92af04420f54a5494d119c252ac184874113921a62110c09922be107a0bdc009158505960048d6681fb0d9c04c82a7222e2692069c969180634d418e84888013065c00486cf002e0f14069847d05363332069c017018e026400486cf0c360f142da8197010e476c26083030b964f74180401780121b3c39087230df61bcc37a85b5032e1834153830f0fea324c07e8017081e132c26089410a46301c09340178c1a065c00486f50de61c8c3678721054e0c3c3fa85b519260d9c11180fd016a02642ec83f708320edc1e5932d048a0a6c00b85232696067200bc0d3251a005a069c087054e03e45cc816515fa2bb4324912910f220542328c7501a505967cd8d55174903f604c857f1c4a091414d8523226e0c9c00bc78707cd00262da819701320a9c1228017061e252c3fa8c930b3217ec4d2800901fa156c2bf8e250546148c0bd840f0796059405984c515720c8417e8d5882cb38942bf82a727d6324c18784bd02ca18c455c4165a70e059412c891282f70c6426084dd024d03f604c886880130a9c00b8009061e16d44a585990446065c4d287f5232218343cb85d901320fdc017838d071e0e441c58363010e0a9c07c912906fe0b4c6dd80d30c8a32846bc938d19f9034e296827b142205ec5a540098546065c2da82a7002e325c18787f527d6252c2cc829f0012034c4d28363044646442ec860d010e44a407e827b06960cb43d0822107ae217a1a5c2a72322005c18785b5129616641118197134a0d8c06987f5192e4fac14f800901fa416413dc8550a5903f62da8245002e0a9c3fa894b0b32156c04c819701a646440439129192e0c3c9f5829f00121a3c661829b0cfa26941b182230bb21834033834b072a1f8443a827b081e0f2c07e876b26c613144f8856502660d9421c89870a5910e63248b6e86cb3ef483190130eda41442a58e1e86972d345438b4b131d00260048c94853f16d400b82a7129616642ad819701a60a6c4d283632322176430680870d1a0a8c894829f15fa2524315817b16922374323429f832e005c04c82a71296156c18785b50b32088c4d293eb0fea325c13d90e71c76415c7cd80fd13c6436a069c5b5054e005c9f5894b0ab6065c2cc89a5061e088c3fa8c9701a603f413dc0990832032c4a0805081fb043c08383cb26c6238407e883281a70a9c00b85b5032e252c2cc89a5010e131405f82a7002e252c0cb9191010e0a8c2da8245053602642ad867d0b3226941b18c930bb2183426084c5081e247c1bd80d304f619143468aed1fed09ee7ef8fcd1fba38447ec854b1f65034e04389d9054e034c9c3864512060e543f08875182219249f240d3810e2bb413d40178132476c06980c7002e186c1e284490b6a065c04383f70b961304181859f05a601943c7841281a7026400b82450696186c1e285b5032e) (ReplayFast.packedGroup 6 0x362c32b8dc302f634f46e7804303a6369c217880f0f2a20746b541d3854e071e23880ce82f74abc01080b50c1a1bbc2a9854f038e074c37285ab02f611c4348821f14de43e464145ab853a4aba10fd48d00421f0c327403d807a16ac10f4427889a109a0eec6ef0baa077462245d58a9a310c2a88c3f0a9e310439288d883bb154c61e854d1886154461f81a71862074c0ee8a590baa229456941dd8aa630f42a68c430aa230fc0d38c3101f2077427f8db68bab153c6208551187e1534621820f02c219c2161c25d0586129c2c6859502be1ab22e0cf6908b63dd20bec91102f9146e37f851b0be516ee32b82208b3b0ee4a0392248aff0814a27417383fe02e40c8836d01fe05cc0da429385260aaa137ccff04de09d477742df85be0aaa2bcc27b0af10b9e38082e68af328f45e58be329ba2f6a16fc63b1a65003600682de83bf00340ef412b801a04aa069c00d01a5088600682208ae700342ea4571801a2742090c00d02410d3e006834e8acf00342dd4565801a1cd22adc00d13cd1566006896e8aab00344be41a1801a068229bc00d150514b600689688a5300344f7451f801a23aa286c00d13c913ce00688de89d7003447744e5801a24ca26fc00d1285134e0068832899700342bc417d801a05f2257c00d0ab512a60068558894f00342aa448b801a48f2244c00d0951120e00684a688cb00342444413801a104a1fcc00d07f10ae600682b880bf003402f41bb801a06ea22ac193107910ae20593668823037414a4391a5f6120a1c7ca3d17c62c7c5e0920916ed0e3605c8b58871728b405c8b0a870307fc90a435d810e0aaa0bbc177286d01f60ba807c843725b47224203840607dc5b041eb91e6177460d41e581724b520eecad3010e29620c3c20f112d06164fa8ade82f7008406740dfa576407406f4005800a119208cc51f17960dcc58f4117809e364204fc09f022e3e0c13a9098822f09c413b8fae813f39b477682731d6d018624586af1edd00be6d589b8801b00346ea4017a90a13e427f8a8e801b003412388691a16005c13a800d19a9005e4428dc6801b342c04f80611b42371c4cd8da50bde16b41238cad002e33b4017931f0892324425780b503d60e040ee838b030e35a41ae817305da3774458800b0f16003408b811903a2490c06e842a805f027c03082471b42005c01780f91a1632b46e38d6919da015c0b985ad02f5057655d8abe80c3342c0308017013e07ac0ee815d082a06140f2838d19ce0be46bc41e5813e057420a8cad02ba01840f28dc700a222120f2cdb500c2005c1fb802f071e05e40ba8ce682bb0794030802f04560574086824883cb01841c8821b03c90e46030809f054e44e21c7c5ad19f10e36169838e80c30e34038886900c20e3403885e903c901d603a85cc871b32b466a89bb0e12027c20881eb09d636d4257838d072236b49818da51b8e115404d89968337066c50f8d16895f1bec0ee86948123022c048802c813f32d404f4497954a021c51b409f813e37021c7c38f07162a920bdc2ed00f5027e123809f10d205ea23ed1291c65027e05a8017013d119666992f680c70a5c461806288bb0bf471b4441814618fa21cc43923f510ee28c8b72887310e41398d1c88733d241368f78886715241b2439593323e8216bcf2f0e8a3be2019c2d71df200cc70442c3a81e0b0a0f6cde303da38320efd01d0aaa2604a07839503bd0a1e3158286885b11d406743f18b5a13ca005c6dd001601ea1f7c2f90b52198c395882310fa19ea1f3c3670de10f960128d5e87b716d488b407783c601da1e4c0371a890eee2878bb6875f03dc3304095841a02521d1c0990c7107c600b81f08733091c69743958e0a1baa1b2c37929b50d7648083558aba1f1a1a5c1fd0875095e31b825680430a9c0104325802e350a104c2090aba44a40438bba863b0e443544303844e0eba161c38b06a9090600b895a80fb16ac3b4807c842317041ed41b999324a320d8c20f0a6e15c20d6c5e709a5066e0fb81f903f62822089cc271f3d00869308021015f091c5f44021822618840108211010e17fc112860d02ca0a6c957921f198e0b0c49d859f1c4a02bc2ec891d0b9633cc57189cb065a1e840338965096a27540d98ed6815f08942ff82110536331c010921f0586167c0328113203a0f5449d825f255e18342a48e2502ca021c89480af101a1124015819b0482265c8a484e912ba12f40d881ad290a13e40dc90388363021c0d84241810e44a482b832d0f42019c4da8abb15822b52108c5ff12b2008414d921f277a3372010c29b022618849578e250042044c2ff93bd243e4074369930304be006c9578325060611f41e2894280430a6c2ff825f0046006c90f8211198e0b3487f824900423c82108c113044a18844a785ff044a0a6c12f921f198e006c011831d18b5044e2ff811302ca0de46b241138226089412088b7042109062ff829b04b90846089830f192e4c0c2fc8111021a091c04c89af010e0a6c121901d04220fec6ad931509be0f549c3806508661b4c260421186960fb49d289648227021c2ff8c971296324c88b85b911d2458c21681130afe0844124829b0f5a214c80e801b04824e941f6834ba0ae51d456f431da1fe167c11f82cc836306a403341ad836233a474f81ad1e2d0c6646582cc86071af436788730491))) (q (q (ReplayFast.packedGroup 6 0x134c34b428185021e9c65942819c024c646f9425184d600844cf4203853a351a100cab7067a249a0b3c23d02cd075654a8b8281cb064412680e4839307bc8e3812f03de1c7a0d8c435168a06c40ea8b5d03922d842788288839310d45a281c929fa2a2a0e4c717036207545ae867f040213dc671839d16a21f7c3b78831111a47349cf889b0d4d06c60ea8b5d03622d140e48b6304062a2c27b8299161a0a8c88c8a2317662d82101c1b108ca2d120e4c1c903630ccc19e833916622a2c590820316c211445a881b127a62d8a0d8c20316c2083c0438a2302be07545ae944b16b609445869341046e230c07b86f5064206c415442518bba08141c980db04a232dc1158363132a23f2101c08714460e4c0ea8b5d09e2080c5b18b89290e0d8c47e8849132a0d6c43582370496447c586420383aa2d74278808714461c5c14e8b0d01b60e4c9688b8910920d8c47e886b050107561018b4503aa0cf41d58a8a83ab07545a8846716c2080c9188b4488cf119c1538a2303aa2d441018b4529fa211c545446784062d14a7e8a8b067a1c5c100839d03aa2d4427f84a116c5080e0ea82a504050756a448b61086a2d140ea84d7151510d6152843508ca2a2a21acb6329122d842338a2309fa10d2233d26116c2021c54584d705462d12232c46512422d82232c2a50406083404d885116ba13c41528b63010e288c21acbb30869115e278948688a30ccc6a78b3084072d8c5a884511516021c14c8a23161a5154437886b223e080c1268b3a8407080c1bc912488a30a8c14c8a231a562c32101cb6108a22a2c10188f30c5610d2228c08714461c5427c92d1109e21d41528b630bba201421ac29916190eae1c981d516a253f4199833916c22cc459084f90d1a26dc47e8b8883ab026c5a2808714460584a7e8b6103aa0ccc19c8b3116424e1c3469341108226dc1158b0d16b623f406d83aa83ab1c5c0438a23040a0e743f18803086a0f4c1ef81d516b648945b14435899a34c40c441d58e2e021c5118205073a1f8c40183d307be2d6c8fb81d4882708349314399938e4ee2173c4c10826049a0eec7170afd05266f78de304e6379a097c399025e0b9c0ee85e50bc217a432b82a700521e7c25e804f0b362b8c228846b086a450c0a4445185ce17a42f2879f0cae0a7422b8c12825f0b9c2f285e90cae04bc14e83990f3e1b1c609412f88a20b9c1538657228604ba228c2e70732091c25e8f9b1c76436c4f190e6888f059c94d890f096d0b9e0ee844705ce17a42289489030911462288657053a0e64229845788ce24da229c549090110d6153802927c2254c21a93e109d207a4a584451888e07742f285e90cae09141cc82a50d4a01342cd8ae3270e114415386971681114619684f912c9111e79483990bd2195c22384d50df1113e2d8807a888f179432d865505ce178432b82a70052190426284130b3e17b48728f9b21ce16b430b877083bb0e641238189054e00a425f81dc85cf17942f4844905ce1e7c1cc42e7a912111c22485e90bc2091c1228399054a195432d818917ee2b8c0098015270e113c12c8aa9154a0b9a227c4ad09161a149ff93e1098a07a428d4447889217942f484470d4a0e62223c657053a2fd2085c4571f39017e01a8df6808b4cbc0228a4b26ea042c02f42e7888e0b9a226c04b047a05ac39e84651075047608e8cfa87e316bc3a1428d87e21224011828d0a5910ee59484f1164910de4c6898881e703cc273442fa8463132214ca8706722a02146c28d04b5109e8899486852b036c14a440984fe041445143f1851e503a1f7c64709fa27ea001c00313790f6600192428787000c3c2439b80061ce217ac00310b9087ea118c3883bb195c46741d38cae53244a541cd8c3e172ca49417b886e269a028c8f903962772001c1d302f6335c6e780031b16013423a80511b621294413880917ba34f421793251b4d01460e980030972362a001c1d30a4e373c0288dc90b5205ec66b854f039a1b942a68d0d0086000c6d8821f0e861fa40e8842704e6369c237851916be31e465e911903b9087e0018db1089211346d3843b04d234f2001c0430a9e12941e1800308920fbc1f88da719de0b9417a80ab23da354c6c08087017d074e0288dc91b7a074c6c584570a02210c3f7821e83a736f40288dc91b9e05ec66b839b19de074c1ec85b70ba9074e224846b03a50f6635285d507ee154c2a8854d261a103c6db8caf1b3205d41ec439b82f6335c0268dbd00a237246e784bd1b6220d42248451233a369a0e9d4ad1b4d05ee0288dc904ea3432028c1d3073601446e78cd71b4e362c2d7817a83a70e6c0288dcf19ae369c0e98dbd1a1a09c43698d8083a7153c2a6845303a610a21cdc0511b9e335c1cd8d8b03de351a1cdc5d50bfa0e6c6de846d0cae252a1cdc54f0a9a34dc22c87ec83a7202c1cd8843094a14cc6d881af097a33ba0bdc44f1aae10a2028cdcf03a616ac028817b08e21fd43fd82210aa215346c5817f1b863434021810d195e10248bd8c67095636c20bdc5ab0442369c0bd8d8a844301446d0417b82f634f421781d10fd2202c421839b1b9e074c2528db10a6236f425d8cef0bee0fdc11085d59b861a6c6b545318a9e153422585308b5705ec2a7854d038e033c3e184491a7a36f46d3842f24be14c210fc6691a19074e15391391a1a) (ReplayFast.packedGroup 6 0xfea075c021004a03ac95293ce8a672b5c19642198dea4644151800d054e021c28d829b131618ac2af912915c61b9c3068533229a152410c453395c644a42a0855e89d3021c1518aa4801b498427486890d1a021c38286f505461eec14d800d086913a6930868d136645342938549054608060439129054e0cb43d08aa500ce191488e837b109608043bb93a2886b021c15384350c89132627484c90a650b8658782e11f0915461cf82aa88d70f14235454f8a7a52da09fc723027d146655e8f9b1c76439c22290da862b088c194808305b60c52287d29523a90c9e28c832687fb38b4454436b86d60ff20a9c50f02a514c6009853080bf010c02f407783ae01da069c22701a5003630d800c8a8f0fdc6ad45458c4215c22a1c3f70d550f8e6348c64849f093c1f1450b857a0c82194c3290446142c7364533817228fa264c0c109d112e605c91a5094b461496a43dba746216c47f42bb8a922282152c6bb0a7e23da136c54309010386a44826d01c22b4c57881b106e606145c4426da9120a940708ad315e209b4506895f03620dcc05c8b89094a4044576426d95e20a9457980e115a61c6c0d88373264e1f8c3de84b915da09b42a394f90c1a0aec577426d81320f6c13644b983622bc40708ad306e62e221edd4f307b64faa136c09929e640441ef8705238e18d455884b9083103861528af3054628340d8949b019e02e414c8a9b0c5648249118ac90eb20de443591251d56038488f8af10a4e09b44e240e1854a2bcc1518299141a526c8928a9b01722bc407091ff0c1a0d9456442a5854a0a9c506829d12bd111e05c81b088074aa413392e0866304bc5f4409383de024a12cc4031e4d024e2dc860d1a5214cc187833101264c2c3cf83d10d4a5224264801506c606241b3882b15560df412c87c118ee518c2a340938662351c2dc93eb192e0c3c29980291a52024c0278cdb0a3e1b3c06784470d1e153c1218545120a17c41be85548a9f0c3c2dc93eb0a66325c0498cdb0a3e34a4223868f019e013c6a380290a8a0df43d28d910a9a0914448454580520aac63b8667024a2412223cd290a66024c06784bd009e351c01480b3081e2fa2049d4890a6600a42dc8d47061e18340498973015e3fc41b38af3141a2bac578862901ba1c64a4b81b0812714cc64b85b927d6151428f83311a8e0c3c014868f0a9e090c049808d121e131467a84468a9f0c3c2dc93eb0a8a147c64b85330d1e522419890fb15da43840d891391ee1153663f82488a8b0cc429981b1227206a2198c3310a6716e46a393eb07aa14cc151860d0a8a021c930836715a6151c1b98a8a8a8f2bcc5758ad309de2bc22a2c5b900121e7a299c099135d07b6054941a829305240f6827504e238aa298c0230152199a1cac993072914a62d885ad21e1148e17882ef1df90a1e7e189b9213909f631587590ebe21ac43c82870c9a08ac13e451ba6ee0cf419c8ab48a33454c3438d768a170b6c72b42e184462c3a01dc2e1008600ec75e42e185c23e22072c86b0f9a0392272c50b295602ac7b9446788e2119c2da88e888cf17f423344c9835206c21fec19125210f261e492fc87b3169ca2043c98fe61d441e440558b9605b2029c05300aa0f621c7c3c30f660a121b3d43702ee32720e6c66b0b6a091489d81d90f36091c39180290532139467b89a5173217c436c81cd09c60e3c135847707fa3fcc132882e803f16642c58622803b004400f801d26961b420bec6d306ce1b24264861d0c3205f2264c5490a321b4c0cb84c88a33152436981970c3a336a241c02304a60b3a15ccb15172a329c5d6419785720a9c0cb94c917d10ae666c8197054e0ae4369816506ce1b3436484830c46151c28d89110536146228dc473032e1b4c0b2808705721b34364852907da2a941fd88e91c5a132ca6b83f28a33021c89482a70a4e18343d0832d194a075215cc5490572146428d88d30f863a6a28dc51920ae0ae4369808702ca151429f829f030a257400b89d706e60f5a28cc1ef0a031b4c0cb8cda89d3328c0d844e58cae1392273c20903022d32272c5bb032e1b4c65f44058b6a05b215cc6cd0d920fdc20285b5057110161fb840509aa12e423985b92616351c12489d312291356a0f9056880b187c1fb905720b6102c2028e1b135e411225dd37f07d512965698af3141a537457544a1808627aa020c041007e4d7224ac58d0b0a05b2245c1612459122651d8bd716ea34445ea42b9857205b223ad1a9154232dc581426f84de33fc77e82671e0d11b6456922088d7351c9b084948807100c796446783de188a232c0b10d862dca228c2fd26a510d60ea80670f42349c196422385de088a1d5c2ab048a0ac2198c6d319b505b609785ea814b0cc408780a5078a021c207804d0b6e2f74154899109ca4c9475985e3048a20a4032860b035a4f544b0816c866315f4052c3ab0b6e1a9421a8781009a13546d086fd0de60cc4a0d837d025e02942f54331854e021c06291930bd6172c19844358756091c6d085b70d4a266c26a804d025e4adc24185eb0dea172c1d080a5280a4f5c21a83e929720cc61988c28886b4dd444085231c520c12052c0c50152029416f43ab89aa368430a439d9b5e1a5c333435b993222ca154c4770442033a078c0870052160c2c680f082c70d348e489570b2a0b3c71b801502c6)) (q (ReplayFast.packedGroup 6 0x3d420883dd186503ee0dc8c3515a2055c1538a5703fe0fb409781ef03e60a7444e9429114e30cc5a1838901b618b40c78a0507861ed43ae85c3197203ea0c7cb43031e064c0c88c37182e14e415e8361203a11b2200c12f03de0a9c0668401053a1c94453865d01b618bc2bf83630e2e47aa200c2a7019a06e414f80f515c60a5414e88a6837304bc0f781b907bb18cc38f41b9837207ca1e0c2a711a10e1e66f83f30ba647520fac13303e907ce0f9896486df30cc46884c683e7021c3e7836f070e07cc0b783ad019e11245f480a5048e09142dd8c8f1f46382479e85af12a10eb69d68edf048e09146f58e6315c239ca1b7c8d101721b021a2c23718b50c460fc82051685010e7b6905b209e416482980430896169217dd441085638d41ff8e3e84b30fdc936804f04b237e2175c96509750b6e1008248835306a45f44263925229220d4c2db1b420c14131865101d6147c25480af06ce06a40c48a8085b70c14131860d001207bc5f4840f082a3fc4235948906ce2ad45018aad15661c6431480dd292e2a02131cf5d05aa0edc00f41c9854630ea0dfc3b7031903b64ba8087100e03b412380e1005e05e437c4185876216ea076c087100e06fc4ec83fb054e25d43228877030a32645c480ed0be6311431288f2837f201c24c83fb010e23a426a84b519c906ce2d38ada82372a3c6828ada81bf0dbc1e040b795c6415a059d39b15ae213c45388750bba1922034c0690c91025630983dc80df0c140df89550b4501562dd801f009e16fc00484bf078a072466d404f803e16ec018c4bf0c2a3684018908f1dbe09c47d140318c2a013c2dc83d108d2112425e8da10062421c82b90e11dae436c86782eb0366141429a883f108a074444180b70aee32aa018cbe9097a091c34e8b991c363db482f844520a900be2d48dea803f31fc00f40258b6e05b200fc5bb17d2001600282d305fa0294123801f1f8e415c71d90e7205a3e6c17d830d1982047c25e90da803f091c00f80550d3a3eec70d900d0ae2413c7b682fb19a216c43c58cf900624d7a00fc24720be390c7e5902f05f60c3402a90cb005e277a002c055009e12f400f84bf048e02cc63981450ade04bc043802902de01bc0028fc720ae436c71d90e721c2431402b83ad0cc600942288f2107ee4b947cd40258b8a087404380290b6e0c2c0c180f1137217b4012816d0bb61e241e286791235001600f824718e6021c0148145097a12fc059812f0b6e00140c1809502be143c1a683aa800b007c12384bd097e02cc0b784510cbe001470d869d1c85001606f826302361004002411b8d3a432a002c00505b5037e7dd90550ae2413c002c4cf0b8a001424840b38ade454c06f80550236386c2b880b28237046c16dc69d1f95046e08d82638d3a437a08dc69d1c8640bc2a590ca81bf3f1c82b90db21ce438481682db061a098c5de852b163102ce7dd905720aa4034188904e803f046c192801f2006007c25f84bd009e02cc6c882e08167015406f80b30e9a1202059c465016615b488c8aa512e902ce4bc89250d3a327a00fc12f0b6e16b464d811705c2007c47d8d29078a3c8200fc12f009e12f42d68d4700aa101455783c5003e02ca08dc4bd009e3f1c82b90db048e439c71d8f9b068a1e2c3dc811b1b2240b22dfc4bf0c2916ee85990450d3a42aa2d6c5c90b8e147a2d5d4a30d221f622d4ce0904ea39022d3cb4d02722f522cdc40720ad166633588e48b2b1824158442995f60cec214443d8b823962012c58d004a10f43db457f872a368c4cf457d8d761ac22bdce411c1209d413493851bd514ce82e8f6d168209d40548e9a84a7008c00d8013055603bc33382530a6202c42bd847f0a6515b62b5856d0dea515a2b8c401209d157e18392fb0e1d156e1998b348083010477b45559f8a0202143c7470e92136c3c68287199e30622a9d1031c81153e37086e90c99127677c8e5104ce3c1202ac5b7081e0152056c0ad016212722a0c33b20ad0a2e145906e8073265c01c45338bb217cc66581b7184231745308c3118ae1c4c8c186291a01124620087fd092112361e2854e86e30dc48d5434383f614ac1a14461836a04cc0c44027a64e1f8443a87dd0f561f8c40a875f06e602e4a6e871b0c26009ca70921d231e26b4324862701ae12343cc873b08c1131e96a83590eba1a844279486896b535c32243d9881e080215cc70f23920c1a041d0f1010609d469042198036341c0c542018b961012075c5c90809003604382a70dea00348c88ae305460864263836306f603ac3d08087054e5054100833d17122c0a100c6fd0dea16fc5a78c55183e3aec62284e1280103ae10c84c70dea46441518087001a2b8c37e80eb07b2453441c94010a4e080414d88a70aa6184c15c84b50bb215021ecc2a3010e0f6414d81d487b30a8c29982a7098e137c082808715c60f622a9cba301c2338c5c94533810e0a6c45344c78056065c4d940eb8c56021c37a9191054644a40068ae3054e1bf4263896501ea2b149be940109c2137c07544c7843209fc37a91910546003437e8533229a20e4a0084350d0e1a2c0438ae30a82091c0b682450b6e0afc25b84c705fa059c2a145418a82043437c45418b4e1b7c25f8305063e0922299c219010e1bd48c882a32252003457182a70c1a137c29980eb07b3156c1ec8f87135e) (ReplayFast.packedGroup 6 0x1394369931d0492414c82c80430b56112c05f8d628113002406682a7010e146c3d0805d00ca056c12884df030e0edc6a386d3009e0f540d48c99044e0b0417d802100124c2c0848111011e0224946812b0989061e1538009019a021c3d0805d0a3601940ad825109be00ec0108403030e0fec121808f0112164c64b8c99057e24c20adc009054e08840868107256e056c12281d3129e1e6a0adc24909ca231a066c583010e03e414d815b019a002401085b90b76061c08682490342417c82d8f6d1c363f6c98e85bd10ce0994789904f207202fc3ec41a1821a09242dc80210012160c15380870a361e8402e823d13860fec23383f319320f549da8922830f0a9c043803b278a1e8402e83fb0806535c98a40cd8b0a0a9c14d80cd0afe0974043817306f6146a066c15b019a348a0bfc69b0415056e153829b0b1616142c180870b6e091c2da85e7048a056c0b9805d0a361e840bf93872006043c083818726960fcc616418fa696150a0c3c2bf018a031c4a788c90376142c37a873282ff0d8c80e83e908fe03b20b9c53304be2d020adc4950afd02ce0b28209010e02cc4ed8ad72736213c43a8649053617745c840b382ca056c104808705120a6c059415b8aba021c00b8373211e1a7481c401980320fb2091c20d058503d61a6828c81e30d5c25340e992e230741ff833e80df01bc18440cd84161a6c5a040ad9f42377479740a794ea00ec35086048123347c82e403b9dae3b7c34e8e9a805b02ec9294019804a00641ae8025003207cc453805d0c5600b457f8091067a27e465b8ac700762a2435092090d662e240668ae502fe03d2048c30b15a22d0c0fb8c17049a064404882ad068e1f443e988310f660a0c68d822b04224e1c9cf8c348123093439e8167186a055c0488c33014e036c52b8065295e337c1f985d30645029e1c4838e81230e240738c230f660f0a016c1f3057a33740f0802d0609017600c943e80772b4457481c1158d00b600c81f300ba02b495b803b0096134c0878107014e2504091893f07fa00b4382868b047a22cc1ad88610a16068201dc0f1007602b402e8019256e07cc0a7814701d22734048811995c64f3a048c0910e7903c601d80ad00ba00940f98021203a03c408c85851276097208ccc131306201c9be40f1820e043c5d3835b03e102b602e802503e602b412181110a16129a056c1f304860434190809185fa09aa02ec02500320aaa01dc02500320d72012c119048e046424a81f3046e09fc02d8025007603d40788091015a01743828d6081e307cc08c8495004a00ec13f805b01ea041415e816712720172056c27f00b607cc08c8495004a00ec07a823704c2024495e805d03d2273a01dc23702be4cfc35a850b0e0a098495e402583e608dc08c829b18f609fc02d82d30616004c00d80ad25e603d40b780f1267e10140128705073a00ec2bd82870aa904660f9823701d702bc124409183e609fc0568105046e1254130830106120c0c2da8a6b0d8a012c37e88ae80bb07cc11b827f015a0414048829b01d60464124937300920114716816700ba1c1415e92bd1a0e44d4130858504da0f4208cc23704fe041424a85b713fa345418140eb83e608dc15f93e318f627a2056c1f3020a016c07d8091053608dc99780ad049219449a640ad83e608dc14d8091265e095c00d8013057e31ec00c8ceb245607649a083450dea1bf42b38249015a16dc075932f04a5024611b82bf02be4cfc10787050122004c2b98cea81234cfc382823702be142c15f8091031e267207dc1f3046e0fb499f91530e0a1a1c24181870f7d016e00c81f30aba0a7c02d823718f603ec1f6808722a60ab408c815b1186092c0b98b8906720ad20b9ca57284630ec5a188d123e6225496185270a5e305c61b91bb1861056e2bc833914ae0dbc61d40fb81f607cc11b815b06c622620adc1f3053631ec11b91a10aba2b8c14f83550aba15a45c4815b1096213c52b8ad1182e1ddc3ae817281f707cc11b815f267e142c38280af133a03ec0c7c261092a092207dc1f3046e4cfc382815f0a162bfc0b7829b05a614c407d83ad1712234207dd405048e2f6202dc55d053e00640f98ba1114e2e440438a2d00b6514c5c487e117361a8443a872f0a9e127c2558b0b24ae2e7202dcb9106e62c2a00cc1f30372006407d823500b60a745c8833916ee0a745cd8b91054e206c5c4884f031e1d74038838b01fd016e11a805b053a2e7a11ac0fb00b60a7c0dc82a701b608d410288f9052a01c4885875d109e2d545ab84f110350a5607d805b053e036c15381b9003207cc11a88f916aa2d5c19c84f1163e063c5c44235853e30d461c84f1040e15a4427875d11a204020c7cb97274a2bfa07dc05b03720a9c52b8a6714c62e241b98a2080b74f4c00cc12f03de0a9c0f9830b053a229c07d937d031e295c56881ff0032227402d8c32803306e40c78c3515a213dc1538a5701f64df414e88a7003203d20c7c0fb26fa0a7445381b9054e03340c7829f01ea2b8c05e8294831f0a9c066820501f64df40f9829d114e04bc0f7830b113a245c02dc62d01b604bc0f782a70c8202f4911875910d6205c2e1828523ee016c2e282350496136c43180cf0ff232a44b840fb854e03ec0c780cd01720cf4544418f878203ee0dc812f03de0a9c2008a5715a230d427b80fb053e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c169800904a20d8c17e8068801701dc04380430bb20a6c151802111760b845cc8c7100120a9c0369002801301bc00582a3053617640218087001200865538a93150218ac998400985460a6c00080770086021c184806524c200841ca860d001216d400c80b302b60cb2010c04b00420cdc5ee400b80de021c1b1800b017e01a6151829b048a176400085bb00ee010c006808700d22a5c543862b24c244a456d88dd1c660ec47048fa307923cf2034c2a300ee021c03481fb2252464437a832300cd01a6151829b00ee010c0438069196e184c08280e101320752005c363054e002c036c00909bd002e03b80c300de091400085bb008600340c6806d001638247208613087d002e03785d9000216ec203807b1f42002c878407b85460a6c02180870c26038403d8b89014e010c04380a1196d01ee151829b0086021c54b862b240e11f456d406d8086003407c8089011e184c8c3400180da000403d807701da030e12288bb018503b603b800100da034c14d82a301da00ec2ec8043010e09d413382710c9221ec3f280f1152e4c9c53f40f180861924437886b00760034043862b050a03540e289cd00d22b6c54381af231103b617685d90086021c11080a50a522a9c5498ddd0ba21e4c43d87670fca4c9c09d40d380ee03367cd869d1f45002e07c85b10015030e00680f91bf23be47808f3100ae113a036c00d00ee01ec0bb400180f601dc0068177000100be296806c80030a6c03d8087000200bc01d80c304d6400c36982dd019a29fa061c02f00760004006824904560a8c03d8043010e400c306826b06c61b4c16e80c3150e03360d7849c818718ac38d87cb273102b62058c288143481c894402f80020884691817f00ed0006006824904560a8c14d807b00ee010c043824b00421964000862b05061ed443587bd10061f6c437802f009a041c08780a91b464bec2c688bf03c203c41a98f5d05fe2a049938aa6805f0034019803b005e028477c82751e5d0286021862b0c9600ec021808701f209d47cf8f9714da028407084810a4e02b4061932711fe481c56d40ad8ea61d540e88749045a190c8fb402f801a16a2000c00d0492196401082a3053601ec03b8087152e033401d825114ea00bc1b18021008617742d0800d006603e4000874b0e921d5c3c680d3015a09d477c40d3810e03e43b28f9714da028407080c3240e06bc8d48aa0819b0034124829b00f6021c0268107021e02a46d192fb0b1a22fc0f080f106a63d7417f8a92813300344a7832080f70edc02a4077801a386c7b6809900ee01ec82d840b20ad01ee0068e1b1eda026403b859b00f501be043806e80f7003470d8f6d013201dc1fb82451f76015c07c804f10560d9c03d40998b62417a03bcf6d00ee40e4139826520ba00847ed407781323eec122905b00ee3db40068e1b019a20ac0068e1b1eda01dc04c8fbb048a416c066803501f208a43c9874f06ce0002066c087003e353419240999eda003470d808701f2484403b806f85a60c94415401d801a0fdc04c80cd04260a6c15181d3092a2de40378da3185a003400e92f280df0fdc14d81d300dd03361fb809903a61254006808705362de457185430036097c614409991d20036930800c80df09448018363203a03b2006c0d30486021c0068099048e0a8c00c83fb0222043414d806f0f7613a421a825100ca0dec066854513da400a066c08715c615649e7406f8536043404c8087270e2b8c1d1901d279d0036006808724c2033404c82470086090c9c38ae30bba438a006c0d3010e0a8c0868099154a094414d806f001a1432037c3b7009e01bc80140d3821a01da044c089019b0264151810d010e006403b40a7a40e2a82044ce1b1c861a7471d40778076024401093c480bb261472040438546010c06682a7010e01dc28d87a10212022402e80a70536034c9858549126d034e14d9003203a089401d82d301f2389445e93db092a2bd464c82f704ea044a053c2a7021a1a940268d3f256e031446083fd127e22f4382868b092a50cc17d408982120edc04382a700ee1e8428d8043053604ac11e8089003e029c0878107009a0c1415e82c101a5029e095804300ee0914053412b81320fdc08483b7054e021c03b851b0086092420780a5005e267c4928fc5003e05dc972869d1f35042604382a700ee1e8402180cd021201740958245048623a2095c29b054e4e1c09592b704921e6c712894f031d04ae123810d07f6400c80e83a282130a9c02185bb037e021c03b851b05a60a6c1fb80990752023c0848e0904d2323c70a901d104904262dd85751e7a3e8c1e48f9a811f03e45f2408984a20e54087810725f6155c0f882fe80ef010c14d80f920ba023c70d808907ee04242dd853301222d040b98f6d16ce00ec80e858d04e60f5408781070e7e40e42d9807709d63eec1fc816b18bd042604483f70086023c70d905d053603e41db80910a662d040b98f6d0076096c2c68273021e041c0269039069a007c03b8f0d117e1de47dd40898086023c044905d053602442998b4102e63db401d825b07d21634139810f020e013412488bf06a640e2047c10d12e902262dd80430536386c01b80910a662d0401d8b67203a0fa41ea873f20b64c7412494a30b4a413a021c2a7010e002401080891fb63db49e282650442043481c85bb09be) (ReplayFast.packedGroup 6 0x19d42a4824902320474139828d0472147c096912703120d7c947412d838215941f383cf0981047614c85f11a81046605781ef01f63c841248675050e1cbc3d2811881f7015407d811d094615240968b370fd62b8c4df411d81f601540f781c50c4215240968409005633c207dc0af00aa07bc71b84df04920474139837f050e0a3407d86bd0d9e09b4478411d80aa0e7c1d08299069e08fc18f84af0c4205ca065c1ef03b603dc89d81c480d70a5401d405599b207bc31185fd192e09c49f5830f00aa04c41d482510a02147c5f482470832130406584dd0cda049c08e927908ba01aa098c1d317d1015615483b700aa00ec098882b28120a52098c3b700aa13141db805503de34a42dc81a90cea04c45f483d90556137c9d58623038a0f2c3bf829085570c2422042a181361e920aad349109a1f1427e8715066a05548d382a11ab9023e3148bfe80bf081404740418942017c020400180024d4200ec001003903ee00082de805300a407d42638002098a153c0010b3109ee000827a854700042a8429f80520aea0f6c00103d90a7600084e685370004244429580021322149c00107390a4600083aa839b00040e640458002011208ec029023901d60008074851b0004149417b805205ea0cdc001033506b601481ac851700042164287800231da142c00128350a0e0008a6284e7000414841438052050a138c02911ad08e6000823884db00a42a2426b80521f5a133c001069509960008bfc84bb00a44fe4257805222f2129c0010cd509460008cda848700041a84241805224c211ac029134d08b60148938845700044694227800236ba112c0010481088600082ca842f000446841838052060a109c0011a91084601484f2841f00a4270420b800214ea0fdc00110210606000818083ef0004247419d805206720f9c00128c507c601488c483d3000453b41e180024dea0eac0010b9907460008880839300a444b41c78002450a064c0010191033e00080ce838b000415541c18002085a0dfc001142d06ee0008a2a8373000451c41af800228ea0d0c0011485065e0008a46831f00045014187800229520bfc00114a505de0008a0682e700a42cf416b800228620b2c0011451056e0008a26827b0004517413b800228ca095c00114e104860008a728237000450741138002296a088c00114ad043e0008a0a821b0004526410980022992083c001145904160008a6681fb000453c40f9800229f2078c00114bd03b60008a4081a7000452440c78002293a062c0011461030e0008a00817f000451f40b38002286a053c0011429028600089fe8133000450e408f80022892044c0011441021e0008a5080ff000451a407b8002282203bc00114b901be0008a5880db000453d406980022912032c001142500a6000802880873ccc77281af21e500f61698139064a3c4a01bc28b1eed0036198800c805f0e9c8a7803c804341bc1729016803b2884533834314c900360178b5900420074a448c6f001a31b4251816515d229a41c685f1184a0db49b2402f805e29a41c6804317c65224637802f14d200346368b5906c645843bd875d25aa318c3ba88370f9a008401b820d281a144461286b3225e0bcc1b587a323ae092c5d08c0f055a108c39e83ae80870df4010403780420df401b802f008a00346368b5906c6522463780b522c21ddc4258ae903fa503400e8be31c0a04e46fd8f1302f2158a01bc02f14d20034a44940d003a0e3476c402f854600860008a69291231bc61d871d001a31b45ac940d0326277200ec01d14d2152462e8b59291231bc0068c6d018211540e4401d96b2152462e801981f202ec067803a801b522400c8c3b001a03e41528be3071a00740f081d700760904415401d8a7e006461d9199001a0e3439186bb01f21b540e3803a803300641c988b4803331bc5c491a90a4e00645ac83d718ba10c464a84ab07c50066637800d040e1c7488487e30ebe318c1c692d4801b0004534400b84e609c47614009878a16ea000c0010b76006400483b101a50026005803b000216ec22d801d00ee00240068e4102f221fa00ec0010b760a9c005803b08b2112400c800d032e14943fa80fc803301dc004801902f23e6c03b82ef001200640bc90e68033003403b8e0905de390a005c077001a0064704800b05a60bb40908df88017002c00c800d003a3822005c00d0032002c0cb8e410c26010a00cc00900ee05e400c401d8002061200cc00b001200042dd800d06ce3e6c090804b05a639ec86783b1032e118a005c00d001609240378019000216ec00682a71c1238f41d884490aa6112c3fa8e388033002c0378019000216ec20390e1001601bc00c80010b76101c873800d0016092403780010b76006401b801d199e1e4c3f88407054e0fc4224844b11161fd4867401d800200349b64019800216ec07c8089006e006402b807f0ea21d243f9878d199e04f47d1401988be3cf2005c29b0546000403b800d010e0914005801d0836006200ec24500020034210829b1bae043c0048077001a337c22681768017043c08383f707f6002c3ec80c5018e00ba005c3fb003a375a004c07705460024000800d010e1084474801880130a9c004803b05460a6c2ec800100ee010c0439261225209440058363018600843158a9714fe06bc23a4021a252046c44f8d188017)) (q (ReplayFast.packedGroup 6 0x259c0e580d70e521fa408e8bcd077a002208ecbd70e3206bc2ae919b022e0c4a075c84f0eba03ac0d74103909e1d744248385032206bc553839b02e2040a08bc1af022e00645e64117836606bc5eb8aa700be13f49dc8849102e045c5e9852b01ca000c08cc54906c6185208bc1af0a7a46ec3278c7d179d044e203887e81fb033c01d40f1817200ea05ec0cf017a00ea075c0b901fd03962b188e7109e06bc3ae80b910264352028c19717aa1c6c02840e3a276447c0eb925a8197057c28740b781460b8a016c1f90059028e169811c813b04bc148408d86da039203ed21f072101de203807c80db09940f540558c7a18ec2a34049a912000a018cb5701720412001c0310006015435e861b0c42005433986cb09c500c603686cf025201b4367801500aa186c001862103de00e40e2867300ee051c0a7814d0efe070401884ad02e60124046891c806300e403b8015029a070402a81ef038a051c0a7877f00da1b3c30d80030c4219cc018858f0092194c046c30102d20c72024c1ef0072071411d80ea806302bc367801500aa07bc16984492926092404694a3009200c425d408d807201540f780af049208e437b824080ef01b43678309002901b602a861b0006188411a81ef007207142a482110db2142414681170072005402a81ef038a1884204800300da0bf49f3406d80aa0f1465880028093000c02a861b0c42005401c867303de028c3d04039802a0df40f781188057109ca38400380561b2c367800300aa07bc00a837d06f6071407b863d0072126c10c8566807307bc0e2863d01ee17cc0f98469075100ae0f78253000601540658549013a02bc24d8cdf05b5000e0018015029a02bc0c44003800601542a4801500ee0b4c024844903de01b4015809d04a602bc04681c501464f8c11b9411057e33c409384b7291a352c0188038814718340ea832d00ea49340ae408d83de31fc0e6824880db015403b81ef054e02da001c1ef0092000c38b808d01c60dcc051806d01fa14ac2ef40e380aa186c310801503de000c0468b6b09ae13c454882890776156a046c1ef0e2e01245b880a301f1000e0f78049022602346458c5516e203e46448b0303260a640fc80b902ae000c5d8408d83de01dc0898afd0092038c046806d01e2048407e81bf05321c540ab881900fd038e02a861b0c4200540f78b4f152244ec0aa81d904ae2cd2046c1ef02262bf402a80b900ee0054310861b0092038c1b6808d2276076412b89c1159e0554600408d83de005402481c511b6023411b91a0822701dc02a80150c42186c02481ef09460eec04640e39bb64ee44d58c8280ef005402481ef06c60df41bd805f00ee038c62980f118aa313c60f8b4f0a5613c415940e3809207bc38b91090fc61ef4071812d03de215c5b540e3a2121f8c3de804903de04b45b8405f8302017a03bc363002a0df402480e300ee04ac0898b47188e04c629591f28257012430689b50c520fbc098918880ef18345a68c4900ee1c4c31480dd2501038e1b180490c1a1c6c8da87e30fb61f843be87cd10ea038ca45801506f60d8c5b28c2b025632040c880b90f4606d415683b481c71834277801500922e248d480e30263504c628412d814601b4a7c80f8814702e447c80dd19061154642408d98a603c46258c55189e30340ac8b4e8093028c09480a300aa07bc35d86cf025a00541be81c5238201248af84cb07ea02341244049882e107c1018049011a0674406412d802a07bc1be81c500aa186c2be837b04c2091405181ad025a04c425886bb0a421ea46054131825a015417e867525a5028e09881ef09be04c40578055089207bc10081cd038a00541698309009e00c425d80a3004904c609882a5002904c602a86210c3604c435d81ef038a02bc09684490492337c143828d047623b428f8173002a1474290866f05a60c1400f8469172e49b4175413183de02bc02a857d0492337c1438239002a0c24099814304b2259405b412d8a7a015202fc20900be0a72066c86b251101ae067806a81470ec44174015802a2fa402a844901460fdc122812d019a00140d4412d814604a60f78252823b005417040a397d2080400a8055014602bc22481b7019b0b842dd83eb191e0332051c3b7009e06a2049d1270b11005663f80a3002a0b342c78093022f02bc202824881270154051879d0a92476200ac015022e024c224949d13e5024e09280a30f3a27cc04984730989045e02a812501461e744a640fb8f621e9c77d40a380aa045c05186210c3605cc11f88f503b204a426840a38146045c15080550cea152407d4117814607bc0e2805504a60dfc16386bd0c42186c10786cf0a1205ca051c0a30e4205f42b540fb8982045c26240a380aa02bc07d847908e2028c2ff8517291a058c1249387058e16d43838b990a32054c55440a3815e04743d2805508f211dc096824911d208f40518c8d0be24ac2051c0a3286a02dc7cd90e7181242aa096c11d015e1e940f7820109be1104a1a8518823b0154238847908ee07bc0e28c7b16d103ee05780fb023a04c414c812c826317fc0f7825f0036008c18c412d8bfe458c05781ef038a03447909353134606240e0411d81f617fc05781ef023a071469c828701a216d41008183286a268208ec1ef05321d8c08cc1cd17d103ee057805503de03ec79086b70cde) (ReplayFast.packedGroup 6 0x46bc0bd40438a7e01a400191c50862010c0cc91691231010e29f80690006029c050829f021e13e40214069814e000c050818301c2033c06086130a5e3b9a028c29901850026a448008805b05ec4714027816a1c3a004c06b0012000c472400980120e840018069010202cc0048379010206e4028802d004e090c1ed4081816201a6040800906f2009c0288719005a0d8c03491f30a562f14904829916f901a61b181b900d2064435994f90a2a212421187cd24361a440ad408180120de4028802d06c6009c05f8299011a0204076408d8e32034c05c91f301ba4b542958759178a02345be40d3837201a40ad94f901ce023442440bf80120144013802d0742000c05880ed0c522374059c317017d02c6013802d06c601448f980030d7600241d0890681032f0c9048b7a80a300b40138009053205c406980db035e07f4911875906f202340be402d830202cc004836306f22c6c028802d164d014603580090742000c18b402d883a0a64582400986c6009c00180090e3a4ab43f187bd0efa1d7c401837f2352149c02880b1123600b406f80b31646020496a91ef084602d41a0827a81bf53e403481e517d902c601380092352149c5c492ad0fc6200c3af819f0c9e4b74211808109fa13c406f80b901624b540ae40df831e122c0d040b1897212ac5f54081816606048d28b2280a30d8c01380092352149c5c4806d255a1f8c3de837f00a246ec0354051804e002438e805129f213c427c8bf320222f7a028c027087613e48088b1e805b06bc0c091610239009e0168009032e08140a3871b004e0d8c88487e30efa02c45598b290102473c47c807103961182013c027005a02c4559806d028e000c2fa933f0db6149c0288b28805b00b414c8b7e805b065c59481f901020e4c0a3922323fe1d645e385cf10d61af40714027811e06fc0138ab301620a640cb8b7f01b6023c0138ab303fe051c389808104fa0402013c147032e2ca438981330012009c49e8b7e804f04cc00480df011e065c0a383b90fc61d7c594814b028a05042ec802717de167401683d3022a2f9a013c147004e065a0a0c19703f2051c0a08bef004f093c0138be682672ca414c8147032e2dfc90483a5178d037e0cb808f1c362f8403c8ab301be415c42c82b481bf065c59481f90266051c004871b07721f8c3be80df010245bc47c41bfa0ae3c4c70d818902ea2aca058c1bf07ee00240b78147032e01b413f80b1177a0cac1dc87df0f8a0704557831b09ee2db4119859c838305bc058832b20ad02c60df8009028e1c6c0cb80b111f22ca2058c06d032e037405841bf8012065c4238be0816302c45f741ab89c61b5a0d2d14d23a903fe1db80ff0879042e1be88e481ff0edc2b081fb0215022e07f8101080e036446a4081926a065a029c81f0fe61d4409c81ab034a461c02980808023004400d808b03e106ce13f806c81630cc405841af8662098a0d4c3310545069e1988f20833b0cc40fb419b86624fb20c1c331037d06061988b2a82fb0cc45e4417386622b3a0b8c331170105a61988aa282bb0cc45f8415986622bda0abc33116e105561988b0282a70cc45d540f9866203e2069c33101a5051e1988bfa82870cc454840878662021a03fc33100fd04de1988b8e826b0cc45d8412f86622c5a096c331166904ae1988b0082530cc448441278662242a090c33115b904761988bf882330cc45d741038f4e148c7d740d18016397205dcdf121e209d470740959c36023e03780491eda09d429992a5007501ce17c8f1280df012482e401980de111c07e400980322c740398bd50662002400a808f078a06bc5eb84b908463c3a047c331011d01ce907801880132f3c1988bd7035e00240398bcb0bba02ec04a8aa7154a01e463d8bd1291e13fc9cf87ff081902565e580bb17960cc495d94fd012902ee1988bd7035e2dd406d862b28aa34ac43c8aa70ebe2c740fc88f302022f5405d810280e700241988bcf00e62a940e280b18c7a03dc11b92bd0d220f840f9859501620b144f080e50bce0342072c173058e0972039c06d00e60cc40728bd680db0cc40e24009979e01b40048aa720ae13f427b8bd5034e2f42004c06d06622f5c0d78b1d03f2415c0398bd509e22f441ef8161099a110c24f8bd30a56495c37480090b023462072c0e5257501b61988bd7035e2f2c08b806d154d045e2ee871309fe045c43d8893292a2ffa08bc7610ee60e040e792a080db2f2c036807380e6040e96d8bcc80e72c740d780bb089203f2036c33117ae01b45ea400986622c745e981930aba000c0d78bcd0a5e02ec5eb81030e3246b4a058363001201cc4d9927280e72f340d78b1d01762f4c0c98bd70e32502c0048bd109e207d41cc4009963a00240394019979a06bc00c8b1c820706bc5e98bd7179a2f3c21288210ec200b458e408f979606bc5ea84f92772213c43a8bd7011e2f3c2ee829b012a4aea072c3d3163a09945ea81af017203ac5e783df01ca2f42075c4a524490396278867f09b2073c0154095963a0f4c5ea8bd7035e0994001880109f223cc2ee80790dda2a9c05c802b039e025426c85270a562f448a680ea812b2f541328003012a039408c8bcc81d74f445e94073963a2a9c075934880132a9c5eb8719033605d42b4855d0012040c08b8bbe80132a9c0d78079179601cc09a813712c6))) (q (q (ReplayFast.packedGroup 6 0xce1068025016e033c07840278e4600942ae800302d20dd48f9852b10722a7a012c04500da00cc2ae800302d601344258777109a1dbc0048375004a128c021802706764d52012cc7f0aba000c019816b00fe1c4c1bc81bb20ae3aec19d832f027a010c0128164809b01fc3898a98808b01fc389816b008a01b42ae8003021604f415b8ebb0375011627c84fd020e504c021403389f213c427e8107018a49bc021402b89fa150200fc033076e01147f8801f00564d14004404580920edc0158009014a011400f899e808b00cc12383c5014100ce0228003006600ec06889250d3a0242022d119005900fe07d905680670edc0528009005700ac5cc402d800a01b2015c01f105500a6024808304de0bc44b54023809201a402780b28037010c90480068033050c0218bb3151d004e1569152800b0124019800500261cc482b869b0092018487882751199004e0028c7f049201c404a8033000a1a8434e8028800b00cc0249003048e00cc00c804900260014015801b0d3a02ec2038ec5217a09d47c7401b8046004c0a6801900660a64123802d034e125400d80050056012410d80d3007e03040ea807500f2399c748804709d900fe02480808057012470d9057080e25da002c02d18fe0012011c02d034e1254009801b048e0064004890d0eb6101c00f401b85fa00aa009c02d092a069c1238033003231fc034834d198a0984009801b00460b449c385430092114c5fb4033805a00cc24a803f038e02fc8e4403f806631fc01f804d03360a4a01fc0330c06091c00c81b70426332a019c01918fe00cc01f92a500aa14c201fc01911d200ce00c8033007e07b4056403f803213d427c828b053231fc03892a5008a025407780a90a62018c38286f7251647548a0842f06663052019c04903da30a2018c4ff20ad00b6024899f005a071c028402d80920e52015c28f18fe0d342418260805301244438fac80330a6400c40258a92069200ec37d00110066012806f003200a413b822b004a0e5c2a4948900be00c45c49489006213c426b8049016a121424087e30f7a00343898c7f079a007490580b916a62a245aa88c301ee00aa00ed489003a00b4141402ba2560da2014c0fd0a92012463f803b005211ec14291c70a6100a6a44802b00764c942dd80ab00320e0c00686130c220094389805f03a24a9434187e30f7a1d7c01f8503006644d4029920b00523182029c10505121a04141403380660efc3f788430fe61d44024859118520b5c02e853500a6022c03b403f98fe18046a5801d052e03540ee402b803252240128c7f11861a448e0802b020a042422a808880570034a44805f0d061f743d587e30ebe1df41258713005231ac59e8b57032609e40da8cbd007e0e0c3098611165a00ec99285bb00a6117a014c613105a135ca388b2d0076036499280590b750066a44800d0c2609fc0888019187200a434891c1186e2d0c10b852b007647cc237925c805304441889489187200343898c7f186600a406e8629043e13c44ae816100561a4c10b80eb0202484c1e982330eb2110c692881705ea30dc28391ca8057522461c8111001a085c1ac4029a91200340888c331872037410b802a804b09fc02d80250051034e02490b918b23e2a068c0490df102063e4882e8097012c149400b8092002c04082771f19032618082d50011030e0248495057102b60248d23015a0172060cc7f270e062c646801b1976059a05fc34d00d102f60248f7d1d4a09d483d40b78afa0722010c223004102ce18a896a8163000480140a782063dd4039906e81430d9c035408d845a0022040c0d11d4901a6182806880f74464036406b808e0382027c06b064a083411281610096032406780390e4615f42a4804f238e0b9a035c37d00c9013e1db83c5009d01a67ae800880cb071c8928003072901463a083090011003ea44800306f21af40009120800f011ca4480650256050c0aa8003008602e40c9852b08aa0484003815901ba0144684400782aa000c243804301721154090852b0326081c094812701c21524028836522c234248e8917f02e61dd406b80d9000e1f5435987a323c620dc3858cc90a26203c08f800e80cb52240aa8003008e0384021853d00ca048438e814301720dcca2987e30ebe4b540ac91bb091a05cc00684f90dc5019602380e12912000c391831680a30db415b8172808f010c22480bc8087028402180e1019e030401d4043a912029c023807b0086239c050404380860194050852b2912029a023c0a1008601940c9818324ca000c053871929f221243e6854906ca05dc359836d24360142021d4890086000c0508183054a14fc30a914d00f60d8c8db87e30f7a011c471820a808f060c05387190142099c2b440438a7e01a40c180a104ce029c001806b023618a4479810f078a010c308857d0892020434f84c30d8606649fa8151008e396c8c38de4810314fc03481830142099c053800300d6046c31488f3021e02042be800906ea12ac1058b89027e01ea040c3c5117215f429f8003192a0d0425984ab03a21cb2035c53f00d200240508267014e060c14f810f11e60dc4315805100f5010e29f80690afa0024053806b02360a7c8e287832376010c08781d703c614dc0e884f9016d01ae29f80690d760284004837504ce029c0c184ef136a01ec105872311c6) (ReplayFast.packedGroup 6 0x3400484a3074a055c02e84f9008a415c197812c8007002c003800500020024251800f074a0174022801316ae2ce45978207000647fa009c007000a515427c886f019a2cfa007c00b0012128c00380050002415c5d9832f074a2ccc02e80448013001c002801700260062001c32f27650006005911900060004122800b003a1c8c02082b70011000600580270016000c00e800f0c2a181c00088cc801f002c001801d0016018c007870e8027036c003801317661c5427d800c80272d5c6958156801752240018015002605bc0d98025003e091c122818d031231cc01685e7001600cc0af88f500ca014404e403380ae001c19c8944804b00b4009809b0a99005600980330059004e009801500aa5224003805e8027522400a8003005a02bc0d98c7f17d2007c2f385e300260094029804700b626cc01f8060808f012c029816700b60232009c367176a01aa005c3f7012a00ec023803500162542002c0050025011616980448017002c07f400983560022033c2d301e90196169832680c709fc2af406187fa002202fc2d30851017613f812280b70f94009405985a627c202bc2d3092d015616981e080a7004c9f1800880a30954009404d84fe096a025c2fd0011011e0058f68807f053c004403d8016396201dc00b1ee900e60058f44806f002c7ab403580163ce2014c00b1eed00960ea800700cd00860128f12802b3db4005c015019e002a00ac0290029002e0248be9015e007c00587f700710056224803a8017012401c8449019e00d400a82d30052063411487930fe200e401080290016412c85c869d2179002e005801505a6117c01485ba801700a401f8047048a00dc13f8035002a0b4c8cf878b09b6002c2dd840720ae3f1c01e902c806f002c06483f7002a01b40d483a106ee00dc0ef8096808f00a4026403f805202bc0db403b8076005201ec057061a08c201cc015005200ea01bc5bb080e2be2010d4d325fa21fa00ac009006e005401c804f004100e6004800b05aa002401b80150042002c0578325038e024a01bc00b1eb90086005832904ea0082005c00b0053007c5f4400b807200141fb800b0012012401b80af0052012a005c037007200141fb804905a602bc22f8029001500e601e8125006e011c5f4803900120b341648015007e163c2c3806d02da003c1fb809f181225ea01cc03d006e02bc169806d00ca00e40d1818d04521e4c3f880af0e1e027c0a492fd0017002c05e404b813e0bbc4bd404797d2091401b806d0072010689d89b328ad00fe1748d0320f900f60288037806e0bf401e839f074203d401b804f006e0bf400480a312d60bbc041403d806e0bf400480a318e200f43ce80b1098100f601b8be918e20914016806d0bce178c01b80af0c064e1c17e837f01ca03cc1584037807e00f402480410012058c01b404180920634057804105a608a43c987f125ea16ea01fc0af009600241408047080e00fa025c03d009616ea026c0af11d1012e16983b10892033a023c7a700e63bfa01ec04705a61e9c00a803c808f01242dd80470762044c22f4047815e1fdc1d840378f4e3c4c17c8036807b029c78982f904ea3a8a01dc2d30309006e14c801a80530634067844918fe01440e384370b2e079c183843900ae05e404240278532004a003c0f10006001c00091c6800f009c067800700da00a463f8293078e2ed2014cc7f0095001e057802906fa00240138299000e04e4009836300061c8c05c8c7f03f209242f185e704d6149c10a81bc8053000c391802718fe1b5c35c86b7035a0922013c0b9005a000c002803b0e46009c1be8009009e20aa013c6d70d7215fa011c7230c2a1b541be86b70012008c6bb8029059d006e0368007804e000c00387af074a128c091800901361e947f8804f251e02ca003c0270006001c547806b0006004c00d84331599001e003804300d61c8c00982210e322ecc92091730a4e0d94278810b078a01f401e9209062e2b2a01ec36518fe010c5468a85270e47fc4a393b28067504c0044027804e248402340278e4e49948ba80e0802701ec0094025a0ae05d404a401380da004c00182b6802700940199489004e1ebc25180090246004c09d8b15017201145c3803d065e0abc7f8804f251e3a22022c00918fe057c06583270053089c014403da91200cc0128027002604d45cf85dd0946048c3d78009041a01245c3832f055e4f141138213009e0b2478f8fcd202e4054134801f048e4bcc7b54027a912009c5504025804e522409a813b006600945cf85dd09fe045c19d8b1500120db41be80c321150096019802729122c541b680030e46009436b86990d721adc0d64025804e522409d8b15017205bc1be8009004a0cec09c8949007a3c4c958928f065100cea448b8d004f004c03640258a820022009c55d0006004c00487af004a042c03540258026002427e837d0e461574001810b056e1b5c0678981185d004e0158025004e29fc39184a3074a04bc1b18b0918fe00cc588845710921f340098b130aba000c41c4013832a1acc949834900262c1a019c12f24de4e1c58581c3160d009e012802709460e94091803309460d8c1d2871501720114026811925860b6427c815324de0032026c3a509460d8c0228c7f0aba000c8f985270a5606945c2832f03864f145ce804f1fe1011609b81311715)) (q (ReplayFast.packedGroup 3 0x19c0744005a912002c00280030002001c82b80150086128c1d2805d0032005c0bf40198016000c0028001000e415c00a8043074a128c02e84f9030e005e1268038802b00ac27f8104800f002c002800300020cec197804309460e9402e8045018e043424980988007002c88c80030002001c00a81570056004a00ac00b0e26001c00180490002009c00980db0c5605bc0ff833b0766008415b81b100b2152402680228027006c005400f8016023c1fb804918fe000401d8035005209243078611043a08bc00f897b12d600f44bb839f0742019c0178665006d000ea44800280130cec01840038016001400080070006) (q (ReplayFast.packedGroup 2 0x2482b801302de44640ce40018016446400580050012004c010804f000200ac01390570006001c00780c680130014000833b0025001e0018c7f270e07a2002c003000a001ca4480f8800f002c002800d0006012463f800109f2002482b8043065e08342518011010e0e849c384130f4a454c1c3804f048e) (ReplayFast.packedGroup 0 0x2c00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29468 : (runProg 6 (evenMask 217) (s29468,get4 s29468 0) p29468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h60 h78 h82 h84 h86 h88 h92 h104 h106 h108 h122 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z7481 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4736,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1827,Z5595,Z1827,Z1827⟩,⟨(R u113 Z2738 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3847,(R (R Z7698 u40 40) u104 104),(R Z165 u20 20)⟩,⟨(R Z1150 u24 24),(R Z4907 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1974 u104 104),Z5828,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z6940,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4100,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),Z5048,(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨(R Z2264 u42 42),(R Z6194 u82 82),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3255 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z590,Z4428,Z590,Z590⟩,⟨Z1553,Z5428,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7246 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3688,Z7589,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5663,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z2796 126),(R Z6827 u92 92),(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,Z7739,(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),Z4962,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2095,(R Z5982 u92 92),Z2095,Z2095⟩,⟨(R u60 Z3091 60),(R Z6980 u92 92),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u92 92),(R Z5106 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z6244,Z2344,Z2344⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7127 u122 122),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4494,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u88 Z1647 88),Z5470,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2542 49),Z6594,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R Z7641 u92 92),(R u1 Z44 1)⟩,⟨Z969,Z4818,Z969,Z969⟩,⟨Z1919,Z5720,Z1919,Z1919⟩,⟨Z2859,(R (R Z6867 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u22 Z267 22),Z4000,Z7774,(R u22 Z267 22)⟩,⟨Z1265,Z4987,Z1265,Z1265⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6030,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3163 127),(R Z6996 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4326,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1447,(R Z5135 u78 78),Z1447,Z1447⟩,⟨(R u126 Z2382 126),Z6338,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,(R Z7186 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z726 15),Z4542,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),Z5522,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2607 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3566,Z7351,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7674 u92 92),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z4859,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1947 u40 40),Z5764,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6909 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4040,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u15 Z315 15)⟩,⟨Z1295,Z5013,Z1295,Z1295⟩,⟨Z2231,(R Z6098 u122 122),Z2231,Z2231⟩,⟨(R u63 Z3232 63),Z7025,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4376,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R Z5161 u78 78),Z1499,Z1499⟩,⟨(R Z2475 u40 40),(R Z6454 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3399,(R (R Z7222 u82 82) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,Z5547,Z1797,Z1797⟩,⟨(R u84 Z2680 84),(R Z6710 u122 122),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3617,(R Z7432 u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7569 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z4740,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1834,Z5603,Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3858,(R (R Z7714 u40 40) u104 104),(R u84 Z173 84)⟩,⟨Z1155,(R Z4911 u78 78),Z1155,Z1155⟩,⟨Z1990,Z5857,Z1990,Z1990⟩,⟨(R u127 Z3061 127),(R Z6959 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4109,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R Z5090 u78 78),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2304,(R Z6202 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3259 127),(R Z7095 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4446,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5440,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z7597,(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z4800,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,Z5676,Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z6836,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3898,(R Z7747 u122 122),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),Z4969,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2108 u42 42),Z5994,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3124,Z6984,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),(R Z4160 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5111 u78 78),Z1393,Z1393⟩,⟨Z2350,(R (R Z6268 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3317,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z683,Z4514,Z683,Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5495,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3527,(R (R (R Z7286 u82 82) u108 108) u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7648 u92 92),(R u65 Z65 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4823,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1924,Z5728,Z1924,Z1924⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6883 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4008,(R (R Z7780 u40 40) u104 104),(R (R Z294 u78 78) u86 86)⟩,⟨Z1282,Z4993,Z1282,Z1282⟩,⟨(R (R u106 Z2187 106) u122 122),Z6050,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u126 Z3211 126),Z7003,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z499,Z4334,Z499,Z499⟩,⟨Z1470,(R Z5142 u78 78),Z1470,Z1470⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6406,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3352,(R Z7192 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4556,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1752 106),Z5529,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2622 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,(R (R Z7381 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R (R Z7681 u92 92) u108 108) u122 122),(R u65 Z128 65)⟩,⟨(R u22 Z1083 22),Z4865,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1956,Z5776,Z1956,Z1956⟩,⟨(R u49 Z2930 49),(R Z6914 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4068,(R (R Z7827 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1299,Z5018,Z1299,Z1299⟩,⟨(R Z2238 u108 108),(R Z6124 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),Z7034,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4380,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1505 22),(R Z5179 u78 78),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2479 u40 40),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3420,(R (R Z7228 u82 82) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),Z4636,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z5556,Z1808,Z1808⟩,⟨(R u84 Z2692 84),Z6721,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3632,(R Z7439 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7573 u92 92) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4745,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1848,Z5619,Z1848,Z1848⟩,⟨(R u22 Z2766 22),(R Z6781 u92 92),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3863,(R Z7724 u108 108),(R u84 Z181 84)⟩,⟨(R u88 Z1161 88),(R Z4918 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2002 u40 40),(R (R Z5927 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z3073 60),(R Z6966 u108 108),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4134 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1349,(R Z5096 u78 78),Z1349,Z1349⟩,⟨Z2317,(R Z6210 u82 82),Z2317,Z2317⟩,⟨Z3264,(R Z7107 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z4470,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5454,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6558,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R Z7622 u122 122),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z4807,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,Z5708,Z1899,Z1899⟩,⟨(R u127 Z2837 127),(R Z6843 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3974,(R (R Z7752 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1239,Z4974,Z1239,Z1239⟩,⟨(R u106 Z2115 106),(R (R Z6004 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3139 63),Z6988,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4174 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z5118 u78 78),Z1400,Z1400⟩,⟨(R (R Z2369 u42 42) u62 62),(R Z6302 u92 92),(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨Z3323,(R (R (R Z7157 u40 40) u104 104) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z690,Z4522,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5503,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,Z7294,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7656 u92 92),Z88⟩,⟨Z1049,Z4835,Z1049,Z1049⟩,⟨Z1932,Z5743,Z1932,Z1932⟩,⟨Z2886,(R (R Z6894 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4018,(R (R Z7799 u40 40) u104 104),(R (R Z298 u78 78) u86 86)⟩,⟨Z1287,Z5002,Z1287,Z1287⟩,⟨Z2193,Z6066,Z2193,Z2193⟩,⟨(R u126 Z3219 126),Z7010,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4348,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1480,(R Z5148 u78 78),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6422 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R Z7199 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z738 15),Z4572,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1761,Z5536,Z1761,Z1761⟩,⟨(R u113 Z2633 113),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,Z7421,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7688,Z141⟩,⟨(R u22 Z1093 22),Z4879,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1960,Z5791,Z1960,Z1960⟩,⟨(R u113 Z2955 113),Z6921,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4078,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u79 Z341 79)⟩,⟨Z1304,Z5025,Z1304,Z1304⟩,⟨(R u60 Z2248 60),(R (R Z6144 u40 40) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 Z3247 63),(R Z7040 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,Z4400,Z567,Z567⟩,⟨Z1512,(R Z5187 u78 78),Z1512,Z1512⟩,⟨(R Z2504 u104 104),(R (R Z6474 u92 92) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3437,(R (R Z7234 u82 82) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1814,Z5563,Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6730 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7451,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R (R Z7577 u92 92) u122 122),(R u65 Z23 65)⟩,⟨Z811,(R Z4753 u78 78),Z811,Z811⟩,⟨(R (R Z1866 u104 104) u108 108),Z5654,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u126 Z2781 126),(R (R Z6811 u40 40) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3870,(R Z7732 u122 122),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4956,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2027 u104 104),(R Z5964 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u60 Z3085 60),(R Z6972 u92 92),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4142 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1364,(R Z5102 u78 78),Z1364,Z1364⟩,⟨Z2326,(R Z6226 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3272 63),(R Z7116 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,Z5464,Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R Z7270 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),Z4814,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1906,Z5713,Z1906,Z1906⟩,⟨(R u127 Z2849 127),(R (R Z6856 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3990,(R Z7761 u108 108),(R u22 Z261 22)⟩,⟨Z1259,Z4980,Z1259,Z1259⟩,⟨(R u106 Z2167 106),Z6018,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6992,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z471,Z4316,Z471,Z471⟩,⟨(R u60 Z1407 60),(R Z5128 u78 78),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z2376,Z6314,Z2376,Z2376⟩,⟨Z3327,(R (R Z7176 u82 82) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z694,Z4536,Z694,Z694⟩,⟨Z1724,Z5512,Z1724,Z1724⟩,⟨(R u113 Z2573 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3553,(R Z7320 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u1 Z92 1)⟩,⟨Z1069,Z4850,Z1069,Z1069⟩,⟨Z1942,Z5756,Z1942,Z1942⟩,⟨(R u88 Z2900 88),(R (R Z6905 u82 82) u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z305 15),Z4032,(R Z7817 u122 122),(R u15 Z305 15)⟩,⟨Z1291,Z5007,Z1291,Z1291⟩,⟨Z2214,(R (R Z6076 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u126 (R Z3226 u122 122) 126),(R (R Z7018 u40 40) u104 104),(R u126 (R Z3226 u122 122) 126),(R u126 (R Z3226 u122 122) 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4356,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R Z5154 u78 78),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6438,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R Z7216 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4590,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,Z5542,Z1787,Z1787⟩,⟨Z2647,(R (R Z6688 u108 108) u122 122),Z2647,Z2647⟩,⟨Z3613,(R Z7425 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z7694,Z159⟩,⟨(R (R u22 Z1097 22) u24 24),Z4891,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1970,Z5807,Z1970,Z1970⟩,⟨(R u60 Z2980 60),Z6935,(R u60 Z2980 60),(R u60 Z2980 60)⟩⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,⟨Z1308,Z5042,Z1308,Z1308⟩,⟨(R u60 Z2259 60),(R Z6174 u82 82),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u127 Z3251 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z585,Z4408,Z585,Z585⟩,⟨(R u126 Z1530 126),Z5422,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2511 49),(R (R Z6490 u92 92) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3454,(R Z7238 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),Z4698,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1820,Z5578,Z1820,Z1820⟩,⟨(R u113 Z2727 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,(R (R Z7470 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,Z7486,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4737,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z6753 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3848,Z7706,(R Z166 u20 20)⟩,⟨(R Z1151 u24 24),(R Z4908 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1975,Z5829,Z1975,Z1975⟩,⟨(R u63 Z3037 63),(R Z6941 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4104,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5051,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2295,(R Z6196 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z7070 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4432,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5432,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6516 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R (R Z7247 u82 82) u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R (R Z7590 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4759 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨(R Z2802 u86 86),(R (R Z6828 u92 92) u122 122),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R (R Z7741 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4963,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2096,(R Z5984 u92 92),Z2096,Z2096⟩,⟨(R u60 Z3094 60),(R (R Z6981 u92 92) u122 122),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4154 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1389 u92 92),(R Z5107 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,(R Z6248 u92 92),Z2345,Z2345⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7136 u122 122),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z677,Z4498,Z677,Z677⟩,⟨(R Z1655 u92 92),Z5475,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2543 49),(R Z6598 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R (R Z7642 u92 92) u122 122),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4820,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1920,Z5721,Z1920,Z1920⟩,⟨Z2860,(R (R (R Z6868 u40 40) u104 104) u122 122),Z2860,Z2860⟩⟩,⟨⟨Z269,Z4002,(R Z7775 u122 122),Z269⟩,⟨Z1268,Z4988,Z1268,Z1268⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6034 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3164 127),Z6999,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z488,Z4328,Z488,Z488⟩,⟨Z1452,(R Z5138 u78 78),Z1452,Z1452⟩,⟨(R u106 Z2385 106),(R Z6346 u122 122),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3337,(R Z7189 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z727 15),Z4543,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u42 42),Z5524,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2609 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,(R (R Z7355 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R (R Z7678 u92 92) u108 108),(R u65 Z118 65)⟩,⟨Z1075,Z4862,Z1075,Z1075⟩,⟨(R Z1948 u40 40),Z5765,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4052 u78 78),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z317 15)⟩,⟨Z1296,Z5015,Z1296,Z1296⟩,⟨Z2235,(R Z6102 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3234 63),(R Z7028 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4377,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5162 u78 78),Z1500,Z1500⟩,⟨(R Z2476 u40 40),(R Z6456 u92 92),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3412,(R Z7225 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),Z4630,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,Z5548,Z1798,Z1798⟩,⟨(R u84 Z2683 84),(R Z6714 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3618,(R (R Z7433 u92 92) u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R Z7570 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),Z4741,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1838,Z5604,Z1838,Z1838⟩,⟨Z2750,(R (R Z6759 u82 82) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z175 84),Z3859,(R (R Z7715 u40 40) u104 104),(R u84 Z175 84)⟩,⟨(R u88 Z1156 88),(R Z4912 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1998 u40 40),Z5863,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3062 127),Z6960,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,Z4111,Z390,Z390⟩,⟨Z1341,(R Z5092 u78 78),Z1341,Z1341⟩,⟨Z2312,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3260 127),Z7096,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4448,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5449,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R (R Z7252 u82 82) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R Z7604 u122 122),(R u65 Z32 65)⟩,⟨Z917,Z4801,Z917,Z917⟩,⟨Z1894,Z5683,Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z6837,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3915,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4970,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2110 106),Z5998,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3136 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4168 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5112 u78 78),Z1395,Z1395⟩,⟨Z2352,(R Z6292 u122 122),Z2352,Z2352⟩,⟨Z3318,(R (R Z7154 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z684,Z4516,Z684,Z684⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6618,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R Z7290 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7650 u92 92),(R u65 Z66 65)⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨Z1929,Z5729,Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6884 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u78 78),Z4012,(R (R (R Z7781 u40 40) u104 104) u122 122),(R Z295 u78 78)⟩,⟨Z1283,Z4997,Z1283,Z1283⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6058,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u126 Z3212 126),(R Z7004 u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u106 Z500 106),Z4336,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1471,(R Z5143 u78 78),Z1471,Z1471⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨Z3353,(R Z7193 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),Z4558,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1753 106),Z5532,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2623 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3581,(R (R (R Z7382 u40 40) u104 104) u122 122),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7682 u92 92),(R u65 Z129 65)⟩,⟨(R u22 Z1084 22),Z4871,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1957,Z5779,Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R Z6915 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4070,(R (R Z7828 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1301,Z5021,Z1301,Z1301⟩,⟨(R Z2240 u108 108),Z6130,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3240 63),(R Z7035 u122 122),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4384,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R Z5180 u78 78),Z1506,Z1506⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6467 u40 40) u92 92) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3432,(R (R Z7229 u82 82) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),Z4638,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5560,Z1809,Z1809⟩,⟨(R Z2694 u124 124),(R (R Z6724 u40 40) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3633,Z7442,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7574 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4746,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1854,Z5621,Z1854,Z1854⟩,⟨(R u22 Z2769 22),Z6782,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u84 Z183 84),Z3864,(R Z7725 u108 108),(R u84 Z183 84)⟩,⟨(R u88 Z1162 88),Z4952,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2015,(R Z5951 u122 122),Z2015,Z2015⟩,⟨(R u60 Z3079 60),Z6969,(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4136 u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1355,(R Z5097 u78 78),Z1355,Z1355⟩,⟨Z2318,(R (R Z6214 u82 82) u108 108),Z2318,Z2318⟩,⟨(R u63 (R u60 Z3269 60) 63),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4472,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u113 Z2533 113),(R Z6566 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R (R Z7260 u82 82) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7625 u108 108),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4809,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,Z5709,Z1900,Z1900⟩,⟨(R u127 Z2840 127),Z6846,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3976,(R (R (R Z7753 u40 40) u104 104) u122 122),Z244⟩,⟨Z1242,Z4975,Z1242,Z1242⟩,⟨(R u106 Z2116 106),Z6006,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),Z6989,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4176 u78 78),Z459,Z459⟩,⟨(R u60 Z1401 60),(R Z5123 u78 78),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R Z2370 u42 42),(R Z6303 u92 92),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3324,(R Z7165 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z691,Z4524,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5509,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,(R Z7295 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u1 Z89 1)⟩,⟨Z1063,Z4839,Z1063,Z1063⟩,⟨Z1933,Z5744,Z1933,Z1933⟩,⟨(R u88 Z2889 88),Z6899,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4026,(R (R Z7800 u40 40) u104 104),(R (R Z299 u78 78) u86 86)⟩,⟨Z1288,Z5003,Z1288,Z1288⟩,⟨Z2197,Z6070,Z2197,Z2197⟩,⟨(R u126 Z3223 126),Z7014,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1481,(R Z5149 u78 78),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6423 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R Z7200 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z739 15),Z4574,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6656 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3594,(R Z7422 u122 122),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z146,Z3828,(R (R Z7690 u40 40) u104 104),Z146⟩,⟨(R u22 Z1094 22),Z4880,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1967,Z5792,Z1967,Z1967⟩,⟨(R u113 Z2956 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4080,(R Z7844 u108 108),(R u79 Z343 79)⟩,⟨Z1305,Z5026,Z1305,Z1305⟩,⟨Z2249,(R Z6152 u108 108),Z2249,Z2249⟩,⟨(R u127 Z3248 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,Z4402,Z579,Z579⟩,⟨(R u22 Z1514 22),Z5419,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6476 u92 92) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3439,(R (R Z7235 u82 82) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z757 79),Z4684,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,Z5572,Z1815,Z1815⟩,⟨(R u49 Z2713 49),(R Z6731 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3641,(R (R Z7454 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7583 u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4754 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1867 u104 104),Z5655,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z2787 126),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3875,Z7733,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4957,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2028 u104 104),Z5970,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u60 Z3086 60),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4144 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5103 u78 78),Z1366,Z1366⟩,⟨Z2329,(R (R Z6230 u82 82) u122 122),Z2329,Z2329⟩,⟨(R u63 Z3273 63),(R (R Z7121 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),Z5467,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R (R Z7638 u92 92) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z4815,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1907,Z5714,Z1907,Z1907⟩,⟨(R u127 Z2850 127),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z3994,(R (R Z7762 u108 108) u122 122),Z262⟩,⟨Z1260,Z4981,Z1260,Z1260⟩,⟨(R u106 Z2169 106),Z6022,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6993,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4318,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u60 Z1410 60),(R Z5129 u78 78),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u126 Z2377 126),(R (R Z6322 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,(R Z7177 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z695,Z4538,Z695,Z695⟩,⟨(R Z1733 u42 42),Z5516,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2594,(R (R Z6638 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3555,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),Z4851,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨(R u88 Z2903 88),(R Z6906 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4034,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z308 15)⟩,⟨Z1292,Z5008,Z1292,Z1292⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u126 Z3227 126),(R (R Z7019 u40 40) u104 104),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u79 Z539 79),Z4358,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1495,(R Z5157 u78 78),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6442,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,(R Z7218 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),Z4600,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,Z5543,Z1788,Z1788⟩,⟨(R u60 Z2652 60),(R Z6698 u122 122),(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3614,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,Z7695,(R Z162 u20 20)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4895,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z1971 u104 104),Z5808,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2990 u42 42) u62 62),Z6936,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R Z374 u24 24),Z4088,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1314,Z5043,Z1314,Z1314⟩,⟨Z2260,(R Z6182 u82 82),Z2260,Z2260⟩,⟨(R u127 Z3252 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z586,Z4412,Z586,Z586⟩,⟨(R u126 Z1533 126),Z5423,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2514 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,(R Z7240 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1821,Z5581,Z1821,Z1821⟩,⟨(R u113 Z2731 113),Z6744,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,(R (R Z7471 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7567 u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4738,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1832,Z5599,Z1832,Z1832⟩,⟨(R u113 Z2743 113),(R Z6754 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3849,Z7710,(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),(R Z4909 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1976 u104 104),Z5832,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3056 127),Z6943,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4106,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z5088 u78 78),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2300,(R Z6198 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4436,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5438,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6530 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R Z7248 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z7591,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z5669,Z1873,Z1873⟩,⟨Z2806,Z6829,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3886,Z7742,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4966,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2104 u42 42),Z5990,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u60 Z3095 60),Z6982,(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1390 u92 92),(R Z5109 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,(R (R Z6265 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3298 127),Z7137,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z678,Z4500,Z678,Z678⟩,⟨Z1659,Z5477,Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3522,(R (R Z7284 u82 82) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4821,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1922,Z5722,Z1922,Z1922⟩,⟨(R Z2880 u40 40),(R Z6876 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z277,Z4004,(R (R (R Z7777 u40 40) u104 104) u108 108),Z277⟩,⟨Z1273,Z4991,Z1273,Z1273⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6042,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3165 127),(R Z7000 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4330,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1465,(R Z5139 u78 78),Z1465,Z1465⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6402 u92 92),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3341,(R (R Z7190 u82 82) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z728 15),Z4544,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1749 106),Z5527,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2610 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z7363 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R (R Z7679 u92 92) u108 108),(R u65 Z126 65)⟩,⟨(R u22 Z1081 22),Z4863,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1950 u40 40),Z5774,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6911 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4062,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u15 Z318 15)⟩,⟨Z1297,Z5016,Z1297,Z1297⟩,⟨(R Z2236 u108 108),Z6118,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7029 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4378,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1502 22),(R Z5168 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2477,(R Z6458 u92 92),Z2477,Z2477⟩,⟨Z3417,(R (R Z7226 u82 82) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),Z4632,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,Z5554,Z1799,Z1799⟩,⟨(R u84 Z2686 84),Z6716,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3619,Z7434,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z790 79),Z4742,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1843 u40 40),Z5605,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2753,(R Z6762 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u84 Z177 84),Z3860,(R (R Z7716 u40 40) u104 104),(R u84 Z177 84)⟩,⟨(R u88 Z1158 88),(R Z4915 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1999 u40 40),Z5878,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3063 127),Z6962,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4130 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,(R Z5093 u78 78),Z1343,Z1343⟩,⟨Z2314,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3261 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4452,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5450,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7255 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z34 65)⟩,⟨Z934,Z4803,Z934,Z934⟩,⟨Z1896,Z5698,Z1896,Z1896⟩,⟨(R u63 Z2826 63),Z6839,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3918,(R (R Z7750 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1235,Z4971,Z1235,Z1235⟩,⟨(R u106 Z2112 106),(R (R Z6002 u40 40) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3137 63),Z6986,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4170 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R Z5116 u78 78),Z1397,Z1397⟩,⟨Z2357,Z6298,Z2357,Z2357⟩,⟨Z3320,(R (R Z7155 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z688,Z4518,Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6622,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R (R Z7291 u82 82) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R (R Z7651 u92 92) u122 122),(R u65 Z68 65)⟩,⟨(R u22 Z1025 22),Z4828,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,Z5739,Z1930,Z1930⟩,⟨(R (R Z2884 u24 24) u40 40),Z6886,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z296 u86 86),Z4014,(R Z7789 u108 108),(R Z296 u86 86)⟩,⟨Z1285,Z4998,Z1285,Z1285⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R u126 Z3217 126),Z7007,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u106 Z501 106),Z4338,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1478,(R Z5144 u78 78),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6414,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z734 15),Z4560,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1755 106),Z5533,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2624 113),(R (R (R Z6650 u40 40) u104 104) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,(R Z7411 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7685 u92 92),(R u65 Z130 65)⟩,⟨(R u22 Z1085 22),Z4872,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1958,Z5780,Z1958,Z1958⟩,⟨(R u113 Z2952 113),(R (R Z6916 u82 82) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4072,(R (R Z7830 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1302,Z5023,Z1302,Z1302⟩,⟨Z2241,(R (R Z6142 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3241 63),(R Z7036 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z562,Z4388,Z562,Z562⟩,⟨(R u22 Z1508 22),(R Z5183 u78 78),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6468 u40 40) u92 92) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3433,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z753 79),Z4676,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5561,Z1812,Z1812⟩,⟨Z2700,(R Z6726 u108 108),Z2700,Z2700⟩,⟨Z3635,(R (R Z7446 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7575 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4747,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1860,Z5639,Z1860,Z1860⟩,⟨(R u22 Z2772 22),(R (R Z6786 u40 40) u104 104),(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨(R u84 Z184 84),Z3866,(R (R Z7726 u108 108) u122 122),(R u84 Z184 84)⟩,⟨Z1171,Z4953,Z1171,Z1171⟩,⟨(R Z2024 u104 104),Z5954,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u60 Z3082 60),(R Z6970 u122 122),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨Z406,(R Z4138 u78 78),Z406,Z406⟩,⟨Z1356,(R Z5098 u78 78),Z1356,Z1356⟩,⟨Z2319,(R (R Z6216 u82 82) u108 108),Z2319,Z2319⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7112 u92 92),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4476,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z5460,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6568 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7263 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R (R Z7626 u108 108) u122 122),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4810,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1901,Z5711,Z1901,Z1901⟩,⟨(R u127 Z2846 127),(R (R Z6849 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,(R Z3978 u78 78),(R Z7754 u108 108),Z247⟩,⟨Z1247,Z4976,Z1247,Z1247⟩,⟨Z2121,(R Z6010 u108 108),Z2121,Z2121⟩,⟨(R Z3149 u62 62),Z6990,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z460,(R Z4178 u78 78),Z460,Z460⟩,⟨(R u60 Z1404 60),(R Z5124 u78 78),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R (R Z2373 u42 42) u62 62),Z6307,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3325,(R (R Z7166 u108 108) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z692,Z4532,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3542,Z7296,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z90 1)⟩,⟨Z1064,Z4845,Z1064,Z1064⟩,⟨Z1934,Z5747,Z1934,Z1934⟩,⟨(R u88 Z2892 88),(R Z6902 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z300,Z4028,(R (R Z7801 u40 40) u104 104),Z300⟩,⟨Z1289,Z5004,Z1289,Z1289⟩,⟨Z2198,(R (R Z6074 u40 40) u104 104),Z2198,Z2198⟩,⟨(R u126 (R Z3224 u122 122) 126),(R Z7015 u122 122),(R u126 (R Z3224 u122 122) 126),(R u126 (R Z3224 u122 122) 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4352,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,(R Z5151 u78 78),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6424 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3373,(R (R Z7201 u82 82) u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4576,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,Z5538,Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z6678 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7423 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z152,Z3829,Z7691,Z152⟩,⟨(R u22 Z1095 22),Z4889,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1968,Z5802,Z1968,Z1968⟩,⟨(R u113 Z2958 113),Z6933,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4082,(R Z7846 u108 108),(R u79 Z344 79)⟩,⟨Z1306,Z5030,Z1306,Z1306⟩,⟨(R u60 Z2250 60),(R Z6166 u122 122),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3249 127),(R Z7042 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z580,Z4404,Z580,Z580⟩,⟨(R u22 Z1517 22),Z5420,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2509 49),(R Z6482 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R (R Z7236 u82 82) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨Z1817,Z5573,Z1817,Z1817⟩,⟨(R u49 Z2718 49),(R Z6736 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3642,Z7459,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7587 u122 122),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4755 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1868 u108 108),Z5659,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2790 126),(R (R Z6824 u92 92) u108 108),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z189,Z3880,(R (R Z7734 u40 40) u104 104),Z189⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4960,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨(R u60 Z3087 60),(R (R Z6977 u92 92) u108 108),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5104 u78 78),Z1381,Z1381⟩,⟨Z2342,(R (R Z6232 u82 82) u122 122),Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R Z7123 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4490,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),Z5468,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),Z6578,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z7639 u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),Z4816,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1917,Z5717,Z1917,Z1917⟩,⟨(R u127 Z2852 127),(R (R Z6865 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3996,(R Z7768 u122 122),(R u22 Z263 22)⟩,⟨Z1262,Z4982,Z1262,Z1262⟩,⟨(R u106 Z2171 106),(R Z6026 u122 122),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6994 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4322,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 Z1413 60),(R Z5130 u78 78),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R u106 Z2379 106),(R (R Z6323 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3331,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z696,Z4540,Z696,Z696⟩,⟨(R Z1734 u42 42),Z5517,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2597 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R Z7339 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z115 65)⟩,⟨(R Z1071 u86 86),Z4855,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z5758,Z1944,Z1944⟩,⟨(R Z2906 u104 104),(R Z6907 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4036,(R (R Z7820 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1293,Z5009,Z1293,Z1293⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨(R u126 (R Z3228 u122 122) 126),(R (R Z7020 u40 40) u104 104),(R u126 (R Z3228 u122 122) 126),(R u126 (R Z3228 u122 122) 126)⟩⟩,⟨⟨(R u79 Z543 79),Z4370,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1496,(R Z5159 u78 78),Z1496,Z1496⟩,⟨Z2454,(R Z6446 u122 122),Z2454,Z2454⟩,⟨Z3395,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4606,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,Z5545,Z1789,Z1789⟩,⟨(R u60 Z2664 60),Z6702,(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3615,(R Z7428 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3842,(R Z7696 u122 122),Z163⟩,⟨(R (R u22 Z1102 22) u24 24),Z4898,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z1972 u104 104),Z5811,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),Z4092,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1320,Z5044,Z1320,Z1320⟩,⟨(R u60 Z2261 60),(R (R Z6186 u82 82) u92 92),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 Z3253 127),(R Z7051 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z587,Z4422,Z587,Z587⟩,⟨(R u126 Z1539 126),Z5426,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u49 Z2515 49),Z6494,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨(R u113 Z2732 113),Z6746,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R (R Z7472 u40 40) u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7568 u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4739,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1833,Z5600,Z1833,Z1833⟩,⟨(R u113 Z2744 113),(R Z6755 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z172,Z3854,(R (R (R Z7713 u40 40) u104 104) u108 108),Z172⟩,⟨(R Z1154 u24 24),(R Z4910 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u127 Z3057 127),(R Z6945 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4108,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5089 u78 78),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2303,(R Z6200 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3258 127),Z7080,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4440,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5439,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7249 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R Z7592 u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4799,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,Z5675,Z1892,Z1892⟩,⟨(R u63 Z2808 63),(R (R Z6832 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3895,(R Z7743 u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4968,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2107 u42 42),Z5992,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3096 60),Z6983,(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4158 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1392 u92 92),(R Z5110 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,(R (R Z6266 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z680,Z4502,Z680,Z680⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5484,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R (R Z7285 u82 82) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R Z7647 u92 92) u108 108),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4822,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1923,Z5727,Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R (R Z6877 u108 108) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z286,Z4006,(R (R Z7779 u40 40) u104 104),Z286⟩,⟨Z1274,Z4992,Z1274,Z1274⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6043,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3166 127),Z7001,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4332,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1468,(R Z5140 u78 78),Z1468,Z1468⟩,⟨(R u126 Z2388 126),(R Z6404 u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,(R Z7191 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),Z4554,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1751,Z5528,Z1751,Z1751⟩,⟨(R u113 Z2621 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R (R Z7680 u92 92) u108 108),(R u65 Z127 65)⟩,⟨(R u22 Z1082 22),Z4864,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1955,Z5775,Z1955,Z1955⟩,⟨(R u49 Z2927 49),(R (R Z6912 u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4064,(R (R (R (R Z7826 u40 40) u104 104) u108 108) u122 122),(R u15 Z320 15)⟩,⟨Z1298,Z5017,Z1298,Z1298⟩,⟨(R Z2237 u108 108),(R Z6122 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),Z7032,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4379,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R Z5178 u78 78),Z1503,Z1503⟩,⟨(R Z2478 u40 40),(R Z6460 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3418,(R (R Z7227 u82 82) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),Z4634,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1800,Z5555,Z1800,Z1800⟩,⟨(R u84 Z2689 84),Z6720,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3620,(R (R Z7437 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R Z7572 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z4743,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1847,Z5614,Z1847,Z1847⟩,⟨(R u22 Z2757 22),(R (R Z6763 u82 82) u122 122),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u84 Z179 84),Z3861,(R (R (R Z7717 u40 40) u104 104) u122 122),(R u84 Z179 84)⟩,⟨(R u88 Z1159 88),(R Z4917 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2001 u40 40),(R Z5887 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3068 u124 124),(R (R Z6964 u40 40) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4132 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1344,(R Z5094 u78 78),Z1344,Z1344⟩,⟨Z2315,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2315,Z2315⟩,⟨(R u127 Z3263 127),(R Z7106 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4456,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5451,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6552 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R (R Z7256 u82 82) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R (R Z7617 u40 40) u104 104) u122 122),Z35⟩,⟨Z935,Z4804,Z935,Z935⟩,⟨Z1897,Z5702,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R (R Z6841 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3930,(R (R Z7751 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1236,Z4973,Z1236,Z1236⟩,⟨(R u106 Z2113 106),(R (R Z6003 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3138 63),(R Z6987 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4172 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u60 Z1398 60),(R Z5117 u78 78),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2363,Z6299,Z2363,Z2363⟩,⟨Z3322,(R (R Z7156 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z689,Z4520,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5500,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6626 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R (R Z7292 u82 82) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z70 65)⟩,⟨(R u22 Z1032 22),Z4834,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1931,Z5740,Z1931,Z1931⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6889 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4016,(R (R (R Z7798 u40 40) u104 104) u108 108),(R (R Z297 u78 78) u86 86)⟩,⟨Z1286,Z4999,Z1286,Z1286⟩,⟨Z2191,Z6062,Z2191,Z2191⟩,⟨(R u126 Z3218 126),(R (R Z7009 u40 40) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u106 Z505 106),Z4346,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1479,(R Z5145 u78 78),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6416,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R (R Z7197 u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),Z4568,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1756 106),Z5534,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2632 113),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R (R Z7687 u92 92) u122 122),Z139⟩,⟨(R u22 Z1086 22),Z4878,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1959,Z5783,Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z6917,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4074,(R (R (R Z7831 u40 40) u104 104) u122 122),(R u79 Z340 79)⟩,⟨Z1303,Z5024,Z1303,Z1303⟩,⟨Z2247,(R (R Z6143 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u63 Z3244 63),(R Z7038 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z565,Z4392,Z565,Z565⟩,⟨(R u22 Z1511 22),(R Z5184 u78 78),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2503 u108 108),(R Z6472 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3434,(R (R (R Z7233 u82 82) u92 92) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),Z4678,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,Z5562,Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z6729,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7448 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7576 u92 92),(R u65 Z22 65)⟩,⟨(R Z810 u78 78),Z4748,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5653,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2774 u62 62),Z6791,(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨Z185,Z3868,(R Z7731 u122 122),Z185⟩,⟨Z1181,Z4955,Z1181,Z1181⟩,⟨(R Z2025 u104 104),(R Z5962 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u60 Z3083 60),(R Z6971 u92 92),(R u60 Z3083 60),(R u60 Z3083 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4140 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1361,(R Z5099 u78 78),Z1361,Z1361⟩,⟨Z2321,(R Z6222 u82 82),Z2321,Z2321⟩,⟨(R u63 (R u60 Z3271 60) 63),(R Z7114 u92 92),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4478,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),Z5461,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2535 113),Z6570,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7633 u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z4813,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,Z5712,Z1905,Z1905⟩,⟨(R u127 Z2847 127),Z6854,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z256,(R Z3980 u78 78),Z7757,Z256⟩,⟨Z1248,Z4979,Z1248,Z1248⟩,⟨Z2135,(R Z6012 u108 108),Z2135,Z2135⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6991 u122 122),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z470,Z4314,Z470,Z470⟩,⟨Z1406,(R Z5127 u78 78),Z1406,Z1406⟩,⟨(R u106 Z2375 106),Z6310,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3326,(R Z7173 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z693,Z4534,Z693,Z693⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,Z7305,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R u1 Z91 1)⟩,⟨Z1065,Z4849,Z1065,Z1065⟩,⟨Z1941,Z5753,Z1941,Z1941⟩,⟨(R u88 Z2898 88),(R Z6904 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4030,Z7806,(R u15 Z302 15)⟩,⟨Z1290,Z5006,Z1290,Z1290⟩,⟨Z2212,(R (R Z6075 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u126 (R Z3225 u122 122) 126),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u126 (R Z3225 u122 122) 126),(R u126 (R Z3225 u122 122) 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4354,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5153 u78 78),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6430 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R (R Z7215 u82 82) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4580,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z5539,Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R (R Z6686 u108 108) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,(R Z7424 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z154,Z3830,(R Z7692 u108 108),Z154⟩,⟨(R u22 Z1096 22),Z4890,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1969,Z5803,Z1969,Z1969⟩,⟨(R Z2961 u122 122),(R Z6934 u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),Z4084,(R Z7852 u122 122),(R u79 Z346 79)⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨(R u60 Z2252 60),(R Z6172 u82 82),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3250 127),(R Z7043 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z581,Z4406,Z581,Z581⟩,⟨Z1527,Z5421,Z1527,Z1527⟩,⟨(R u49 Z2510 49),(R Z6486 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R (R Z7237 u82 82) u92 92) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),Z4696,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6738,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z7588,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5660,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u126 Z2793 126),(R Z6825 u92 92),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z194,Z3881,(R Z7736 u108 108),Z194⟩,⟨(R u88 Z1216 88),Z4961,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u60 Z3090 60),(R Z6978 u92 92),(R u60 Z3090 60),(R u60 Z3090 60)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4148 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5105 u78 78),Z1382,Z1382⟩,⟨Z2343,Z6235,Z2343,Z2343⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7126,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1646 88),Z5469,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2540 113),Z6590,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R Z7640 u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),Z4817,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1918,Z5719,Z1918,Z1918⟩,⟨Z2855,(R (R Z6866 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u22 Z264 22),Z3998,Z7770,(R u22 Z264 22)⟩,⟨Z1264,Z4983,Z1264,Z1264⟩,⟨(R u106 Z2180 106),(R Z6028 u122 122),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3162 127),Z6995,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4324,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1415 u20 20),(R Z5134 u78 78),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R (R Z6324 u40 40) u104 104),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3333,(R (R Z7183 u82 82) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z697,Z4541,Z697,Z697⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨(R u49 Z2598 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R (R Z7346 u40 40) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R (R (R (R Z7672 u40 40) u92 92) u104 104) u122 122),(R u65 Z116 65)⟩,⟨(R Z1072 u86 86),Z4856,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1946 u40 40),Z5762,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2912,(R Z6908 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z4038,(R (R (R Z7822 u40 40) u104 104) u122 122),(R u15 Z314 15)⟩,⟨Z1294,Z5012,Z1294,Z1294⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨(R u126 (R Z3229 u122 122) 126),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u126 (R Z3229 u122 122) 126),(R u126 (R Z3229 u122 122) 126)⟩⟩,⟨⟨(R u79 Z544 79),Z4374,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R Z5160 u78 78),Z1497,Z1497⟩,⟨Z2467,(R Z6450 u92 92),Z2467,Z2467⟩,⟨Z3397,(R Z7221 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),Z4608,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,Z5546,Z1796,Z1796⟩,⟨(R Z2670 u20 20),(R Z6706 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3616,(R (R Z7429 u92 92) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3845,Z7697,(R Z164 u20 20)⟩,⟨Z1129,(R Z4906 u78 78),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z5824,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R (R Z6939 u40 40) u104 104),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4098,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5047,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u60 Z2262 60),(R (R Z6188 u82 82) u92 92),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u127 Z3254 127),(R (R Z7052 u82 82) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z588,Z4426,Z588,Z588⟩,⟨(R (R Z1547 u78 78) u86 86),Z5427,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2518 49),(R (R Z6506 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R (R Z7243 u82 82) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z4733 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1826,Z5594,Z1826,Z1826⟩,⟨(R u113 Z2733 113),(R Z6749 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3652,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29468 ok29468)
