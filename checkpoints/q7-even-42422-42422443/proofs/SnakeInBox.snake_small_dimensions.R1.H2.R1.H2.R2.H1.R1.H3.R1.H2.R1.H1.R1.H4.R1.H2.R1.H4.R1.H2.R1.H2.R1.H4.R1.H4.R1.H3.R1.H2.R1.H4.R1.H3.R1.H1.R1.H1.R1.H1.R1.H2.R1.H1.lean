import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 9127297032) (lf 57349)) (node (lf 1826967) (lf 1135006073083625524) (lf 127554758180906) (lf 1826967)) (node (lf 127008023109831) (lf 981902372551442456) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 8855401035659521736776) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499207) (lf 3359055) (lf 9002839847275296391180) (lf 110510650499207)) (node (lf 1433647) (lf 1080977171206242382) (lf 1044942872669356092) (lf 1433647)) (node (lf 112713566560397) (lf 918820093944234012) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731837160) (lf 74773166751752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 107756703236132) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 7379508356586416799760) (lf 134156257230956) (lf 134702591025301)) (node (lf 66526963769417) (lf 7527109350565335220276) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615707) (lf 122607492366386) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 112161125400600) (lf 93464662720550) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 864786790262095896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 8265006138411358617658) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 127556167467096) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3162419) (lf 115457848393736) (lf 1597575)) (node (lf 15100813469) (lf 918841538850160698) (lf 909824987169898546) (lf 15100813469)) (node (lf 57729259970569) (lf 7600842270470639566876) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 8265105227498765598796) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624254603) (lf 3211609) (lf 129751768203276) (lf 13624254603)) (node (lf 1581201) (lf 1135026963804553306) (lf 127550328864828) (lf 1581201)) (node (lf 1071978770998051014) (lf 1008892086491807772) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 1004411578487455764) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 3359103) (lf 101159096746020) (lf 5570207763)) (node (lf 1107989974287310998) (lf 7379562399781945344016) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1126021967331803290) (lf 7527172400960118521908) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 1098983324787834936) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 878300893853155356) (lf 1044936275599491110) (lf 10537361555)) (node (lf 516155) (lf 981883680853491736) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 1008908579166224442) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 630578720528236552) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 6789068428839538032652) (lf 4630683653)) (node (lf 3154436103) (lf 927848738507571264) (lf 7305793459875714990136) (lf 3154436103)) (node (lf 58829979639883) (lf 7527091322972686172188) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 9298122896727891165262) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 3440993) (lf 81370034782228) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 918813493921251344) (lf 129755526299716) (lf 133603213631667)) (node (lf 16443400389) (lf 7527136368864564609070) (lf 16443400389) (lf 16443400389)) (node (lf 139104664461493) (lf 122609103093796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496403) (lf 819744752043212816) (lf 129749620326436) (lf 15944596496403)) (node (lf 3825639449) (lf 918813496874467344) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 8855401024664405458996) (lf 1826911) (lf 1826911)) (node (lf 140754468946164) (lf 13288333382) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85837127537679366701088780) (lf 1008892084880957468) (lf 1098986069003108390) (lf 85837127537679366701088780)) (node (lf 565315) (lf 1008908577555300376) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 918839885153534016) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 9127100424) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 882782497342275596) (lf 10134560903)) (node (lf 58827831894059) (lf 1135014321366990912) (lf 129754720993336) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 8265006121918684200988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 1080983765390327898) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 3342701) (lf 8707745989688981749780) (lf 1140973579)) (node (lf 64324987412501) (lf 8264843985735028801552) (lf 129755928952906) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 8265123225404600696878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 122608834625574) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 95660598911000) (lf 15570108452) (lf 1237015)) (node (lf 67624059232307) (lf 783712100156669976) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101313184) (lf 7600923349557583544374) (lf 15101313184) (lf 15101313184)) (node (lf 2105535) (lf 778328) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 1008901984982138926) (lf 828755793951522858) (lf 221207)) (node (lf 15369576645) (lf 1080973869248479256) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 9298140903429819285568) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490073) (lf 6567806576947399835656) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3424553) (lf 1062924286098374664) (lf 90119)) (node (lf 2214830105) (lf 878307492667850806) (lf 7231952437086679138354) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 1135024762163740696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 8855419050058031251528) (lf 15772246187) (lf 15772246187))) (node (node (lf 900799099506311300) (lf 3490127) (lf 1044912086343712780) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 1008923975214694486) (lf 111056580591676) (lf 11142328850567594852390)) (node (lf 112713499443340) (lf 8265069172313467502620) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986896947) (lf 122604942049292) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224988445433233416) (lf 3473785) (lf 129749620146212) (lf 1224988445433233416)) (node (lf 134152768102548) (lf 8264952072126085890064) (lf 1099008059235991644) (lf 134152768102548)) (node (lf 12691900407449987498056) (lf 8855274923874838855732) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8255266875) (lf 11946156082) (lf 8255266875) (lf 8255266875))) (node (node (lf 84626873552489231146975240) (lf 117658683621400) (lf 882803388063301670) (lf 84626873552489231146975240)) (node (lf 33539064504349) (lf 963865983540641816) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 7527172404258653405242) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 134155384815704) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3375413) (lf 129751499767816) (lf 1335443)) (node (lf 1008911880453062800) (lf 1008908582051905594) (lf 134152364916786) (lf 1008911880453062800)) (node (lf 128106595147973) (lf 6862999529118679597084) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 8265123241897275113548) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624369291) (lf 3440987) (lf 9003074034455920082956) (lf 13624369291)) (node (lf 1466419) (lf 123158389522528) (lf 129749620588604) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1134992876326813724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415221) (lf 81370236518420) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570453523) (lf 3473791) (lf 945857082320945188) (lf 5570453523)) (node (lf 3825655861) (lf 8043645186436697161744) (lf 3825655861) (lf 3825655861)) (node (lf 53332555816989) (lf 9298059832039456702516) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 14966030396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 864776894858919964) (lf 111055640952870) (lf 12550627475)) (node (lf 1564859) (lf 1135006070465789976) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 1135009369001230394) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 6567707497755597504520) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 828739301008506892) (lf 13221568645)) (node (lf 7046750245) (lf 981891934036115520) (lf 882806687940509752) (lf 7046750245)) (node (lf 99740291233316286277107722) (lf 7379535384781250838556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 1080977168320561230) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 3539297) (lf 8560090972305744085012) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 1008885487810838544) (lf 1044942872669519940) (lf 8929061900174174208146)) (node (lf 16376283332) (lf 8265042160611307880494) (lf 16376283332) (lf 16376283332)) (node (lf 2023543) (lf 115455096930340) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331474) (lf 864770297789153296) (lf 107758045659172) (lf 10182836931263069331474)) (node (lf 8120705081) (lf 8265105194513416765456) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 8855419039062914973748) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 122608834805830) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 1134996726765027356) (lf 14093533222) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 918839882200645656) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 8265069192104676802624) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 1062924286098178056) (lf 3490065) (lf 3490065)))) (node (node (node (lf 891795199122014343) (lf 3260743) (lf 1098955282677284876) (lf 891795199122014343)) (node (lf 12550791339) (lf 963882481382768716) (lf 1098979471933505592) (lf 12550791339)) (node (lf 51132458688581) (lf 7527172387765978988572) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 1135030259722158176) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 3441009) (lf 9932832788) (lf 3154239499)) (node (lf 31339638464533) (lf 6641611572038928285712) (lf 14093582418) (lf 31339638464533)) (node (lf 118211661586583) (lf 9298167915131978907694) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 14966030374) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838675991) (lf 98966985670680) (lf 127550328864804) (lf 5838675991)) (node (lf 67623924949035) (lf 864776894657298456) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 8265060179407863906358) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 15570108511) (lf 2056383) (lf 2056383))) (node (node (lf 516111) (lf 95665565229102) (lf 828755795830571050) (lf 516111)) (node (lf 1630279) (lf 963882476215304216) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 1080969471739166784) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473693) (lf 8560054936911655288840) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 882780299661443080) (lf 1106053)) (node (lf 2214797329) (lf 1008906383028650038) (lf 9002839868166017318962) (lf 2214797329)) (node (lf 48933166964805) (lf 1135026961187029016) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722712141) (lf 9298167929425630068808) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1138699) (lf 3227987) (lf 8560172032700990390284) (lf 1138699)) (node (lf 16040452267) (lf 117660831383638) (lf 720956) (lf 16040452267)) (node (lf 129756131000460) (lf 8043744272225569259548) (lf 129756131000460) (lf 129756131000460)) (node (lf 16577896691) (lf 14966423564) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 3219847) (lf 909820588183601188) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 7084369458605781860368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 7527136372163099492404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 1062972119552196658) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 123156241842200) (lf 1044932977064558630) (lf 84628054252200188107210760)) (node (lf 68723839311925) (lf 95665565057048) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 7896125300132025040954) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 1099008066416705644) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3424567) (lf 1044909887320686600) (lf 872488965)) (node (lf 352291) (lf 107214866939962) (lf 909828284765143096) (lf 352291)) (node (lf 127556839325892) (lf 7600869292068403839004) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091597) (lf 1008918474770874444) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15944059559947) (lf 3178845) (lf 909808493555646484) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 1135039058432458864) (lf 111063828348996) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 8043591159733843034158) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681396) (lf 1099000914557960212) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161191059) (lf 112161125400643) (lf 1062950674377408548) (lf 14161191059)) (node (lf 35737953558553) (lf 9298023783451228373008) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057741) (lf 8265060178308352278580) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419772) (lf 13154115652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 918820090991370268) (lf 127550328635430) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 981884780365135896) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1099008067021611204) (lf 8855337980866691924032) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3457287) (lf 666607517815701512) (lf 3457287) (lf 3457287)))) (node (node (node (lf 882786900221427845) (lf 3506497) (lf 9395535884) (lf 882786900221427845)) (node (lf 3825508361) (lf 1080969474624847936) (lf 108863999754296) (lf 3825508361)) (node (lf 113813212455051) (lf 8855274910680699322396) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 9298140915524447191126) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479126669) (lf 3260771) (lf 828743701471100948) (lf 112710479126669)) (node (lf 31339638579237) (lf 6420169578360718196752) (lf 9003074065242245660740) (lf 31339638579237)) (node (lf 16376168596) (lf 8265060175009817395246) (lf 16376168596) (lf 16376168596)) (node (lf 8121147447) (lf 127550328922148) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 918841536031588368) (lf 1098986069003108388) (lf 99516339626131)) (node (lf 105565532897460) (lf 8265123208911926280208) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827023) (lf 1008905280631341108) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 14966931530) (lf 1007727) (lf 1007727))) (node (node (lf 720662262378037388) (lf 837765199141748782) (lf 15838576678) (lf 720662262378037388)) (node (lf 1613893) (lf 1008911876090232856) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 8043744292016778559552) (lf 7584161895) (lf 7584161895)) (node (lf 3227925) (lf 828737101985267720) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133315338247) (lf 3539273) (lf 828739301277106188) (lf 40133315338247)) (node (lf 15772115115) (lf 1080976071694614604) (lf 8707908139066776682552) (lf 15772115115)) (node (lf 51132458688525) (lf 8855337961075482624028) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723048) (lf 105012487553032) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956875) (lf 3539313) (lf 134150351650836) (lf 9731956875)) (node (lf 64325524299813) (lf 7600842263873569800208) (lf 15570108504) (lf 64325524299813)) (node (lf 1108007568553853078) (lf 7527091336166825705524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943320) (lf 1004400584847409194) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159251) (lf 102265520603160) (lf 1062977062656868388) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 963856087935844376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892581) (lf 927841586850152502) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 16375513183) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 878304193998700596) (lf 1044928579018129450) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 112158239719448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449976939) (lf 8265060189303468556360) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 828737102253850632) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 9002893888271801679880) (lf 1597573)) (node (lf 6509830161) (lf 1135007172595253302) (lf 1062947375842558002) (lf 6509830161)) (node (lf 48933166964745) (lf 131949449314328) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623630630988) (lf 7896134317226884448332) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3359063) (lf 9002920912068589207564) (lf 5033517067)) (node (lf 1433745) (lf 1008926176385433690) (lf 16375513148) (lf 1433745)) (node (lf 100949364644899552838074382) (lf 8855419025868775440412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 122605478903828) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 3441021) (lf 97860561813540) (lf 10805715081)) (node (lf 135802102669463) (lf 819734305072136208) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 8265006135112823734324) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 12348809272) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 13087211544) (lf 882806686598234150) (lf 6107144219)) (node (lf 11658900736126696767540) (lf 900818886352863256) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852630117) (lf 9298077849736501100602) (lf 7852630117) (lf 7852630117)) (node (lf 1157563658807279808) (lf 630578718649188360) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 8707908112678497615880) (lf 1409392645)) (node (lf 3557072901) (lf 918841539252813888) (lf 101161244262456) (lf 3557072901)) (node (lf 127556839325832) (lf 8855247889082935050268) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980484325) (lf 1135019264605880396) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143965709) (lf 3342685) (lf 1062930883167944724) (lf 42333143965709)) (node (lf 133602945179827) (lf 819734300642705424) (lf 115461874925636) (lf 133602945179827)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 105015708942372) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 79169333690384) (lf 491556) (lf 14161240211)) (node (lf 66524279136281) (lf 9298059812248247402512) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861196) (lf 7896134304032744914996) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067245805) (lf 122608700588100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 107758045659174) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 1135007169977434136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 7896125303430559924288) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 801715503818375176) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 765688905285812236) (lf 2617368583)) (node (lf 1333122668064718856) (lf 105564055994432) (lf 115461069619256) (lf 1333122668064718856)) (node (lf 120410416439435) (lf 7527136358968959959068) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1080981566367072342) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472325) (lf 3178861) (lf 1098959680723976212) (lf 13758472325)) (node (lf 33538661834773) (lf 7379400270195359711248) (lf 108857825886278) (lf 33538661834773)) (node (lf 65426915254343) (lf 8265069182209072152622) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 97862910623782) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 1080953530431176720) (lf 1062960569982205988) (lf 10537312389)) (node (lf 12886417588) (lf 9298167898639304491024) (lf 12886417588) (lf 12886417588)) (node (lf 106390194929471084095537184) (lf 1135006070466347060) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 1099000918181838922) (lf 2105595) (lf 2105595))) (node (node (lf 87971467526284) (lf 918841538044854318) (lf 129749620588582) (lf 87971467526284)) (node (lf 11953940559313576148996) (lf 918844280247222296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098345) (lf 9298122889031309770816) (lf 8121098345) (lf 8121098345)) (node (lf 3375385) (lf 74772965015560) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 828739303156154380) (lf 40133852274697)) (node (lf 1941675) (lf 1135019269370642508) (lf 909834881834975292) (lf 1941675)) (node (lf 59928551661581) (lf 7896125283639350624284) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 1004411577682149384) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 3277173) (lf 93461307244580) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 8855220860888101011472) (lf 15838576732) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 8855256909476329340980) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 11409285162) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 105557613084696) (lf 93462515236902) (lf 14429905047)) (node (lf 855786745484361882) (lf 85769960259608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 7379562422871689527354) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 1044950569250971730) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 1008905283517022260) (lf 8560172049193664806954) (lf 1564827)) (node (lf 127007486189767) (lf 1008919572671741976) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960235) (lf 8855365006862502707272) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 828737104401334280) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 74772696760328) (lf 90117)) (node (lf 1826959) (lf 1135014320561684532) (lf 134151828045866) (lf 1826959)) (node (lf 118211393151111) (lf 1008923970718318616) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 963880279473832008) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499205) (lf 3408207) (lf 882782497342455820) (lf 110510650499205)) (node (lf 25841409253391) (lf 113262784872526) (lf 1062957271447273532) (lf 25841409253391)) (node (lf 130305886871693) (lf 9298077833243826683932) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 122604674056200) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3408249) (lf 311332) (lf 1187857)) (node (lf 101167217918100) (lf 7527082309176361648144) (lf 115454895652946) (lf 101167217918100)) (node (lf 53332287234073) (lf 7600896326860307644468) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615675) (lf 1004410480989077554) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 112155286855704) (lf 1044928579017981990) (lf 48929945329673)) (node (lf 35738222026805) (lf 900815587817930776) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 8855301948771138011194) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 127550328922200) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3227955) (lf 9127526408) (lf 1204363)) (node (lf 12953329809) (lf 927843788759089210) (lf 11946098738) (lf 12953329809)) (node (lf 57730333745161) (lf 7895990175650529263644) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314358860) (lf 8855401037858544992332) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11476787339) (lf 3277145) (lf 134149814779916) (lf 11476787339)) (node (lf 1974465) (lf 1135026965952036954) (lf 129749620555836) (lf 1974465)) (node (lf 999912930287337614) (lf 9298167905236374257692) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 1004413777510744084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422740499) (lf 3383707) (lf 882806686598234148) (lf 3422740499)) (node (lf 1107989974220161174) (lf 7527136352371890192400) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 7600959377255090946100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 122608700391484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 819744752848519196) (lf 1062950674377408550) (lf 10537361547)) (node (lf 516151) (lf 1008905279020367896) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 9298167921729048674362) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 630578720796672008) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 7231790286609372577804) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 963875884313002048) (lf 7453367412465659838520) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918146) (lf 8264961085922410414108) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 981897976518230094) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797112474236461060) (lf 3473761) (lf 1044916484390043668) (lf 9887797112474236461060)) (node (lf 6863008549520194945170) (lf 927820693310210064) (lf 134153572876356) (lf 6863008549520194945170)) (node (lf 14161584277) (lf 7896071250339426730030) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 1564708) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496389) (lf 837759150552727568) (lf 134148203708452) (lf 15944596496389)) (node (lf 8120639541) (lf 9298077826646756917264) (lf 8120639541) (lf 8120639541)) (node (lf 794719) (lf 963869284357554228) (lf 794719) (lf 794719)) (node (lf 140754468946156) (lf 14966898758) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 85837127663781805736280084) (lf 1008913529384468508) (lf 13288128550) (lf 85837127663781805736280084)) (node (lf 581699) (lf 102262634922008) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 9298077853035035983936) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 74772696563720) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 9395552268) (lf 13355786375)) (node (lf 10994736881380318601250) (lf 1080973869248479267) (lf 134152767569976) (lf 10994736881380318601250)) (node (lf 8634058123378647646346) (lf 8855301932278463594524) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 1135026961187274842) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3285391) (lf 9002893894868871446548) (lf 1140973575)) (node (lf 33538930286629) (lf 8855139796094808195088) (lf 134153975529546) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 981880384332185646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 122609103093798) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910035) (lf 95668450738200) (lf 15838576676) (lf 1677910035)) (node (lf 33539064422427) (lf 810733698323546136) (lf 33539064422427) (lf 33539064422427)) (node (lf 140752589668512) (lf 864791192066850870) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056439) (lf 1826904) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 1080959579020197934) (lf 7231952432688632627242) (lf 221199)) (node (lf 13490495621) (lf 109959216431128) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110461640) (lf 8855446067257749012544) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522841) (lf 765686707470549000) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3506473) (lf 1098953083654209544) (lf 155655)) (node (lf 2214830097) (lf 918834390481076278) (lf 101167015591986) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 1008926169741606936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 9298140907827865796680) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 3539279) (lf 1062926485121630220) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 1008923977362178134) (lf 111056849027132) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 8855364982673246896156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8255332435) (lf 860288693293219852) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784716) (lf 3506553) (lf 134148203528228) (lf 1224996691971784716)) (node (lf 1499191) (lf 8855247882485865283600) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 837768494790950964) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8255135803) (lf 14966734898) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054144109948558278664) (lf 117660831105048) (lf 909824986230177830) (lf 84628054144109948558278664)) (node (lf 68723570860085) (lf 981880382318559256) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 8855337977568157040698) (lf 1990819) (lf 1990819)) (node (lf 8657838145) (lf 129757338239068) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3391797) (lf 134149546344456) (lf 1597587)) (node (lf 1335331) (lf 1008913531397734458) (lf 945853784188928050) (lf 1335331)) (node (lf 110514274869385) (lf 7084360458003596869660) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 981896877006602316) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3473755) (lf 81366410887188) (lf 13624500363)) (node (lf 32439284441139) (lf 1135030262339436640) (lf 134148203970620) (lf 32439284441139)) (node (lf 1728595) (lf 7084360467899201519662) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 122605479329812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 3506559) (lf 101160975794212) (lf 10134659219)) (node (lf 31339772813337) (lf 8265006115321614434320) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 7600977391653600460852) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 129757338239036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 878307490923020316) (lf 491558) (lf 14698111123)) (node (lf 1564855) (lf 864791188308672536) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 7527172407557188288576) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 666607515668217864) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 76969840771084) (lf 10000375941)) (node (lf 3825524745) (lf 1008911880586788928) (lf 882806688208945208) (lf 3825524745)) (node (lf 99740291233317385788735498) (lf 7527109337371195686940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 1135020364117508174) (lf 7449960495) (lf 7449960495))) (node (node (lf 13758472331) (lf 3162467) (lf 9002812830075578630164) (lf 13758472331)) (node (lf 8929061901273685835922) (lf 1080943082922508304) (lf 1062957271447470148) (lf 8929061901273685835922)) (node (lf 14094467220) (lf 8855337970971087274030) (lf 14094467220) (lf 14094467220)) (node (lf 8121147507) (lf 122609640030244) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836929063844724740) (lf 878307490117713936) (lf 107758314094628) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 8855401004873196158992) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 981883682867068980) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 1062972120894373958) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 1135014318951071772) (lf 720934) (lf 86322065875085)) (node (lf 1630403) (lf 927847081589604376) (lf 1630403) (lf 1630403)) (node (lf 1108016365787996358) (lf 8855365002464456196160) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3522833) (lf 1098953083654012936) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3293511) (lf 6789167508031340363788) (lf 1122313)) (node (lf 11745452171) (lf 981896882039767116) (lf 1044936275599786040) (lf 11745452171)) (node (lf 59928551710789) (lf 7896107269240841109532) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 1135039055815180400) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 3457393) (lf 9932865556) (lf 5301723147)) (node (lf 64325255864357) (lf 6715398548333900709904) (lf 14093615186) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 1080959576134516782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 127550328922150) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 107214463729688) (lf 134148203937828) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 900805692213133336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 8855355989767643299894) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 15571083368) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 107214061633582) (lf 8560118005998136262698) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 981896874993221656) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582792) (lf 9298239982621621616704) (lf 131957033582792) (lf 131957033582792)) (node (lf 3490077) (lf 7231925392399170682888) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 882780299929878536) (lf 1138821)) (node (lf 4362346521) (lf 1080963977066709046) (lf 11945869362) (lf 4362346521)) (node (lf 57729259987013) (lf 1080987063388209176) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930661) (lf 1080973869785677896) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 3277139) (lf 8707745985290935238668) (lf 2885787659)) (node (lf 16040452239) (lf 1135024764781297750) (lf 753724) (lf 16040452239)) (node (lf 1695823) (lf 8265105201110486532124) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1044957718492545036) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 3375485) (lf 11408850980) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 7527091316375616405520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 7600923348458071916596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 1099000916571226162) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107194376) (lf 123158389325848) (lf 1062947375842476070) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 1135002771930857496) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 8265060181606887161914) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 5460866824533992112136) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3473719) (lf 1062924286098604040) (lf 1409359877)) (node (lf 417827) (lf 1135009371618508858) (lf 12348522552) (lf 417827)) (node (lf 110514207752328) (lf 7896017197248293535772) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980517101) (lf 9298167931624653324364) (lf 16980517101) (lf 16980517101))) (node (node (lf 42332338626571) (lf 3244381) (lf 9932406804) (lf 42332338626571)) (node (lf 92487031319405306755432466) (lf 702640708586242064) (lf 909834882774548548) (lf 92487031319405306755432466)) (node (lf 12470512453668770955282) (lf 8264952088618760306734) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724918087124272316468) (lf 14965588004) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 123156241842243) (lf 1098979471933243428) (lf 12013723795)) (node (lf 66524816023607) (lf 7527172381168909221904) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 8855355988668131672116) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658288700) (lf 1004418178778546244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 918841536836894748) (lf 129749620326438) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 1008906378532012056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 900825486644019264) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8559955857719852957704) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3522881) (lf 76971988254732) (lf 1105927)) (node (lf 7046897701) (lf 1080969471201927232) (lf 8707755016679445807160) (lf 7046897701)) (node (lf 129207314784459) (lf 837755300651417628) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 8855446079352376918102) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 3309923) (lf 882786895388966932) (lf 13758505101)) (node (lf 31339638579221) (lf 6641530507245635469328) (lf 13288276038) (lf 31339638579221)) (node (lf 1761367) (lf 8855355985369596788782) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 129749620613156) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312403) (lf 963859940119330832) (lf 13288128548) (lf 10537312403)) (node (lf 105565532897460) (lf 981863891657768976) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843297) (lf 9298167918430513791028) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 1004418179181199434) (lf 974959) (lf 974959))) (node (node (lf 87971467575444) (lf 864786796906020910) (lf 16375513126) (lf 87971467575444)) (node (lf 11953940561512800755778) (lf 1080969471201902616) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642341) (lf 8265105220901695832128) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 74770817531912) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 7231952416195958210572) (lf 13745036271621)) (node (lf 15771984011) (lf 1080976073842098252) (lf 9003056044246666379320) (lf 15771984011)) (node (lf 59928551710733) (lf 900805695434719260) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200706664) (lf 74773166325768) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956871) (lf 3539315) (lf 945837291514511380) (lf 9731956871)) (node (lf 64325524299797) (lf 7895990169053459496976) (lf 15838576728) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 7896026217641687826484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 1004410480452206634) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 107214866432024) (lf 1099005860212703268) (lf 14429642899)) (node (lf 102816351084699) (lf 981870486713761816) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1008906380142968886) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 16376389748) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 864790095440904244) (lf 1062942977796046890) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 1135019264605519896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 8855355999663247949896) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 7231952413996934955016) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 111059801817096) (lf 1138823)) (node (lf 6510092321) (lf 864793393975787578) (lf 1098976173398392882) (lf 6510092321)) (node (lf 57729259986953) (lf 1135039055815114776) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 8265069198701746569292) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3424599) (lf 9395961868) (lf 9597722763)) (node (lf 1974447) (lf 1080983768276009050) (lf 115454627168316) (lf 1974447)) (node (lf 131405532717255) (lf 981870488727535644) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1004400583371014164) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 3473789) (lf 882803388063301668) (lf 720655664502898824)) (node (lf 855785096552530070) (lf 7084387473004291375120) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1126021967331868874) (lf 8855301945472603127860) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250171) (lf 14966784056) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 138549404860440) (lf 12348489766) (lf 3959644179)) (node (lf 11658900734477227950108) (lf 918833285130780696) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693637) (lf 9298086856935755857978) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 7231754255613330292744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 9003056017858387312648) (lf 2483134469)) (node (lf 6778429477) (lf 927847081589604387) (lf 1044936275599523896) (lf 6778429477)) (node (lf 127556839309448) (lf 810733702887145500) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676941) (lf 8043744299713359953998) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 801722100888158228) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 837748699420622864) (lf 13154058308) (lf 102816485367955)) (node (lf 16309248211) (lf 7527109347266800336942) (lf 16309248211) (lf 16309248211)) (node (lf 139104664576181) (lf 14965768228) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 5906071588) (lf 14161436819)) (node (lf 4362543157) (lf 7896125277042280857616) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406604316) (lf 927840487338524724) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 141304224719085) (lf 1062972120760156228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 981874339434151964) (lf 107758314094630) (lf 51131384569877)) (node (lf 12953526433) (lf 864793387331960856) (lf 12953526433) (lf 12953526433)) (node (lf 7449927719) (lf 8043699256020504772672) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 828737101985251336) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 801717702841647116) (lf 4765048839)) (node (lf 1333122668064702472) (lf 105561169879104) (lf 12348751928) (lf 1333122668064702472)) (node (lf 129207314768011) (lf 7600923335263932383260) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 1135024762164019286) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758603405) (lf 3244397) (lf 107762072190996) (lf 13758603405)) (node (lf 64325524299827) (lf 7526974222785304559632) (lf 13556711498) (lf 64325524299827)) (node (lf 65426915254295) (lf 927837188803641390) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880247) (lf 122607492284454) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147990677) (lf 89619862323216) (lf 14093533220) (lf 12147990677)) (node (lf 1531963) (lf 1080943083460100112) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 7527109351664846848054) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 14093639762) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 927837191689322542) (lf 134148203970598) (lf 270363)) (node (lf 11953940561512599404548) (lf 963880277192015896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584161865) (lf 8265123235300205346880) (lf 7584161865) (lf 7584161865)) (node (lf 3408153) (lf 1044909887320277000) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899086345) (lf 3293515) (lf 828739303424589836) (lf 4899086345)) (node (lf 15906201741) (lf 981897979403911246) (lf 13153894460) (lf 15906201741)) (node (lf 59929625468941) (lf 8043699236229295472668) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177961) (lf 9127583752) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222791) (lf 3309941) (lf 97859890626596) (lf 11745222791)) (node (lf 101716973740181) (lf 783705508053106704) (lf 16375513180) (lf 101716973740181)) (node (lf 66526426882121) (lf 819754096281436212) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 1004418177033715754) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 963870385950048390) (lf 107215269134360) (lf 882798990016725030) (lf 963870385950048390)) (node (lf 1126004372998078634) (lf 1134992876326060056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 7527136375461634375738) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 1062972121699680338) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 1080962877555081268) (lf 111062083518506) (lf 1826971)) (node (lf 113812943986823) (lf 1080977167783411736) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846266603) (lf 9298086864632337252424) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 8560117987306438590472) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 74772965195784) (lf 155653)) (node (lf 8191210140627507527822) (lf 837769597188259894) (lf 93464663097386) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 1080981565829988376) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250187) (lf 9298122893429356281928) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3440975) (lf 909804095509331980) (lf 79174032212100)) (node (lf 61026049810471) (lf 1135020366734786638) (lf 1098986069003108412) (lf 61026049810471)) (node (lf 130305886822541) (lf 7896134290838605381660) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 1099000913752653832) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 3424633) (lf 5905891364) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 7896017190651223769104) (lf 129749620588632) (lf 134152768102578)) (node (lf 66526963769369) (lf 8043618184630142189620) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255332443) (lf 1004411580500721714) (lf 8255332443) (lf 8255332443))) (node (node (lf 48932092846101) (lf 112163272884248) (lf 1062942977795899430) (lf 48932092846101)) (node (lf 35738222026781) (lf 918829986595848216) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 864793391090106426) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 129757338239064) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3277107) (lf 9127559176) (lf 1335435)) (node (lf 15100813457) (lf 963872585778118714) (lf 11946131506) (lf 15100813457)) (node (lf 12101532535098123534344) (lf 8264925057125391384604) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 139104396091627) (lf 963882478497087564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3359067) (lf 1062926485121859596) (lf 13624270987)) (node (lf 1974417) (lf 1080987066810892384) (lf 134148203937852) (lf 1974417)) (node (lf 1071978770998050958) (lf 1080949680529866780) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 9932890132) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 3408255) (lf 891813885987192868) (lf 5570224147)) (node (lf 1515577) (lf 7600923328666862616592) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 8265042163909842763828) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019293) (lf 778300) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12550643867) (lf 837759151358033948) (lf 1098979471933243430) (lf 12550643867)) (node (lf 516143) (lf 1080962874132037656) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1080966173204283450) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 8559919828922833928200) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3309885) (lf 81373255860236) (lf 9463472261)) (node (lf 3825524773) (lf 963877535526600768) (lf 107764488110136) (lf 3825524773)) (node (lf 99739700883462732043010058) (lf 819740902141902876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 1008919574282502222) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3490145) (lf 801722101559345172) (lf 9731940491)) (node (lf 8929061901273753084066) (lf 963849490866044944) (lf 945863679793578052) (lf 8929061901273753084066)) (node (lf 16443400341) (lf 864786794020339758) (lf 16443400341) (lf 16443400341)) (node (lf 16443547829) (lf 778276) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 864770297587589136) (lf 909834881834975268) (lf 29139004497941)) (node (lf 66524279119897) (lf 8855364976076177129488) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 9298122882434240004148) (lf 778331) (lf 778331)) (node (lf 139105000128748) (lf 1004418178912763974) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 85837127663781805736280076) (lf 1080953531236483100) (lf 13556596774) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1135009369000722456) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 7896134310629814681664) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 74772964999176) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 76971988271116) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 109964249989192) (lf 8707809059874974351416) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 864776898415689756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 1080987063925211232) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3375473) (lf 111060607123476) (lf 3154255887)) (node (lf 33538930286613) (lf 702640714760290320) (lf 8707908148962381332554) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 8855446057362144362542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 1564710) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910023) (lf 95662008287256) (lf 16375513124) (lf 1677910023)) (node (lf 67624059232299) (lf 819740897712504856) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 8855337975369133785142) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 778332) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 95665565057059) (lf 7305739408983605051434) (lf 778267)) (node (lf 13758931077) (lf 1135017065582231576) (lf 13758931077) (lf 13758931077)) (node (lf 131957033582820) (lf 1008911877701107776) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375389) (lf 7231889363602151653384) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 7453367386077380771848) (lf 155659)) (node (lf 4362346525) (lf 918834384642531382) (lf 828760193877082162) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1080983764853276696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8855446071655795523656) (lf 1941613) (lf 1941613))) (node (node (lf 109960827576454) (lf 3162451) (lf 107761535320076) (lf 109960827576454)) (node (lf 11142328850567594819598) (lf 1080981569252753494) (lf 1062960569982206012) (lf 11142328850567594819598)) (node (lf 129756131049612) (lf 927827293198991388) (lf 129756131049612) (lf 129756131049612)) (node (lf 7718199347) (lf 1004411577950584844) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 3539321) (lf 828755793682972708) (lf 1224996691971784712)) (node (lf 93694038668630720082395158) (lf 810727105817378832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 9297996781644673400884) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1004418177570586674) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 119857706909720) (lf 11945787430) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 1008901980485435416) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 9298059835337991585850) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 134155384815708) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 8560235080896750436360) (lf 7158066364012550996100)) (node (lf 303139) (lf 1080966176089964602) (lf 97862709608498) (lf 303139)) (node (lf 128106595147913) (lf 7379508363183486566428) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 9298140910026889052236) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 81367887282196) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 1135030264486920288) (lf 1099005860212703292) (lf 32439284424723)) (node (lf 12470512453668972421186) (lf 7527082325669036064814) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867061) (lf 122605479362580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403094675) (lf 3539327) (lf 101161244229668) (lf 10403094675)) (node (lf 66524279136309) (lf 8855301925681393827856) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 7896125296833490157620) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 1004411581708681284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 918820090991108124) (lf 5906071590) (lf 12550627467)) (node (lf 1564847) (lf 918834384642424856) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 7896107289032050409536) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 7231790284410349322248) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 882782497342259212) (lf 13221601413)) (node (lf 7046897703) (lf 1008911876090257472) (lf 8560172056890246201400) (lf 7046897703)) (node (lf 120410416455883) (lf 7600896313666168111132) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927727) (lf 8265123247394833252438) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940485) (lf 3195235) (lf 828743699323617300) (lf 9731940485)) (node (lf 1482805) (lf 79172890460176) (lf 8707908145663846449220) (lf 1482805)) (node (lf 16376283284) (lf 900815591039369262) (lf 16376283284) (lf 16376283284)) (node (lf 8121147495) (lf 14965997604) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 900827137522073616) (lf 1044942872669356068) (lf 10182836931262867980292)) (node (lf 8120639513) (lf 963849493148254224) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 9298140896832749518900) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 1099000917913403462) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 810743601377476654) (lf 753702) (lf 88521223348365)) (node (lf 1663171) (lf 963875879145439256) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 927847084408291392) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 765686706262556680) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 765688906493804556) (lf 13745036271623)) (node (lf 15772016811) (lf 1008918477656555596) (lf 1062950674377703480) (lf 15772016811)) (node (lf 42336231399437) (lf 8043681221830785957916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 14965792828) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154239495) (lf 3482023) (lf 127553281785876) (lf 3154239495)) (node (lf 64325255864341) (lf 7379481334988652527632) (lf 127557442535506) (lf 64325255864341)) (node (lf 999917328870719638) (lf 1135002771931463726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 129757338239014) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691175943) (lf 100066497314840) (lf 127550328897572) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 918820090991050776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 918834387595395126) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 15838576735) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 1135002774548742190) (lf 882798990016872490) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 1008918473160097816) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033566408) (lf 1135012667536113728) (lf 131957033566408) (lf 131957033566408)) (node (lf 3522845) (lf 97865662087176) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 8560172030501967134728) (lf 1204357)) (node (lf 6509830169) (lf 100066497855542) (lf 97862709379122) (lf 6509830169)) (node (lf 40136939708425) (lf 123153356161048) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722662989) (lf 9298239987019668127816) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033271307) (lf 3293523) (lf 9002893890470824935436) (lf 5033271307)) (node (lf 1071961176664260750) (lf 1135024766928781398) (lf 15570108476) (lf 1071961176664260750)) (node (lf 12322920488879339945998) (lf 8855401011470265925660) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 1099000914021089292) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 3391869) (lf 1044928579017981988) (lf 9731940489)) (node (lf 101717107957911) (lf 8264961079325340647440) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 7896071253637961613364) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 105015708975160) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 131952334995480) (lf 1098976173398310950) (lf 1269787)) (node (lf 68723570810909) (lf 819754091852234776) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 8855355991966666555450) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 630578717038575624) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 1098953083654438920) (lf 2483101701)) (node (lf 1400995) (lf 900827140743299136) (lf 945857082320977976) (lf 1400995)) (node (lf 1044945627757707400) (lf 8043591149838238384156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177933) (lf 1080976068808933452) (lf 16175177933) (lf 16175177933))) (node (node (lf 15944059559941) (lf 3277149) (lf 81370034765844) (lf 15944059559941)) (node (lf 102816619602099) (lf 783705503086870544) (lf 8560199085085080240196) (lf 102816619602099)) (node (lf 14698602707) (lf 810743598491795502) (lf 14698602707) (lf 14698602707)) (node (lf 13724936101522781798452) (lf 122606955348004) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 79167186206736) (lf 107756703416356) (lf 14161207443)) (node (lf 3825655833) (lf 8855337954478412857360) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 918833288083767348) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 107758515585092) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 927831143905607708) (lf 134148203708454) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1080963973643681816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 9298059838636526469184) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 74769341120520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 1044912086343516172) (lf 2617319431)) (node (lf 7046733833) (lf 1080971125838446656) (lf 111063023042616) (lf 7046733833)) (node (lf 120410282221707) (lf 9297996768450533867548) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 1008923972329013334) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3342691) (lf 9932603412) (lf 10537246853)) (node (lf 64325255864371) (lf 6862891436130552741904) (lf 13288308806) (lf 64325255864371)) (node (lf 48934106587207) (lf 918829989548884014) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 129757338239012) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 981874338628845584) (lf 13556596772) (lf 12147925139)) (node (lf 12416630964) (lf 9298140877041540218896) (lf 12416630964) (lf 12416630964)) (node (lf 12987084341976450695256) (lf 1080962874669400116) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 909375) (lf 122609103241290) (lf 909375) (lf 909375))) (node (node (lf 87971467575436) (lf 878307492130979886) (lf 127550328864806) (lf 87971467575436)) (node (lf 11953832472922519257092) (lf 105561169854488) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161893) (lf 8855401031261475225664) (lf 7584161893) (lf 7584161893)) (node (lf 3293461) (lf 9127116808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1140924421) (lf 3195211) (lf 7305739392490930634764) (lf 1140924421)) (node (lf 8633913991695749628042) (lf 112161125761100) (lf 9003074058645175894072) (lf 8633913991695749628042)) (node (lf 59929625468997) (lf 9298059818845317169180) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192107241) (lf 860288693024784392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 3178869) (lf 81370035191828) (lf 13892722831)) (node (lf 64324987297813) (lf 8043564121643404345360) (lf 16375513176) (lf 64324987297813)) (node (lf 53332287348809) (lf 8043600170231632674868) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950812216) (lf 1004411579963850794) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 105557411520536) (lf 1099008059235991588) (lf 12282159239)) (node (lf 138001260109995) (lf 1008892084880637976) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1080963974181027894) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 115455096979538) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 918841538447507508) (lf 107763548586026) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 963883575726948376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 918844283200045128) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 101164197019656) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 8560199052099731406856) (lf 1204359)) (node (lf 10805813393) (lf 878307492936286266) (lf 107764085456946) (lf 10805813393)) (node (lf 57730333745221) (lf 138546787581976) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429734148749317144652) (lf 927853681478058060) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403029131) (lf 3490135) (lf 9395994636) (lf 10403029131)) (node (lf 12953444497) (lf 119857707155546) (lf 1044950569250865212) (lf 12953444497)) (node (lf 113813078204559) (lf 9298140883638609985564) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 122605479100436) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3506557) (lf 11945787428) (lf 1204243)) (node (lf 1107989974287311026) (lf 7527109330774125920272) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 999919527894007962) (lf 864790092555223092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846119099) (lf 105015709204536) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 783715955829489692) (lf 101160975794214) (lf 3959644171)) (node (lf 11658900736126696718364) (lf 927840484519739416) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693605) (lf 8265105217603160948794) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 7453115184498247565320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 666609713080860684) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 927847087293972544) (lf 1062950674377441336) (lf 10773348927598900822020)) (node (lf 1663051) (lf 9297969746852769595420) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 8265105228598277226574) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 882786895388786708) (lf 81000833945388945089052676)) (node (lf 133603213615283) (lf 864770297587499024) (lf 13154091076) (lf 133603213615283)) (node (lf 14698569875) (lf 8264979110216524578862) (lf 14698569875) (lf 14698569875)) (node (lf 16443662517) (lf 122608700391460) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 783715955024183312) (lf 6174507044) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 8043699229632225706000) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492374438441861148) (lf 8043744285419708792884) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975724) (lf 1099000917779185732) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 1044942872669356070) (lf 51131384569869)) (node (lf 17248559289) (lf 918836583665713176) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 8265060184905422045248) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 74770817515528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79187223900077411688054791) (lf 3260741) (lf 828739301008523276) (lf 79187223900077411688054791)) (node (lf 1400875) (lf 107215269593152) (lf 12348784696) (lf 1400875)) (node (lf 8634058124478226456770) (lf 7896071240443822080028) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911023) (lf 1008926171352268890) (lf 16040911023) (lf 16040911023))) (node (node (lf 7526974222789667537028) (lf 3260781) (lf 882786896999645204) (lf 7526974222789667537028)) (node (lf 29140480991253) (lf 7895909104260166680592) (lf 13556744266) (lf 29140480991253)) (node (lf 47834326425623) (lf 8265105211006091182126) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 14965768230) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 1134996725959720976) (lf 720932) (lf 12147925125)) (node (lf 33539064487979) (lf 9298239956233342550032) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662432) (lf 8043618185729653817398) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 14966997074) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 963865988708352046) (lf 1062977062656868390) (lf 270359)) (node (lf 13758963909) (lf 981894675969933336) (lf 13758963909) (lf 13758963909)) (node (lf 8121032777) (lf 8855419045659984740416) (lf 8121032777) (lf 8121032777)) (node (lf 3424537) (lf 1062924286098194440) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899151881) (lf 3342667) (lf 8560117989505461846028) (lf 4899151881)) (node (lf 1941645) (lf 1008919577168183374) (lf 107758045659196) (lf 1941645)) (node (lf 12249124504285601103884) (lf 8265060165114212745244) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952557) (lf 14966390792) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3342709) (lf 101158828163108) (lf 13892706439)) (node (lf 134702591025331) (lf 9297942718657935556624) (lf 129757942218856) (lf 134702591025331)) (node (lf 48934106505241) (lf 7084387492795500675124) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056315) (lf 122606955757610) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 109964249595928) (lf 909820588183601190) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 810743593928343576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 7600923351756606799930) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 1099000918718709842) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 98966986227764) (lf 11409227818) (lf 1237135)) (node (lf 127008023060679) (lf 113257751363608) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 8043744296414825070664) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 8707691939896383438856) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 1044909887320457224) (lf 286725)) (node (lf 1318945) (lf 864791194952532022) (lf 828760191998033970) (lf 1318945)) (node (lf 8486466157489772093634) (lf 117655797940248) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 8265123239698251857992) (lf 16846250155) (lf 16846250155))) (node (node (lf 900799099506311300) (lf 3457359) (lf 9395732492) (lf 900799099506311300)) (node (lf 11142112669538808283150) (lf 981902377450422358) (lf 13556596796) (lf 11142112669538808283150)) (node (lf 129756131049668) (lf 8043708243428550230044) (lf 129756131049668) (lf 129756131049668)) (node (lf 7852679219) (lf 122604942032908) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 6174326820) (lf 10035172900632860393480)) (node (lf 134152566751380) (lf 8043591143241168617488) (lf 1062977062656868444) (lf 134152566751380)) (node (lf 66526426767385) (lf 8264979113515059462196) (lf 66526426767385) (lf 66526426767385)) (node (lf 8255332411) (lf 1004413779524010034) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846089) (lf 113262784528408) (lf 97860561813542) (lf 48932092846089)) (node (lf 68723839311931) (lf 927837185984806936) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 9298023806540972556346) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 134153237332056) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3326259) (lf 127552476479496) (lf 1597579)) (node (lf 15101075617) (lf 981886984287633466) (lf 127555295051826) (lf 15101075617)) (node (lf 12101532535098123517960) (lf 783712105122873372) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175177963) (lf 9298122895628379537484) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 3391835) (lf 8707908114877520871436) (lf 11476885643)) (node (lf 131954281660560) (lf 123156242038880) (lf 127550328897596) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 9298239962830412316700) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 14966489108) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 3441023) (lf 12348489764) (lf 5570256915)) (node (lf 35737953558581) (lf 7896071233846752313360) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 8855337974269622157364) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 122609640030268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 864780749122306076) (lf 107756703416358) (lf 14698127515)) (node (lf 1581247) (lf 98964099989528) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 9298239979323086733370) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 8707493781512778776584) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 76968364376076) (lf 10000343173)) (node (lf 2617548809) (lf 981890282822516800) (lf 7748515317645549535288) (lf 2617548809)) (node (lf 99740291179273090748661770) (lf 7084387479601361141788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 9298167932724164952142) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787531) (lf 3514795) (lf 97866467393556) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 981863889643962384) (lf 107758314258500) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 7527172397661583638574) (lf 16443285653) (lf 16443285653)) (node (lf 1135041812513980596) (lf 1826852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182728842672787832836) (lf 864780748316999696) (lf 13153894436) (lf 10182728842672787832836)) (node (lf 4362543129) (lf 8043744265628499492880) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 8265123228703135580212) (lf 778327) (lf 778327)) (node (lf 140754468897004) (lf 122608834773062) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 85837127663780156267462668) (lf 89620667629596) (lf 111056849027110) (lf 85837127663780156267462668)) (node (lf 680003) (lf 900825483422728216) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 8043708263219759530048) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 1044909887320260616) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 1044912086343532556) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 1135017068199903304) (lf 1044936275599753272) (lf 10994736881380117200906)) (node (lf 1679437) (lf 9298023790048298139676) (lf 1679437) (lf 1679437)) (node (lf 70926084186217) (lf 9298240000213807661152) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3408241) (lf 909808494495481876) (lf 5301739535)) (node (lf 64325524332597) (lf 9297861653864642740240) (lf 9003074068540780544074) (lf 64325524332597)) (node (lf 135804116164807) (lf 1008901982096457774) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122617) (lf 1826854) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691192343) (lf 107214061027352) (lf 6174736420) (lf 3691192343)) (node (lf 32439015923739) (lf 837755296490422296) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 900819989085880374) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 1826908) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 95668451344430) (lf 101166478721066) (lf 188431)) (node (lf 8412634141899923931268) (lf 927853678659469336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 9298167925027583557696) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391773) (lf 93467615510536) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 107761266884616) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 981884785264377910) (lf 8560118010396182773810) (lf 6509830173)) (node (lf 1646665) (lf 119854821228568) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 1008916275747618888) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109960827576452) (lf 3195219) (lf 882782498953134092) (lf 109960827576452)) (node (lf 11745452175) (lf 117658683899990) (lf 14093533244) (lf 11745452175)) (node (lf 1062962225558880396) (lf 9298086840443081441308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 111830139851395719213236274) (lf 9396019212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224996691971768328) (lf 3187075) (lf 93462515236900) (lf 1224996691971768328)) (node (lf 93696104730989123407855654) (lf 9297969740255699828752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 7379562419573154644020) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 122607492628530) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 119859854393368) (lf 97862709297190) (lf 84628054252196339615170568)) (node (lf 35738221977629) (lf 1080959575597105176) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 7600977394952135344186) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1099005865245966440) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3408183) (lf 74772965425160) (lf 1089541)) (node (lf 319523) (lf 102265521111098) (lf 882806686598266936) (lf 319523)) (node (lf 128106595131529) (lf 7527082315773431414812) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 8855446073854818779212) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3539291) (lf 882786895388770324) (lf 1155085)) (node (lf 63225878470707) (lf 131952335061104) (lf 108864805060676) (lf 63225878470707)) (node (lf 12470404365078690807826) (lf 7896017207143898185774) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 1044916484390510612) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 105564055560256) (lf 1044936275599491108) (lf 12013707411)) (node (lf 4362543159) (lf 864770301345923088) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 8043699249423435006004) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 1004413780731969604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 918823944650850332) (lf 6174507046) (lf 14698111115)) (node (lf 1581121) (lf 927841584031383576) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8265042170506912530496) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 81372987424776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 909804095509135372) (lf 13221666949)) (node (lf 7046750217) (lf 1008913531800387648) (lf 9002893914660080746552) (lf 7046750217)) (node (lf 129206509478091) (lf 8264979100320919928860) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 981902374564741206) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3228003) (lf 101165002326036) (lf 10537279629)) (node (lf 33538930286643) (lf 1134986279256260624) (lf 9003056050843736145988) (lf 33538930286643)) (node (lf 134154513055892) (lf 7600977388355065577518) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 14966030372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931263069331460) (lf 918823943845543952) (lf 1062957271447273508) (lf 10182836931263069331460)) (node (lf 106115288719541) (lf 9298122862643030704144) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 8855446060660679245876) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 13556768842) (lf 1007735) (lf 1007735))) (node (node (lf 720662262378037388) (lf 819750800632234030) (lf 15570108454) (lf 720662262378037388)) (node (lf 1728707) (lf 981890277923356696) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 9298086860234290741312) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 801715503818391560) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1140924423) (lf 3457353) (lf 801717703512834060) (lf 1140924423)) (node (lf 12550758539) (lf 1008918479804039244) (lf 1098979471933538360) (lf 12550758539)) (node (lf 59929625469003) (lf 8265042150715703230492) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723052) (lf 1004384089891045384) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301985295) (lf 3506545) (lf 129752305074196) (lf 5301985295)) (node (lf 33538661720085) (lf 7527055287578597376016) (lf 753752) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 7084369478396991160372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 134155384815654) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 107214597963800) (lf 129749620588580) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 927827290380009496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 9298077847537477845046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 15839518828) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 837768497676632116) (lf 93464662868010) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 1080976068271767576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 8043699260418551283784) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 8560090965708674318344) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 8707745983091911983112) (lf 1335429)) (node (lf 4362346513) (lf 107214598504502) (lf 1044932977064640562) (lf 4362346513)) (node (lf 57730333745223) (lf 1135030259721961496) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930637) (lf 1135017065582624840) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 3342675) (lf 111060070252556) (lf 2885804043)) (node (lf 1581231) (lf 1008926174237950042) (lf 15838576700) (lf 1581231)) (node (lf 12322920488879339913230) (lf 8265123215508996046876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 81370236092436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 3416479) (lf 828760191729549348) (lf 10805715085)) (node (lf 135802102669491) (lf 8855256889685120040976) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 8043645206227906461748) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 12819300408) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 10939727896) (lf 101159096746022) (lf 3959660571)) (node (lf 11658630518499585720348) (lf 864790088797028376) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7047258149) (lf 918836586618650682) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 630578717172793352) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 1044909887320719368) (lf 4630585349)) (node (lf 1466531) (lf 918839888039215168) (lf 101160975827000) (lf 1466531)) (node (lf 1044945627757707400) (lf 8264952078723155656732) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590605) (lf 9298239989218691383372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42332338626565) (lf 3293533) (lf 1044916484390027284) (lf 42332338626565)) (node (lf 100617462112403) (lf 810727101253746704) (lf 9002920942854914785348) (lf 100617462112403)) (node (lf 16309215443) (lf 9297969756748374245422) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250566708) (lf 122607492284452) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013756563) (lf 89619861536784) (lf 111055640952868) (lf 12013756563)) (node (lf 8120639543) (lf 900799098364952592) (lf 8120639543) (lf 8120639543)) (node (lf 68725718491165) (lf 9298077846437966217268) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 122608700555332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 963859940924637212) (lf 13153894438) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 100063611633688) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 7600977398250670227520) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 765686706262540296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 1062926485121433612) (lf 4764803079)) (node (lf 7046897673) (lf 105561169854499) (lf 909828285973217336) (lf 7046897673)) (node (lf 129207314800843) (lf 7379562406379015110684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 9298167937122211463254) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 3539303) (lf 1044916484390223892) (lf 112710479093893)) (node (lf 33538661834789) (lf 7084252365015470014480) (lf 127556637229126) (lf 33538661834789)) (node (lf 48934106587159) (lf 7896134300734210031662) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 134155384815652) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 1008895936393117712) (lf 111056849027108) (lf 99516339626117)) (node (lf 12886417590) (lf 1008885489422041104) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738600517664) (lf 9298239976024551850036) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457138689183988937637950) (lf 1062972121162809418) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321998758028) (lf 918829992434565166) (lf 127550328897574) (lf 86321998758028)) (node (lf 97926681079912863791333380) (lf 1135012667535654936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 963875881427320896) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 74772696580104) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677860873) (lf 3244363) (lf 101164465455116) (lf 1677860873)) (node (lf 1400973) (lf 1135019267223158860) (lf 891820483057057852) (lf 1400973)) (node (lf 51132458639373) (lf 7600977378459460927516) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 882780300131205128) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 3228021) (lf 1062930883168403476) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 8264925050528321617936) (lf 15570108508) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 8264961099116549947444) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 1004413778987139114) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642887) (lf 105564055535640) (lf 801734195516096550) (lf 14429642887)) (node (lf 138001260109979) (lf 1080949679992307736) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 1135007169977974838) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 122609640112210) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 981883685752750132) (lf 882798991627550762) (lf 1269903)) (node (lf 118211393167559) (lf 981897974504865816) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 9298077857433082495048) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 828737104132898824) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 8707773004689676255240) (lf 1335431)) (node (lf 12953329821) (lf 918836589504331834) (lf 8560172053591711318066) (lf 12953329821)) (node (lf 48933166948361) (lf 7527055294175667142684) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314408012) (lf 8043744298613848326220) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11476770955) (lf 3178841) (lf 127552744914956) (lf 11476770955)) (node (lf 16174817455) (lf 119859854639194) (lf 6174736444) (lf 16174817455)) (node (lf 131405532684431) (lf 8855446047466539712540) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1004410478975811604) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 3539325) (lf 1098976173398310948) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 9297996761853464100880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 9298023803242437673012) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9298289549712696230074) (lf 1044940129259290680) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 810737553593761820) (lf 101161244229670) (lf 6107389979)) (node (lf 532543) (lf 963869282075574296) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 8265123232001670463546) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 76974940848136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 666609713215078412) (lf 2483200005)) (node (lf 3691372583) (lf 927847081589628992) (lf 1098979471933276216) (lf 3691372583)) (node (lf 50033081294923) (lf 7084369465202851627036) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007368016167116) (lf 963883578008715342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 9932423188) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 900799095143333904) (lf 127556503011396) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 7379562416274619760686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 122608834625572) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 810737552788455440) (lf 127550328635428) (lf 1220629)) (node (lf 66524816023605) (lf 8265060158517142978576) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492374438441746460) (lf 8265105214304626065460) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1153060609606975724) (lf 1004413780866187334) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85835946946058649289785356) (lf 1008895937198424092) (lf 1062957271447273510) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 963872580610506776) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118569510) (lf 8855355995265201438784) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326221) (lf 882780298319003656) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 76969840787468) (lf 9597689991)) (node (lf 32438747488267) (lf 1135012670153392192) (lf 127555697705016) (lf 32438747488267)) (node (lf 8043708269824413548682) (lf 8043645193033766928412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 9298167939321234718810) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3309933) (lf 8560172037099036901396) (lf 1171471)) (node (lf 64324987412517) (lf 8043483056850111528976) (lf 127556905664586) (lf 64324987412517)) (node (lf 65426780905495) (lf 963865985822670894) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 122608700391462) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 89620666875928) (lf 753700) (lf 810733704834072708)) (node (lf 33539064487963) (lf 1134986279257047056) (lf 33539064487963) (lf 33539064487963)) (node (lf 17181712606) (lf 7527136373262611120182) (lf 17181712606) (lf 17181712606)) (node (lf 2105567) (lf 1564760) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 981880387217866798) (lf 1099005860212703270) (lf 270351)) (node (lf 112713432342661) (lf 1008916274136809496) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 981890279936835648) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473689) (lf 1098953083654029320) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760533807327459983364) (lf 3490125) (lf 8707691942095406694412) (lf 79791760533807327459983364)) (node (lf 15839084684) (lf 1008919579315667022) (lf 107758314094652) (lf 15839084684)) (node (lf 130305886871749) (lf 8855355975473992138780) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248952553) (lf 1004418174752014344) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 3252619) (lf 4026843172) (lf 13892968591)) (node (lf 134702322573461) (lf 7084360451406527102992) (lf 134155988795496) (lf 134702322573461)) (node (lf 66526426882073) (lf 7379535397975390371892) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615731) (lf 1099000916034355242) (lf 8389615731) (lf 8389615731))) (node (node (lf 48929945346069) (lf 112155286593560) (lf 11408850982) (lf 48929945346069)) (node (lf 1126004372998013082) (lf 819750793317302296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 7896071256936496496698) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 14966030424) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 107214464286772) (lf 11409260586) (lf 1564823)) (node (lf 118210990497927) (lf 1135020364117164056) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 8265105225299742343240) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 882780298319200264) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p37874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2276463889c9063241c418543d84d20de2a1dc1a5039d50e6359943787b250d642f88faa8671f5447d5431835e023a386c2370e261c34165542f81f603dc01643d987820f62a16c5430f161562a15c20d070a50a60cb81c2a84f06bc0788204a84b16942f45423841e23240e187ed90aa1fb2a0cc21b2831194e389837a8abb150c2ae46518ca619442c64fb19182241648389049f570d3419b834917553e8e06781d69f33401c7d281b71f653e4e7cc8fa3037606f47c94fa39f6206dc7d14f999f563e640dc9004a843011c042509988d611e484c5415878201040a593f507b1504ea0a9412a83f1e34319873ea83b153c36e83fd09e12cde5f18077166d506e1c28bc2a833150c3c5855927220edaa0bc3cd0c121632860d0c120ca06dc8d7437d87520df240ac847102950561a383351ac5504e5db832f17a9504600c80210109503e00e8084a81b06b41bf42b184660ac29c2c71306f9365e6e08c81070a365a439c78d27090efe3c883be902f21cc40b540b81ca0a321bfc3a906fd50261d4871306fd501e0d281d4a80b1de435687328cbb197432c858ca80708c404982668ac71e4c2b14dff8a0e37fa67dc4ff09f213f47074cefa65e1eda193c32728065014677834b19f5501619883391a39500e1938ba7172a0ccc5cb54018ef61cca993c3c50bee4c9c9fd52cb88e211b496553ff807a0f6a9fec3a90d261a5c1bd53fb8462026413353f98d2a132a1edc59b07b5217e45d885e8fab22ec3ea53f78cfe19e43ba53f590c21f5e42387d6a7e715ec2be871ea7e315cc2ba871e894b152c07a84a4a7df0e9c3cb8227077d4fb63c88742a7d719241d280e505154fa633793e7922a245c47353e58efe0ed29f1c5430f0e156a9b9c59926e54f862ce85f50462024c9b6826527bf4cbc3fd53dd879615442a7840ca7b71e5c9ea53d98306052a9ebc09904c920864878820a7ab152c1138562a7a703d408d53d1a79e4b042cf9300a79f16642cd92c2a79b04ec25f431187460c429c6c39f27194f2e01b83d6a7930f2c03280ff08194f1e95d847525dd117e050845ea78b069c0d1845ea7870e7c3c3938f273e21249e0c923102d4efe2a1855b03824ef645f93bb922e1f9a9a0c50526814e2e368938aa77319c49dbc87311014ed6387870d0b194ece3008660a763028423053a3a7624b049d192b0a7634ec4236846b21414ec69708479212d4ebe1239162a75b0e9c1df53ab8b4e17929d4c1e302154e9e3888742a74b066428953a388e611ac84653a18c9219c29cfc649047e0a323a3c55101fe1d1a9cec0a108c54e6e38a84bb0a3d4e66807902908f23e7a9cbd397258211dc850539788ea11ec8465395a13a4be423c92bca727150c10d938d0ab64e4642888c5918e23129c7c3a3065e4e3610d83b8a7170e8c11f8649051a079c18953898e16067c1b6538787521c6c9c2c6510ee94e0e02783e683b31a8409d82c683af075c0f681d8a6e315bc9b88620a703047c0a6537f8b7a016c1f947b58ffa24443da537d8e261dd29bdc78d0e794de646d87fea6ef1c9c23d8620a6eb1e7442b43d387820f4a9b9c7290c414dc646c890f11954dbe39386b4a6db08b401d823ca6d708b49b4c2f104794d9e1e083daa6cb17d430e53638e52187a9b0c3d70c424d7e42d88db91fe236a9aec2f126b31ca435a480da6b220323d2c7a511f21ad29adc6e102f20c7a9acc90f10ad4d5e2cf804107b54d5634f871d05914d4e090814ca6a3168417a823ca69f1b840bc84eea69b083c0f585590fde248c45e534b878e1a1409084b2a69320043e9c8e30fa54d1e02683e6818706e423d80c2a68b05a4367819126871be4485c7e1118e242a9a0c3a302ce1b4418986f9105a248c480408f8e22147a046c08f0022023299dc54b0ac5188e1e6933a8c3f188c2b3861ea67f4cdc0af533d8be611bc310533b8c1202ac23053398e360dea99bc12d025608123a3c65f09491d163a287590e8d4cd6033802ca62708dc17f9312a6671544252486b917621aa998c7570ce22484439c92311c92196487887290c7131c822479d8f3a218a003c007000a0b6c43251118bea17cc888532f921e2032996c79f10e94ca62fa932891271e94449486586ba1a1c15948258f4a20923cfc79f10c94cae43b88ff11214ca646c8620a64f111c992c7a9102521ee3bd8670900f244440347a98f5221ea411c823101f23fc4075323842a150c03b855b2643043c98fc8c30f8f23b43e3531d82e605dc016531b82ea05c401653198e22069c28f531781ca04323d7c8391246244a1dbc39f076d1eb632487870a8a039410c855b117a230c3d787ad114a1f1c4758513021611cc337531581460a3c13a432b85f604bc1634327864e0cac1a2832d17550cae1938d6306562f52193c33f064e0cf45db5313825e1a5c163525783de07d40ea5243a486492c2369256a48711c423b9242a61f2fc471884f91c494c360d181a708c5484623c9278a23f06940d19210a22f07c40fb81d485ab445c16a930e859f4c3488f82cf05c6447288fd21305a244e216ac2d522860b4490d5117a22e0b9c16782e3223d0b5616a82eb22314c462878a6aa61f445c9875211825e00b42c482c8a22f484416d82f1222d484689982d724214c3e890920705be48fa986d20b224e0b5c91943d587820f52985c21b0769) (ReplayFast.packedGroup 6 0x532e1ee848aa9930fe42c6545ba8b6156a9d4d3a90389531e0b48190a98b1dfc1db54c38f26157aa60c1a70a4152fe3238494a97b07dc08d54bb844a1582a5cc1990a5e52de3808512a96b095481454b384421582a58c847123952a632394a9196952be2268520a95b1674a2693790c4152ae22880aca95334eca53c44d0e8d529622694a383621c7429054a187ee129c339c76b09e119b6339874d0cd9527e106949d8f120edaa4dc077174d52661ee8490a92f1f2442854958a9e12d498c54938f160eda31bc6370d7e1cf2a2ac78b28a952460738494a91f1f1c086548d8b4e17a2a45c8eb0ce152261ee94878c7a034c2485485838a4ef42ad54838e221482a40c64707d6125aa3fc85311e151f69dd87daa8f70d1c1d85479844a4ceaa3bd46f0ab951d63f08850a8e7191c33854718ab651be46288eea8db0a84046546b8bb64e82a34c64f0519519e0869465a7ae19c23f4c7c70fd1518e449885ca8c31c04288545f88da451aa2ec14d001a0302a2dc73511e622faa2cd44f28af4c7c0865453a8a60ed2a2ac3b728a72144462855aa8a3069c6a5543d8f5622f2a13c05f00c20812a09c7a70fe9502e2e293ff8b4a1792990d321289d4f960f588d2a7b3042c33793d78f9623c29e5c655094d4efe00d8084a74b0a5c65a53978caa1a029cac3f709e14e4e38088fea71f039c086538b8a6a15629bbc8eb0cdd4dbe41f88c8a6d704ec35082c8a69b150c9a6536187824d823d6c5250f594d7610793bea6a30cdc9c5534589fe4d129a0c03327b1030e01c80c2a64f16649b753178b424d72985c59926ed4b2e1cf9392a23f0ce49a0492da72e4e52495c237223d24a61d4943c924f1534a13492588e64b2a491c47927fd21ce3878872924302649934917874a502a48acfab282524461cf93e487b70f041ed490f87824f2a483c5f727ad23fe2a293a491f300fc9a848ed8b424daa463c78b271d0ee61cf83b885170e9414542638462098a133c23104cd0996118826488970f1422548bb842e4c5a2adc5430ab50fb61e183ec87e70f0c1f9431387460c4a121c22f04850a361d2828c850f0e941434447878a111a187c3a3061d0c361d1830c86d70e841b54289874a0a2211ec22d04790ace11982b2915b0e7c98543b5873e0ed21d9c39f07650ec61cf83b087af0f041eb485580820f52258c3c709610fbe1e183ee87e30f0c1f843f587860fd2256c3c7095912be1e384ae8a27151428944958a9212523f7c8550fdd214e42a8852907f215441f483790aa20da40fc855103d1f8e42a87e28f9721543e541eb918e07aa3f5c8c70fd521fe463887e9113231c4444847918e22b23e4c8c70f911f8646387e0801f211c0074805908e20123dfc8470f7d209e42388268f4f22ec3d348b7917622da3dec8bb0f79225645d889480bb23b402e48eb91da23aa443c8ed110d21be476886e903723b440d489b920e226a436c90710d923ce48b8914914f245c453483b922e20ea415c9171055233e49188ce8f57248c3d548a59246229244cc9231131220649188809073248c41c482d924620b2471c8e311f122d647188b49147238c451484391c6210a459c8ff116521de47f88768f7323fc3dc48a1922222823fcc90f0ff11e6e487879a911b243c446475792521d5a46bc92d0ead2356492875691a724ac3ab48d1924e1d5a467c9210ead1a3e479868e8b7f235c2df456f91a215ba466c8cf0add232e466856e8ff3232c2b747f791aa15ba3fac8d30add07ae3fb81ea8fe71fd40f547ef8ff207aa3d8c7f303d51eae3f781ea80bb1ec402e400f8f56003a3d3c7a7001d1e8e3d1800e8f431e84007479b8f36003a3f3c20f0a86156c45f89170fce065c0e189150e061ccc45e892310720b841b65369845a16649b4437187420dc21b6c3a106d90dbe1d0836e8a23151428844e18a8e1382271c54709c513962a384e48933152424c44978a92125a222c3c5088911261e2844888870f1422144b3878e12ca2acc5430ab115562a185548aaf150c2ab54318a9a50c2a16c21b2859194e1d48652811f153404745638a96158a1dfc3a7077d505e11a9416a70b0ea49c2544f84324f8a9c6c78b27194fee2fb93faa78b0f349e2445f879a117a9e6c6a127994e761e6939ca6af0f049ab544d8b3a4db2a25c22126754d5611b9354a7130e849c453b1879a4ec29bfc3c326fd4e0e1e49382a68f0f249a3539b8a9a4e6a99cc3a926710a561d682948953154425443e787920f9a28dc54d0a3511961e6846488bb0f3422e432b846e0caa251c551094512862a884a0894f1544253431d87560c72190c3ab06410c8e1d5832287030ea41c0437b87520dea1bcc3a906f14c5611a9314858708dc16142c7846e0b1a25fc3cf097d102e1e5840a89e7153c27944f18a9e13c2277c54f09dd0c6e1d5831a863f0eac18f42cb846e0b2a162c23705890b2611b82c884eb08d413a440d87961032203c3cb080d10261e5840888c30f342304463879a118a275c54f09d513b62a784ec8a471534291451f8a9a147a28ec54d0a3914862a68520a61b0f3498645618a9615822afc54b0abd4d3e2a7934e83b308dc0ec535b87564d6aa24c047281e057aa23c5a70d8d51160c6944391821f7648387dc8fe31fc40f5544180820f62a0ac121282950fe2d385e50afa1b1a404c9071011)) (q (ReplayFast.packedGroup 6 0x27f42028cb51a161494aaf8d4b0eba1d7c98c84bd285e0a52685c78b042e4b2c990825122bd10165d38d59117609f458693a529ae347410b80d5015e0324abc8d510e8a1e2c06d8d3513fe27f407286492a4a54343e387c91a76230c47785510ab619c4292955f0b9a352c3ad87590eba1ae435f81a72632148422b858d097a172c202802c974f22ec0578b0d29ae347410b877f174e355414d8cb52a4a1f1c427951707712e9ea6b8d1d0efe4e9445d80db1a6a09f413b80c9015e2c3410b86172af64a5c65a83871a1606941bf871d0e36352c23187472b0e4b8245dd3a51176559469a94d71a3a55e46a8878b03ae549cabc8d511a3a514429281f31a962e9c1ac9319068e130c83b8477248956463c59526aacb18f40eb8745098e12426a1c8a7117d22ee6ac8d431aaa4e9445d8d512aa708842b148bb9a86355414d8cb529ae34745868ba700ee0d1c45d94972719350e9d286631a8652cc6a84d43a9ae34743bf8b0d042e4e94aa98d43070e342c0d2826906fe1c746a585272a4f4b2ca8bc347174d535e9d28b0d05460a5c6aa8cb529ae02bc06d827d1a6a545c6ac95790f223544aaf82190f0e5542a8bcb0d0ef655ec1088ba6a9af0a5c65a82a31aaa4e9410f8b0d29ae3564abc87911aa208643c3951f289e51443878d34a9af0a8c14b93a5043e554cab28d50a93708449eac07702194e965868c3b04164f5468e949b1ab2549c057827d274a35543c6829b196a54943e3884f04161d0c3898d0b174e0e14a3d53a5aa4e09f4a4d8d5927aa347461d94d71a6a4e946a8878f2a2e1d0c9498713070a342aac7c3b72b1b0714abfc7eb10a1535e9ea949b2a4e09dcabf827d1ab2347461d94d71aa21e3c3a187131a162e9c1ac8385068e48caa6bc789015e535c1c28d0b0e2650243a1958b83ee1d7414a54d7961a082ca6d945501ce14a4a6b8d3aab07039c0855527a93635649ea8d1d161a30ecac18d350172421c1c28d0b0e264e946a8878f2b16549c6aa86330e85562e3c78269281256260f6933aab0f10fc69d5527a7aa34743c4949b1ab2560c69a93a51aa21e3c61d8b0d0172421c1c28d0b0e26082c65a95290c1a1d0a9d2cb0d187602e49ea8d1d04161e2c9d285332a4e3552ac1d49b1ab24f5468e8b0d1876082c31e95191aa252a41c28d0b2b065616134827eab07526c6ac93d51a3a30ec586820b0c7a54646a894a9070a342c389957f1aaa56063c68742aaff198c15355198f1e157aa54d08728aa06e43a28491098e4352a4dd3d51a3a2c3461d820b298a21443e49519015e52a46aa829b196a526c45d5519961a082ca6288510fd61f241c9952502164ea465a80e70a6e14bc69d8d3529af529c6a554a9961a1dfc1c99087017234d4949852f0372352c86a951929ae5364a545519a52618343938491098e4a629eacc3b05460a5c6aa8cb52afe35643c8951927aa3542a8ccb0d04161e1c9d2951f1a6a5464a27557f961a0a5c65a82a31aaa30ec105877b2a3e54849ed8d50aafb53cc1ec53d98c8e039c9ec557b8c2e54a2abcc78f289555de44c88bd0ab9545e296951682cb09a4a04416382ca058c15888250f4554560cb9514aaeb0a8468e55738c924e7c40b866eaae306840d1802ca8a31494a285515871a5452ab7c167032155b60d381d490e31f2c438556b8f8e1fcaab4d3b7092954369ec810b0c2e1f04a868d58aacf229c44155658f2e4ceaab1c5db00f6519aab0c1a52811557e29885252a2e3562aaec1a102a6074aaadc55d2886064a3d6c19f0e161eb2aacc75b0ec61d0aaabc6212aab1efc470470f81b618f4a0381d50e86068c387827504fd554e6aa8b0d196a0a9c3c38219043e54acaa8d51f289d553e3c787130e8555363bf838729b5552e29885251ab2352caa4c78d0c664e9aaa3c6d90ee9551621f95438c9e1252aa0c71706fa1a6e34d8774aa7f193c145553d843e501aa9dd30d0951350ea2a94931a8654e64289537918a15723d4c7a90fe954d601e80c0aa67181c13a55318e360dfa6a1d2572a56149c0f68d4b174e13e46a1952f896a147c3b184eeaa57149ca28d45103a9089e113952aaa5b1fec11e552b8f1e4ceaa94c0e50c924f62a62c3932989549e2ad88c30536549a9d2c5330172082c3c3944f2642230c3e3810b03c64d749d28d1d259606045d353a5841602e4299944f11861f1c08580e52749549e65a87c72a4b039408555238ed60a52a8cc63d2a31548629a877d0ab5547e46188eb0f8e22f49e080e50c9254769d0951b922e093c08654cf8726533aa8cc5292a2f1d0c3888d4aaa2b1c0c1b755138efe54461db87352a1f23cc425550d9102125421e843f1a96530638894c090df21bc461550b80f20432a84c7bf0fed541e3889505834e52baa81c21b28a95406a3b866ea9ff1574a218190a9fb035c0ac81d0a9f710f424a54f98f12535aa7bc78f28f153d60f194daa9e7201443054f1a63e1572a77d3c10f8153b6385843f0a2553ae1da9475032153a698d8320a9cf03bc24b54cf841a533aa72c71d0a45538e317858ca9c30334062802ca923191ca4854df81ca536aa6ec04b01b9536e1db94970215536632494d7a93e51fc33754b18c2e1dec29b81990e0210fc39a94b10a251f9645287e4a9ab1cd4a69c7ed123d1fa63f4810aa9a31ae439e54cf8a6a5152a66c19f0a25) (q (ReplayFast.packedGroup 6 0xee2b42c7850771025e23a83da80b308bc04b8059001d5a0e6208d5f070a356ab3dc50f0965553607282172a993b0eb3d8ec29e3f091478f567b9f1e59eab40c57d0aea17a2b21c0452c8559fe00a802301b959f6207808cacf73b941228f16acf34d9c9af861cacef151c25853598d0a4d62b3ac2a50bcd591e2419646ace717d498556718a1e11229bcd3790c3956d699e85f32b6959be1d683a7054d59b606982a6ac530d74b1453c381de4f0ab35c72d2c8959a62c1827490d721ac3fa56678f3a215c1ec566590621ec2b31c57b0c7d598609782caacbf242c0c6565dac22205c48b565b8b061b1ab2cc79b0f6e02eab2bc093017d595630480ab04e9570eb288e212b862fa2b29cbf12c9f593c6b6565189a64c3c27b84ff17d954dea9b8834ac9f0cc419c8dc0a68350cc9a043f387e615ac258564d87e612c4b25c89310d1303e607852518292d2627f8505169159265a68acd09f22d5a7c7c3ab074e0d5a7c3c54901de07aa7c0cab906662af278ecf1d1f1e3e1c3758f809f1f1bbc3768f8e9e3b3c7478f86e91e41591e2fe939cac8b167411e9379267956d604a95b50181590e043964180360372b1fd3672c262182b1ed57f038558ee2cb8043083a55f411e45b78b6e0fb2205c063081558e604c85f7089158de04a80c0ac6b04ec35082caac6717f431f5631885e58be02483e6ac5b236c30d562b8f7202fa242c48507cd58a6001800504ce208c15955758da233ec3c095749a1b0e14686562781260302b12c5f528051ee63dc87feac47107c1ec4c29985630a41c38c3cac431ba4202561f883616dc02b83f2ab9b010cae6561d8d1a04a4258561b9742149c5d4561991c62002b0bc6870d65585635988fd91fa584e402823c86a30eac1d38350ac23192433755db89fe576ab07c3a10e06233ab06d60d1a1e0e1c67f560d87160e446bc560b8f12536e10b94daac13214c46b5607985a34a41c68cfe86e31c2c0cf83708d371a7c34d56058e061cd2b01d0cf24c60bd489356018172082c0e255ff8b5e4d1aafec6cf09f61bc2a8bc5cd2a2e10daaa1c0ef2a8557ee03b8106abf32314423855b03b6144aacbc21901ce565c2ae55f781a208740ea5335840a04d499a44358b9a10d2afac1b10e3a147aaf9c0f101e600b2af8d497077157be0cb870306d957b63c795eb8c7a1d0aaf4c6df0645579e3be85270ab55796292843f25b9578e3c595deabc30864ac155df8432157236bc6d702de0c4aaeec5350389576e0b486cf09c5576629b94d4abaf0aa43528306ab9b168c1ec54d5871a5352ae3c8c11186241447586f90ea619a272ac50509f2396a6ffc3392b8d33ee19c816718071b441894bdf99f630545ef84fb180533ee67d8dff1ca9301e60395ccabab140c2808b78a8e71764a394c078a06301aae9c17909e553fe10a94feaba3149c5bd55cf842a0642ae6d5cb1c0614145ed55cb89ee13e45f14c078a0213d460355c98d9e1bd2ae3c1672b6d57160d081ceab8714149874135827204d410255c189ee2dc2adfc5db0849327629885330a4a3272adec4b509d556eeadd85310a6a2db2addcbf30a662deaadcc15b039d510ea218188ab6f1e0c10a850529fd56d62978448ab67084c1c8877f067a0ed2ad8c3a9034a0812586c0fd0caa2c32ad7c1a506fd55be03c956eaaf7197c07f84a6a95703e4a5554938436524aa64c70b299918de0d293848c530f74388844d1a7618dc28d848703ee12ec31494c9094517b6105877b017255ea2f5c5eb0ae217b29d4c20b0f921fac9d455218172082ca9095ada63e042aad5c1a502c94f663c3821927b156a6ab5810a82ff08642a1810d0f821f1c3d588c302fe1572ad3c4b509dd56962d586c6ab4701e40c855a1828a08240e1559f841e5482acec7010e69566eacd8ca10a6e38c2acdc5350a623202accc047010d565e24a9595910e230aac9c0db280d564609782c2ab0f05e42785575906e235aab2c0e701ca336aa2dc77d28b5557e1e783cd0a39552e27c8e4eaa8306940e9552b803a057aa86c44d2a19535ea6b8190aa4f1fbc445551780d60432a86c7590eba14840fb9332a9ab065c38194d50389535e3ee87b0a6ef230c3a893768fcf14d43f354af892e12542db87a9089152a625a934ea90f1efc43047a78f4e204aa28c1d7222e0754a28811a8ed31da43a15451808e0204ab853a58e3609c41bf514187525502804c047284e00b26acc0471aab509c0424d518fba21341dc4d4b844a158a69dc711295d34d622685610abe07b43ac85209a3b0f7424444d7908e066438081eb09ae1442685d009187746cc123914090c74f041444405880a218c10e80cf0542347461d95791aa25644a288fa31a6a18f4a438cb5898e1d1261dcd59187632d46a84c3b880a0a8468e8863019e0874a95959090c730ec20282a11a3a218c69a8d3b1aa2342ca7b84049a7714ccac848639876101468594f71aa2083c069863d05423474a549591037a06ec24888630e89342e6ac8c3b080a32d46a8853525260e4caba4cb5a97610125d3c89b11812c361fd84a693ff409c7e082491fa922ee262808e880b2c349d294d71a3a085c45d80af01b634d45d38d592af235443c584051aaa0a6caa58cb513fb156c98f9524880b2e9c6ac88bb04fa2c349d294d71a3a035405795791aa2036c69a827713fe) (ReplayFast.packedGroup 6 0x16b402684849d5715342a880a108c93a8e2a685510902117a74ec85f07a539fe3ce937e9cdf08649904e6d8a4a398a092c1251d8d393e39386ae8d671a143594e2b8046057a2a0c7bf2cad049609285412dce380e057827e8a830494b62846700763dac2cb854110c2380c71545418a9a04942a885fd08ca008c04880132d8a119c01d8f6b0f7e20140608541059a06d40af8ead037a3a72715c1252d8a11fc7b582491dbd387e097815e9c1f5bfc9b34e0387ae10747b147f184f23bca2dcc46d083a0f5a220c21b0f160ee49c8942c8813521c1eb4125815e07cc0fd812508823ab475181d109a211c47588f6b0a963aac3748e1f081216e41ee8c810a5238c2204c423082e39bc2048ea08b7331cc2948e0e88831fc42208f510b7211c47b58f630986152c2a78e1f0a1e38ac70183dd261d38ae21184171cfe10247a24e1f8a96153c2a68e5d1c56393c1ee84f51c0516e63f8812508823d4423884c31ed616e42a5854f0a9a3e247be850f1c3e3934b758e289c3f153c2a684f70a0237f41ee8e1e9c07152c2a78e0f2b96380a605d527092921e607382190f4753c4086456b878a12c409487a288833dac2208edf04923af2220c1250fe23dac220856b0b731ba47b1456b8ad621e2220cf6b088216e477744419ed63e2420e803d0b2a5b7442b88651eb239b43ce83c10a9e153443c84c91d0615f476e83cf279a3c4c11987f91dde152c2a6937f2df613dc27f844118153b762a785512d463d322b5c5950ad616e4777803d2dba217447186af0e563b7243cc03d0b2a0f042a7854d10f23d64b6e885710ca39b426483cf279a3c4c11987f90be617dc7c882791dfd3a0e2a7854d2d9539b62a7854d0ada1a0cb3896cb1ef921e601e85952dba21744718879099138fe09782c890f316542a7854d079e4f3409884bf0d061abc359872b1d760b7c78047f1824a3dac2a7854d1eaa3e342c987f110f23ce471f8f77079e4f347878f7f0d0e1074374943905be3b3a71fcf55024a21e425584c890f33dac7c684c31eee3dfc37488790846105c74184091e9121e643c84d51e921024774824f1d0521e62a7854d0aa2393c7018e3f07ba10fc71247f18fe20004002803d00623ce474184c308123ddc7bf8f490d0a135420b964c8fe316e477445b3a8de19ba092c1251d4d15062cb936c8963143cb4841259ed6131c26281250a82024c11888791efe3ddc7aa8f39078e17dc2ca803d08da4d9c42b8861265e22343f889251e1e04a434684b1001e1fe426a80530b664f747a448799ed6131c26281250a823d442fb8e6d1e66143cb38887d10f2205444996911e061fc44924e6d8bee11c42ca803d26ce215c99788652ce21fc44928f0d1e4e0d749fd49258d2e04bc17f82c88fe30d6ca0145418ece07ec7798ef71df63bf42ca803d0a1e5bb442b888d2d223bc434b812f05fe0dfc1644125898a131c057854b0a9e153413c848f0fe2049479b8f331e5e3ce428789250a8104967b58e6d1d9e0f0409289229cdb0f04491885b11b621843df885710ca11e401e8f6b0b2256d40928ec08fe302bc247854b0a9e15347ab8f8b1f0a3dec79d846d0a1e150670f8e2909f22faa093c1bd0181049601d859710ae2184432888d0f7e2014b4c825304923b8c236809501821fc47948f270a1e1a94771969108da025422280c1089202fc2b6820b01ce12cc09281270a821fc60de8ee88a83150473682f910561fc2b7fc8610f7e0302b7ec90511a15bee02d85bd07e15be62828e3e8f47224c3d144478f4221dc22356f7842a1e0c2ac96f59f621be2b79c34d26895bc62f9846f0a1e110a204c54f0aa210223d2c7a510b95bbe6988c2f0a5234ba204c06308561022b76c46d26cd5bae1ee84fb1c0d5ba62c184beadcf15342a896e58156182423256e38d2e0b22b70c54f0a9a5b22b6fc54f0a9a154420384090af6006c23256dd88ee4d9ab6dc6c30e8150ce0a594330d692dce5b996db181614d460856db8a5214bc60b56d981de54fab6bc20f2dab543c2ad48598a16228442c56d382421a14a0956d18f12191c10b948ba9160ee2b67c63d27d95b363c3944f2a1f51bc33843b38f120ecaa45d48b109d3a4ea8787329d133a4c74382491d115b2e09884be9a7f13fc69f56c9879e4f32b63c2a106b15b162a685512d8717f422e558f8efa1cdaa7ac5370172082c3bd839329ea563ab60c6cf02d21e141a583b9109a1f7444d89050322139420d86f8acf31c740d8837eac930e4c1c68bbaaa231dfc3809510aba317cc2cd967896e72dccae88b74a6fb1e349be54bd83da52f25a4cb492c915afe3ea8895029613fc2585671812a11c4b3856bd90760db2b5dc56d09651a2e345868d06d95ae63e987baad6f1dac34056b58e22146ab59c5fd08c15ac63048462ad5f025423980be888f02542f98446ad5b1c4c39f444788e6111ab55c4112d5311e41eb56a78ec61d6cb52c6c10e7d574e37095d2ad47101c206806308755a8601d80351f355a7e13781ad06f15a5e09482d705665a5c11e5463807e0d7408f826710224cbc41287fb056615a411e4807a8c64d9a3fec8070ff95a762838ca0ad37168cb4cc04304795a5e41087faad2b53143d58848ad270834ac7569182521a34259568f88d617cc310568d801a0acab45c85312195a2647188dcad0f1e1437a890d10a6)))) (q (q (ReplayFast.packedGroup 6 0x2fb25efcc0717bd1beebc586fa98ab0e0c1c7839118a95f263c297c8af972f441048c60af931dfc73457c78a6e14bc71457c58d7e4c3aac6c20d071e5634bd757c3af8630e41c28d08af870e3c1c18c50af83180423057bf813a026c10257bd8022004c08057bb83ea0c7a34ac4cb09a21a5436357b982f25e2419147af8f5e5812697c5310a4e34ba968d2d10ded227644e8850acbf1b3c0b4965f0df15ede2978dbaaf6b0c9418e57b392f60ce450456a3ad4610c2bd8c88910a15ebe106838f07695eb62be85830cc15eae19e8404ae7b1df40a285352e795ea64608558af4f1ab47ac57a5896e13babd1c1f5011d5e861ee84d0af3f12acaed579d87ee13aabcdc04b02bd5e660d29797856a0df2bcac23706395e4e7d886f6ae7b08242ac88c1117e1f749dd973d03195e462e085e4a79b196c9e6578f857a0df2845d28d21164a0a25dc4bb2e015e3648595caaf170f3c1e584eaaf1308dc1e786a10b195c6e1e8848a8e975c6c42b46fba63a13c237bc6fb0e961bdabc3c4b709d55e163be9784a8a7086c1c79452af0b14c42aa5783a5e24aec20992d2af0337c42838e30a9db53b4bbfd5672a895df638081990e66534ea6981c2aef705a4a75571f86965c7abbcc77d29fd51f6a3e8188aeef1e0c2ae5775856a4d6abb9c17906455dc603b8dfea847508c2ad576fad32459485982e122395db60a2818caed7018c2515769856a0c1abb3c1ed0a3d5cd6b9a8e0d0a0e3992bb2c535072650b2ba6c2152e995d8e15a93852ec307d4191575f82ce5c1aa29c53328a55d763c59452aa6f1e0ca9b575b8d9e1392481c8f3120554de10a9536aeb31e1c2ae57578f0e1552a9bccfb0a0a54dabaac04326cd5d4e99b817aaea3140c2828db2ae9f1b4419c86f8ae9b1e1c334855cae970f8436285b0ae930fdc330574792160642937c72d0e5249baba2c723119d0fd62de83f4ae8705e4190562dac5a1ffaba0c1ef09e14b960f7933aa14f4b94853846d25995cfe10696a587262442b1fc8a7109507260d4963e838f071c0ed81c883271d943ae96a4831f064c0ee818eae7b07840e1573b85ea4c82b9cc77d0fcd000600083d6ae6f399460c84f91cb15bd61a68bd2a9d7084ca755159a6d60c8a82bd14f20ae11b48ac556f8f065bd28b7d15d228e107c7e05145a28a45648a7846922dd4d0e36893432add5cd628185051c255cce25a84c8ae631de435686f4ae5f004c00d808aae5b0184191572b8f060854282855cae534d7c1ed57278822454ab92c47309295c8e27f94c6ae33086cb8c486f90de15727dfc0331f7d5c7e109971ea88b51142ae572187d61392382c70508915c7e2829718ae3b04bc163571ba65e08c2a16d42d272222b2b8cc78b2a7222b2b8bc135097d5bd62809157adea15728a5c6d10df145168ab914b08de45128abc46b08ea455ab7ecfb10ab94b9eb7e86f8a5a324144744669918623ac3345085a10a11ac841504fa09e4514239904ca09f11e4235904ea11711b484550a9a5a24b9c23690a8ae2b08740e7456b846615aab4bc68d2d2d518e16c9462aab70854aad53618b364d82b87c6d92e1d049e04981269c9f166472745b9807a16e2b55c03d2d555b0627d96c0a6b30bcc9ac55d188d65742b2ec6492cb9577610795dcaadf0844ab754d98f125362a6fc21729bd1f9e1c587e6adff1704b7f567b826e59eaadac20f2b694db610c936c9eef14a47bb4f5789ee3d5a7a4c5951e914df61d4937cadbb00f4b6e568f8b365a3a7c3c3a51f0d55160779544a9db067ca765525842e5492a2ac21928a951ee108947aa73f0e949cf511f8f06447ab50c5a32e2957be02196a0abdb0e34af754c58e2657b2491c20d2989241e110956c87830f0449142318462241a47cc22d11f122b63c588aca633153498c571580860f5ab89d7132e2a28cc1c289c8ae2b0e1c1c989a4ae27286c52f838d134d4c862d19320ae23024c2fa8264ac47167cb11570f8b16162498e802d07fe13c2a28c21d28a15c3622880f90945561e3709586ae1717042e18774ac6316a4b1857098b524d1ab83c6d106215c161349678ae0712d4b80c1a70a3d07460fa81ef03a15bfe2fc85a50b195bb60328204add703bc3278498ad9708740798204ad773f9c7cf902927c23f02b4cd69905ba0bd49145699a1e20b7c863569185f6074a78fcee504923c7ab3dc1fb03f2593634d82c8ac7f154407a8204ab97084c0c655b58a5215624c5c98913161632abbc20d042e084c5595527aca238842828be89eb313dc7ac543991662242945ca8f09f22a9a93fd27f08ea11ac945527fa4fe11bc93c543799ce03945ab53f587060e1461b42f985560be29e6c6570b194db607295ad289d4b2e3c592caa693039c3238496a643010cb1f530f8eba1d9439e4f8d8a4a513a7c5c21f27593e1632396cc9eef06647bb4f7f841e070a7bec2192bcd3dde10781c49eb31e0cae44eff9eb25b9c77f4f578f060854abb95da9eab0bd41708eb69e93104ca204f398a1e11c463d4f378a4e2fca799c1212cf53ca634a84be9e4f1a5c3634f0fa7ea0532786c89912013b3e76781bb1d753c0608a80849dfb143cb5d96709df700041ec4ef7845a23e49ef89069dd34eb448a4ee3a6923b7601f814a9d5b1ad402194369a7f2e7c69f8ba2973f13dc2828b9e9d13049413e8e88890b) (q (ReplayFast.packedGroup 6 0x4a2ec67928b132d633ec67899109fe2a22c67c50509ee262ac66c259319720244264d959b7e36541c28c7eb18b1b0c18357b9af724d3a957d8c5255e105c95f58c9a57611dc84d5849b0921972c63c017003e022ac62c411083a4b5ac61d09b25b611b495d58c1a2ba472c12492f08b83170433058bf87ee561ac5ec4ff1c8946b695091ad049244eac5dd1ab2272092494a58b983ea147ac5bc5391166216ac5ac469212d62ce0548517036539fe73f8856b16341840db90bca503469c89a82492501437e9678249238142f685790bd0492437ac57c041008642cac56d147212346dc12492bea0c341848268249212162ae1a48c14aeaf3e4cbab81bd04aa625ababd8851f3262740db90b7048e430a2d9c7870b665d5ac4ac3851b253f667ec989504aa091c8eb58a5b14a61aac54d1971fe2091c8905869b0d23792a38c78728e219bac4fd89f30d5629e15a86528cd31e1c334855a9ffb0bf41914fdd9fba44c4c538fc89fbb3ff4c5382451fb93ff67fe82472345629e128824b22113f5e8188fd704923f0a9d7d1d1275e40a2c49d89323ba45c41239038b127624c7e482491fb9624e12a9892b14b51fcc2d549db13e5272c51c07d032162862ee85db18315b0610996c0b13f51fcc334fd99fb23f141249036b13b41541239066b137088c1df589984a2091c8d24f979f2e09247d25897a0aa093c8235895a2da093c883557dad36168c021957cb12744241279170a9e75a6ca7996a0b123238c40847b5806a01fc3da823cb0ff61fcc458fc71f6a09347dd588bb116094c1228fdab117622c7fd51a184aa091c8d0588f8b3616548b8588d8b2e16742d192ccb11709247e841938c72064ac44c6870d69621e34286b4b10b62148038fbd04923f4ac42d885227e093c87f5885848e09548d858838bb260e2bfec3852ff95b563c396d4b103408c8ae8247239561eec3c987ab0ff61fc12b824b239d61fe92f824f233561e6c3e98791f8161f61258251220561ee8cd9127048e3fd24ffd87713fd61e61228fd4b0a7614c6fa51838bba176c71a5115a22a093c12a90f8a22b44541239182b0ef61dc1278255220561de8b08247239d4ece24d93b29f5b00fc7d655578bea024caab80beb09b015c02a91c28d831b042d857cbb09a5f2ac3ac7872a1d5ff60cb9692988b5ff462257d784260d2cc3557cbafae5f2ac1cc78530720ee2bfec34b2ff961cebac85d72a1d61c62eb8670b0df086cbfbc21313215ecebd997f6b0db06642948f7eb0d71e241dc58699ba613fc5e857fb86660d2c5d657b3aff60d2cbd94d5d8332065c6ae58678f1219baa37d46f0cd96196a9c938cb0c71e1ca8058618a0a141c6d7585f83ea02b2c2ec21b0f1615749c89492b0b71e2433558598f1219acc2bd47f293961560f781fd0235614e2828bd889c31b3c270585198de14145b5584f87960f24219584dafae084c1068b749b47368c1c38393189d368e6d183851945612e069848aa9a71c0c0cb94d2b09309a415e8652b08f1c040cc852f0a21534ea698734988b31141988b78a6df567c9b79514afef5fdc4cc5845b08a0e1c1c98c52b08b32a41c28da8b08716ac79357498b8e5d22c20c5310ab560fe56a8b30ad7b5af4b83483f87421b4419682ab11ae20dc41f983dae0e60ee0f0836ca90b086405c8533290960e6b4586f6b067141cc195837887e425ac1acb31072a2bfac19c079031d5d1e0b497472b914e2e0ad81d696371de4282938a95ab2b5456b838d16355cf61a285052e795af6b5e882eb063185cb0247af8f5e545235dc6bb060d60be1c4838b18cd5fe63c297f8b05b039c0728cd8b057206c4195829808a0372c13c3951b455edebdb8dc295ab0e1c1c98ad4b04b5a2cae4582385de43c2c10c21304122b5ac0fd25f0dd2498ac0ed25b25ea1bac978581b8bf218fac0cc52718bd605e31c858cb02b23cc39754538f16514a8abc7830d9e13dc8ab433db02a0cf4597834515790cf619e833f159960562028aff06962adabddc2b52f760df2ba0d74126750fd602d83f49f0360547c0834b06722c42c0acb2f159a0cc458c5813b0260e441c98ad2b0272b9c1c78b0eb0231e143c08b2cb01f100c034580d89f2337ac05c50509fe3372c04c1310991601e9b589250995601600b802501b9600e1fd8068ac830044b20580187163122be8d0232fa2496aa68c7650eba5342bffc151039d5ff65b4833316c95feebd9833312dd5fe63bc8de6afef29741988a16afeb0e246c257f3871235e2bf8c2b52d3d5f9e13780ac90df5b8c9b584ce884b21bc2124e6d9cda5f9abf7c78507695fb66308d81071a379abf5c5291b755d96bb28c832fd30e1c6255765aeca0e146cc4d9b870a366abf3d59b1cd139b6acd8e392b3639b2bf2d13924260b7c94c57378eca1d74b6d4e53870e31225dfd737177e5f946094bbf8a0a13fc72947e789ee2e7c6048bbf0fce2dc2bf2c4f718095f8e2e3840cafc3185ca2d57df8d2e0b1abe1c0f50945360ebe18d1b1b060e2463157dd8f061e146f157db8a52377abecc6171b815f5e10d820f042a2da2bead6c909995f4e61a8c370a4e30f2301c60304e94b4e81192bb082a4b4a210d0232576108497857d1830243a2be7d58717bd5f36079817500d143be6f58c63071a360a872d0e521de11ac86d578198ce14a46f04c07af02) (ReplayFast.packedGroup 6 0x293431f56f586925bd2b5ecc19068e37a2529d2f325b611cc84d4a4d8af615cc2f249c18afe15dc2f249118b0215e42f248a18b0e15e431f483f8b0a15dc31f483d856e0c6a41bc5a90b8a10a42f448338f0a05a4bc6992c905355c40e74815807206dc06047f7871a35ea3e8c3a907560bec161468f8426085c56445b58bea1882259d6b90295101e2a785510852101a1b5ce8309910cb655c8abb05562ada17bc685096507962d69632828f120402ec04d01b9003e19682ab0da21c0c3bc86ad307660f4b5e88291202244c48882f905ee5cc437987330e6204fc01f822d0b2266c441e95ed27120db41b581e303c207940ca819b033a17d4b83883f106620dc33285b50bba0954124800f028e1f343e887cf11b6228430e85310a161fdc3fc879b0d1e135402e400f8a0a13fc3fb800f10d21e7c449881511951fde3fb89c1149a26a610f81d28fef4f6c4d4400f801e225c3fb8815895e1a3a007c815001e099402e864f07d926a64d4955314a566c635687030ef20aac196983d0da22404379882905ee20c4124830ead7b0cb415596bcb07b20b441c983ca723648c9c8986ab35f069c11081d2b35b087406781d4880f171420359ab8ac207b4260851f33531d642af4523835e148acb6c04532d9669e38e9702b34b1c54cc08520b34716ac31f44578e2a163422b8520b3430d3c9f7599f889a121accec1b10e3a0df2ccdc91f10a60edacccc5c50815665e2d585a70d016656b4586f2b327196c20084a6b3030f342d59980b2571d743ad992a8a4706ac016445b896a5e1cade84ed0ec61b740fa931d0b1a116c291599188a6146a9a1c3392685663e023808ab23364642c6598d87f2196c25354e583625392cc5c78f2b12520a38ac7150e321632cc4c655266538a625a8e28adbb167cb6e598781ea129acc2c5c30db21632cbac5490a8a65d2cc1c5fb0bfa146acc0c5fd0b1965fe01d88ecb2fb15242a280990bee112acaad96332aa14e2cbdc0630856022acbcc0490856640299ec8d9267965de1fb8432b2eb219c3ce887710ae111400183d6b2e7018c21859718d0a15142a384aca87315142a386850a7250e425645398a8a150c29c596f912e201447c596d814200b229cc7270a7165ae2858057113e1e741f759698a8e150c0c1850b32b2223444f5967914621a2cb2c09b01424ccacb1c5490a8a17cc22145b78a92151c2db5961809210bc044595f9146142a995d32b32b165760dc9959287214eacadc1b90a7565662a28547024212bacabc44532ab219445859538f264e5aca8c05707dd2e9e166957c85631a3415844498be61122272d759174e1392ca7c7290b32186abaec21b2eb9538e31394e2a687141c9a156f3842201dcb79594d8a0e5d3ab58c0ab2d614f7e3ae84a6a03b2e6403b8b0084633f1c80e8fa51fd2168401d823127be08f2ca5c07d00f62adaca4c6dd09e1651e2bd85730bd158562d09614b28b01dc5b5469d8d3a1a643ba59438db21dd434e84f2b28308241058ac0b27f2f6403b8b32b27b1a4c3488774b04b085c3c29825077164ee3898380b2731c6c304837eb26f054c0ac942e82af05440ab942ea8d303bca34586d872661b2c32c78b30c964d63a986f8b0cb086cc3259338772079c42687dd2b4551d61a39474b02f18acc0b59318c8e19baaf8c2172be164be10b80e70f12191ca33592d8d9e13fc37c592b87ee4e540fe84a6b253085c03b95f1abe20432a3ac0772b9e51d49c6575b82d213fcbad5927a8ee4e82ad1c2112b456496a3a986ab2471e1caef592187ee55ea40bc5d90f0203949d08817273d647e3c095df1182230c48288eb0de264763a98670b2370d2c9c65919804a118a78fc3ab06ae245478f8eb8b22f1924072956281af055c06b81d6b22b17f423259138b921dd22f1d70b0bc56436b06990cb223085ca4e52d18bae4b44c385523aa460c8a794c4d11e52132ac87c217076d64366da83831b1961c63c09870b21757c40855909842e60e2c83c647293964162ec96d0b20701ec587590180c60222c41c349310563fe31e8744b1fb181422e56bd83ba076cb5e583b909a2124418883930760c42c7dc5df0bc24ed2c39c78130e545660bc9159269d63e63618744a6b70d649ad55398f0a086c9c685012a71053eb6c9543111220720a4c14f000a0522c7bc5c5085a179ac7ac5a50af61792b6bc7872dad12560f18494b1e707d40fe80acb1cf0f2cc734d7d98b635f41c68dceafdb0e1c6534da39b465fb2c78cc611bce14bc6ed58ef8bb619b22dcc5950b715aae2cd96aaa6b316649ac540d84de5032c47c5a3311d5fe63c197f8b0430844c1057a58db25e92beec7812fb95d7e19c975eaf0f1b64bc354e78c9e539ab11c0372c4512ee38a84baae871b84ba1533587964cd226bc54509ad302e2a48c0aad7f0484b5f5573874a55ca0b1c16702c561d6c3a9758b1db17642ee98eb9c1a38242948c70b1d363a4129824d220963a68b4824523a9639e2e3858c9c5f38bc71a58d1b1ce63446e058e786920d345e458e5a4be466c1249126b1c7498483b8479248963863c18558b1bf1864c6ed35f07a5636e3b2875d0e814676895919d0492499a717ce2f0a0a2fbac6cd1cf048a4582c6bc24d04a6441a8d2d1a5049244cac6ac47720ed634e8cf926b049244b2c68c34717e1633e00a801d0115))) (q (ReplayFast.packedGroup 6 0xf3c3f78161154629140b78a0925b2292428d876306454b6621a89d5074a2974d06877914aa17b451c897b149e52c446b883f032e1fa43f78aa3148a234c42383cb0a5e144426b84dd25b152c62a28549149234d4520483f907e081c4bd8561149d20fe52a83cf079a2874a728a49033229743bc9a0d086a27541d28a390a8a235c3f487ef154620fc5224aa382c268a252ac3cd079e1c0cd09497b947229743bc9a0d086a27541d283cd079e150c107853512f6156445e88c511a6583cd094a39886a27541e583cd0c82193c2508a4092f714144bd483f82d225ea3f4c43513aa0f2c1e680e501de52c44a545ed8e4217b441f8a550fd2352c4a547e9879e0f3439085ed107e68cc520977f29ca287421a89d501de28e429b820b01721fa252ac7210bda20fc1e583cd3416293c107877d147214dc21a89d5079a0f3c520855b117a22fc44093bb11e65514aa18a4929ca28749fc8473343517b651c843513aa0f2c1e683cf15460e3450e94e52efe2904d198a550bda5f0c4a5577f949228e429b843513aa10fcbbf9392954728e40da8027079200641e68aa314aa4e8c15280dcb4670f2c1e69a0a954710d44ea83cb079a17b44a58aa329635f0c5204aa3886a2754324877b0a6e0f341e7854929622924a728a1d3062244cb0789cbb41a29724dec9bd1546272ad18c60d0c6229543239470886b0a6421a448f87920f3424793a31471519e3c09466b45f1f1c461855ab45b515c2ad546781ce191c2ec9466b4570864a384a838a0a2a0ad14c3cb079e13b2c4ec16909f253fac4bd89704aa627298fd31f289d689e0f693acb44b624c7ec872d310960de2c4857707920f3c26598370991688e10f83beb44311ac96e4435852e10d2551caad0a522a8ad0fc781342f1764b794a998c8e618a515ca9914560e34bbe49bd937a14bc29a8a98937b270c29389bcaacf52fcab388fe8fd31fa4d08c0b927f168361e583cf0da21b3c50495d3148950f6a1e8556886b0a6c21a598baabe2922c39c2b5060960de0ad86c69efb28e44a5802700320f34abc998b1356037452480b9306d28d62809872886b68445208a550c8e252c07383c907965044d0b8a610ef668347be8a4f343e0434ab187c9146a23bc21a8670b43f082cd0ed4b31355686e1c69604b4335ad45245a179296683452a9a111482191c0739a172a32293ad0bc2190f0e04343e488ef0ce2176452e56b5879a0f3cb5a5a15817239ba4e0c3c9079627042185a118cbe6842d09ca1d0e0253945244f7d81ce086408687c711863df4acf8a492abe26aad08c3cb079a03fc2545a0f83ea07bc0e95a0d929601dc4bd5a0b8caa1282aafc1a72abd53beaf094ef2db15a461bf83790eb25a447c5547589f251d2d04c197041e1e0c27b95b5118222f445f890510724eec9c481c305a60b84ae44151834205440e950578c2e51c2827d04f20ad681e23393209a1b0e4c6144c55985231546865a05869a0d245eb5a03a4c64594171929897332e64283850117452e66692850517315c66280833f2e31680615a8358afcf06b4bf359ff870e5812212c5010bba1092cfec535041e516acfdc0a908c967e62fc85fb0ee9573e28281670672573ab9ec3952e7967de1fe97b98dc25ee2cfac2eb05c64a92bf6c63b0c5a1632877c30106b1369e949927b08ee421a3d7c77d0a6a1eba628d0ef2fda31441c98da6afdb0e14bf6565b8ae6596ac47c151060d62362359254a29f6234c47914f0b22453207bc3ad01ee02a41024d87872a361acf9c4b9099d67c60b984eeb3df1b841aa56ad8f225ab2cd9d9b3213d67b607a80f108c167ae2cd83d2b3d344bc3749132ad1b0d74b4682669e1f047c78759e78caa5f8acf2c2690529678e07384f529025654c9159e1841e14a42ad59dfa272094480059dd8a6651c2adfd759118221b4adf59278bb61e1c2819926aeef0864bbb53e78e5e4f9c33557738dc25dcacafc3f7330d486e1be965490d3657c43450d98d0a58523dac2f511f21ed440180b90faa0522862c2df05e20bd486250cba1960b74177921aa197436416b90caa92f525c084566582ce5994baf59db841602e4a944737872a1ab439b549f870a527acecc331313d4fe60cb838d0389311e9fc86c6985330a462a982f188d675e04a81bd08e20302a7dc8511112191c07394fb01ce214442787c911d6042cc9880af3093183424655478a9e551a25ec69b0595077e2ba863e8327064cc2441ab835612f428e41098212077c087591d8f022134427890511d6647437c59d58746059c3f746ab8d56184c39759d383ea0df2ce8c77f033214bcb49560b81ce582ace7c525087e672ace6c6db06420c8c15c8358b397156c6a18512b393092c12786f8af1f1c5cbc759c78e264fb2c18c77b306151bea37944e801f0e2c00753b7a76e5512ce2c1a7274e09f40ea59c386924e32ce0c23f01ca192448b94ef021966fe1a797428ee31d943b8875d2e164eaacdec6492a1f1e1ca879922b36b66d485159bb86820d3420259b985f60d62cdbca39146e00b24c2c985130200b20c7c18f1aa3084c6a842b182520ac2a2fd45f22a966d69618479260166ce95f847925f966c63b58320b07b17f42315753aea60812921d24320ed02f6a4380bcb07708d413f578d8912645424847b988f2458a05dc03b047a1ee405d57318b4a) (q (ReplayFast.packedGroup 6 0x28aec968f0d2eb5288605094dc943b3844637852f1c0d285e3c595f094070de438f49f78722320a4f5c9a5145214a451349d98c661a024cfc99f13f214a44fb49c3806e4d824e0c38d1a3d26f68439293037243524dcc237046a1c741c049a1841a082c4a349998a6a1cd24c9c7892915263e2d2863e9317084cc9295ca930f167c1ec497d843254a24b9c649276e619a4b7c0e70f4525ae1cf81992d29259e3b1874091a342a484c92b708e6425241ad27f251a4a0c23492a8905f1e042eb93429057084cc3544f38ed613ca2c4c3332719161610f81a52d2115fe0fe84a88aef0854a2244b1871214a4d044495a90a02e4172935c886b0d143ee8905031a0bcc37a43cf8432515a1e6ce9312450f2e4448847087e1254a5b41078f82041a1e4c34b2e7d0be61c69428805707b41bf402781b6075a010d815117d0066010802b079200641e583cd079e009cae9978b09da1d6c3b181ef2676146c52284c9099604fc17c815f059a1b0c18089bd13420c46925957d22590be61e783c90996056cc1b802707960f3cae9858900560f2416384c90c6e1a9417c832534460c9a17cc4b107960f3c01384ed03de5e2c3ad933b0ed60f340fe84a9130e1d8c28d81610d92574c2bb8999142e2a7c2028a31042a067c1558311106a20bc7c3882b13d60be41c184348aef12c41e583cf004e13b40f7978b0eb64cec3b583cd03fa12a44c385490ec6146c0b086c92ba614143c1896f131e25ac4b983a30e160aacb83882f106220ac46882f90c9e0e0c21a896689630f2c1e7802709da07bcbc5875b26761d8c01583c90032132426584b1155a1b0c0af874304fa495a258c3cf0792009c1e584ed03de5e2c3ad933b13262aa426495d309964c4c09f86a5079a1d8c28d81f50e421de4c1b89bd138608241be8a2a804f280c4be8a8b1442280c4be8a8b27b6009c2c2857f0aee16244c5802b079200641e683cf13721324265815f15221b0c18082ff06962a541c9922f2462481c91c9121096248d24beca1d12fa13fc27e89c114c925f64cc84fb12fa27064ec89c0944355e4c1b4a03940613dc510498794fe2a0c4c34a6f87266742159c68d056529ae1c9950294c317649984a1d943a2aa252ec25d04fd29563c48670949f039c10c9a2c93b30f241e58d4b13b119a63238668949307bc0fa95b8948b29142818507155129164c98501133129061c995a12afe56ca501c5890aee16142bf8a031521288627c8998943b13dc27f8992940714144c549f585e255f24d9d63d321d135e1cf84d7136527c605c936c93b3504421949b390a2248a4d5c43f2725268619289a0838708340cc81c292a31c043bf8732929b02542fb8266904700ec86c480783f61dd2258c0430b4611a440384b0856704a41ae82b310464fea3f4c1a506f100863f483c907965e0c3f4840f129a00842bb857f003225424d0d3ad2f652546b3a808892571edc43296708fd324ac3f480cf12a11fa63f483c9079a630a495ca1d07920f3c4d584ca9077343462a47e9a2ba28742c4857707921fa493e96a110b6236c41d892b0d8e0f3494483c924fa1c84b47863d254524ae1e483cf099120ee1e483cf099216242bb86c7079e4a6c1e69289253e5ad498847e99076457450e83c9079a0f3c3f489f5134224ac501838d072627c401394e527b626f4a7992c692570f241e6863d090d1fa641d892b07920f343f48951a8222532495c9b3072a0e241c78a79144210d401387132d6a276415093ed27b629ac4a8863314de082c53987872a3e56d241dd15d143a253401083c900320f34520883b25665a8443088052d360b5c17792211256439a520c94d00420f2400c83cf258a5a8443088052d360b5c177922b125643ca41dd15d143a0f241e6955f1482143c41d8a6a9483253401083c900324b1cb508861100a5a6c16b82ef245a43d4495c92b335a504250eca1d059a28e6abe915c943b0f2495d494d87920f2c969894c93ab0ad418e831b0ec6674a4a6d023139615dcc27857f129a408a4e5c9cb23aa091c8b449cb84aa093c882494dacea253403b897c935700ac00c815e9297166c30e935f121d220e109834730d518c63b1873e82df1494a7640279296293c318816f14c200ac0108027079200641e689cb1482220ccdb8a1d147226ac10789d494735ad401383c901a25e3250ec16f14c2008400c802b004e18c44e58883336e5ad4524894b149e0f24294978d01a226aa4eada31090d272e1e583cd2f85220e0b78a613432252c5208a4f02de298421a89d50a4a10fcaa294ed1106220450e88a7117a272c4d5956104ba053a4e5c8ff0e9267824a5c63102de53dc5304631886a0a9c0b78a61004200640158027129666dc31883c9079a121a4a5c46702de2984b5a8a49346629145208f7d149d17b6072848f8432042a0b7c48f0bda293c0b789ab0a4e662a247c9cb0c1a17b4527877d086a275424780af147228244a54a3982de033c4d549cb8bda293c0b789ab14aa10d44ea83a51472557c524852713961df42a183c9079e233c489872f0d4a1322522c3cd346657945204a0981ca25ee10c95ad0ab520fe32494709077036c24445edb43a05be1e483cd0bda05bc105894b0fd3034c244416f907e29743bc8a550bda28e421a89d5074a68344bd8a4f2962235441d95ed0552235c0cb87e9079a) (ReplayFast.packedGroup 6 0x24ea90ac5790b0e08d431f980504fd3fa611b82351fd13f6e4ab899100ee0a8c5558aa712ae007c00b8aa50ef602144c88211122261fc192810f046e17649a28fdb151208fcbb98a10a40f0c941d851d5940e5dcc521519db1d246728a5c5d90ce143ce10c807712dd439e11b97730b1615e42c38581251543663c3864728ca57827cac5cd0ce1043e087829b1f29432e3648322a12f1dfcb029511145226e454b5023832e52127cbc46f08f6425a7cac10f05322ab27becf7d31b263927bec5cd31ca093412991029d27292c4bb84f91485369e00f8017010a27fa686c237231a4474124922698ab039caf84aad803e005c042891113fd2a8e88e82db22c92a7e1ee843085a7447489382d321652a464df8385145129064a38943070a24ea4f6d1a324e2092489843b3b0b651fc1d949e7897e13324f1c213068e264a4f0c21730d508c6118903a93bf0d242ec899293bb625c7cb8f9493b7007c00b808493af07f414a49d3842e641a4e8c60d04fd273e1a39928939b10fcab3499d8c8e619a4b1c15b2f410f360d3978c876b0924844410f821e267468689d3139a27b41c983b5003e005c15283cd307624f633d90d8879b27344f68d0d13a6043c4ce892310a21f243f583b5054a24f41c983cd13c208341cf80af300a67444ef89b91a6a27444ed81970a92039c0df81eb020a05f44b149cd879a54644f043cd821e26741da8d0d13a608d43c583cd13da2a543c6863313a209fc05797fd0a521d0c38889de879b34344e9878b021e26741068237046a0e4c29a83cd13a226e41bd89df0dfa6744a8980af0c1a60ea1e6cd0d13a6043c4ce820d079a02bcbfe410f876a043caa989e0821f043c1da891f13ae14c429289ed2a92277a48fc0db0c6a60ea087cda713a20ed468689d3054a24f410b955313c20f340578d0d13a6085c3c5855b11861f1c965987d021d0f361da8d0d13a660ec306863313da0e1c3819512876b08dc1e6891f152a27441da899d13ba273c4f18f0d1399278e68689d3070608dc955913d05be48524eec2371521273e48f83b5133a273cabc89e0939f0f3448f83b5133a63fc4eb89e31a1a274c10d852513be069ca4a99ad13ba279c49e84f727210ed648f8a9513a20f3468689d313c61e2411b820d139e0e141838305027e0c941da49cf939a315448f8a9513a234344e989cd071e08344f18789139e0ed61da88510fd650ac48f83cd1a1a274c3a2863d13ae450c29689e113be1e3c3888740923f0f344f18d0d13a627b448f899d07262a7c4e68e9310a2212442787eb107223ac52089df13722744af682e11546408c4f042e1827e0b845564a419a1a274c0cc852f1482258a54fc9ed1a1a274c48f899d072608341e689e3046e3df4b528851109e1fac4758307060a04fc54f89e1204627444dc89df0a5e070a811cd0d13a60e4c1068789032e50ac0df85370a5e02bc4eb89df307634d4306993113b53df668689d312c60d2c4f3491f879a08dc48f8a91864a408c4e7cd0d0676274a48fc9ed13c6247c4e68d0d13a6369c4e883870766432c6d389d10e0634344e983870f12212c47987310d5a279a48fcf7d079b34344e98a9113da0f341c98387133a369c4e843cd93c62a4487989ed0d4a34344e98789079a26746d389d121961c0c398891f10a60ecc11b832502b60c0a1e6ca9113da1a9468689d3079a277c8a590e6879b34344e989e3152227b435287891372274438189cf0799452e48f88531245273e4dc89d10e0634344e9820d0f120e7c29a853713c2275c69a89db13ce1524323914b139e1b4419988cf10925a928a5cd0d13a60e7c11b977313ba1b3c46788490792258a879c58b0af21b1a873c52f12a13a4e68689d32b66258a6d3c237046a1fa2548cda7133a278c74990e71a1a274c11b82350ca643cc548827f0c7a1cec4eb9143267627828a1c5332a05369e6d390f2a1eb18f406d983aa1e734341534da79d2608d4067827f0c7a275c7d184c71b4d3a4e68689d3046e08d43298e9313a1439e68689d3046e08d40f6993b13a2439c4f090f31d270e0c74950f39a1a274c4b1971f13cd439e6868225054d3a4e36189cc9a1b0a846868e92a1b30214c4250cb846a183430b827f01b6275a854c2370af2160490b92190cf6179284cc31d06361d6c7f7c1ef275934364b189e71a1a274411b801f046a005c15082a3127a02144f1891100ee17647f4cfe906ba3fba811c3051399402e108807703113df611b8f0d82b60c1a749c01f0af2160400b8085310a0a8c2f24e078e225b3a6a5c20928fa0be2686c237046a0de41bd896303ea1d8c19189cf13ce0a8449e977127b6278262ac14512c52ab611b90cb22852aa68da9143048e402a4dcc1b113712a8e1c98535041e0be4c368f7f13a2277c0ca89b8953f04fc54f88c9041e279c58d8962953f083c42987e32e7e274c1a789cf13ce258c0b3850503192a5611b82350ca52a463c480af01a60a644eb899d13a22a441c281972d2653dc29b89ec9523275c4f0899d13a214ccbfe46598cb20a52545c5d914892a0e1a78f8a9133083c29a98e0892f1d8c3ad9a2706f9064e00c819287030fac4408899092e1d4cb9042bf857e0e0253fc78322951bd636881670fba20c4482818d2ebe1bd453cc13f2bad29ce32f97c094cb0dfc3b395b0948b086c518c6471325))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc0e38751051a08fc8738a04838f1dfc11b8235223e1ccc30686a504fe02bc0e3813f05c122865498007036a5c4c07484df1142214448e8923149626e49dd88bf2b3d22865498007036a5c4c07484df0fd6228441c88491226248c4dcc2351436292c381877d2bba380c4cc48a1918a2a4c00381b52e2603a426f88a12b3e292a450c7eb046e08d4491884b11e6228451485352bba3dfc057813f04fe1834ac786a505c30c1c4f790c505c24462450c923109623ccaf69515021e1c0c3bf87eb046a129429a853714da2284398860d04fe02bc069894daa9a255a450c4a50a6a14dc53681b50052005c3528727114227e416f82e102be42b2450c6a5041a043c11b8235060e04fc0df80af04fe18d44508aa5050a2096c2c85d9154d137e0748a93000e06d4b8994c31022204c30688250a5e137c5138a1b145a34d41069907144520962bc8581235e44f412485e5254d137e0cb860d021e08dc297882514a2291c3bd8d35147a03bcc9888e52782137c9cf91d489bf043c077877b0c920e9426f82070ac1137e2a488812c1e1eac26f8498904b14bc0cb87030c1a043c3bf820d12462144424884b109e20e447988eb2bda545439888a1050a2094c338d351535228623390ff23520b7c23f9321234d2096444877f021e08dc11f82850506619c5098a812ee615247c38499151a137cb074813821e0a0411a966d04fd20462bc8581046a485445087ed84fe04542f298848daf19ec13f4513846a09fc33d9884894b248c42588f30efe065c11a99ff1c065a4a074ca93000e06d4b898a3301d24a4a1d8c077133503a60cb8a9314be08340748a19094a2aac2948533154229dc28983b11509144e2269286894b08dc2b081ef06461d6c2af43b1821e03bc32783a5046e550c605888b02c2214c903831a81d32a4c52f810f061608fc1978357232d001e5498237046a26e41bd83791f2a1bf43ac819503da06940748a5f14322a844e4832f041a001c1d884a50a250ec64578853271a61ac55585631561001e08780e91f2a286411f8a9314be0cbc11b823506f206944e489b9154207b40ca837b0eb20d6c003827f015e0ec41c784a5220e476411a835b23021674087828127f617dc99787fb11b2186c11e8663006a0a9c08a8fd4894b14a499d8aaa8763083411a83b122f243fc8d9885127f616743f5932f267a0712003c35b01d23e5450c8237046a0de40d289c9087a043c11f8a9304fa001c8bc90ff20be4fec67786d6800f03a47ca8a19046e08d41bc81a5139209f4087823f000e41640de9180800f03a45498a5f046e08d41bc81a513920e3c500835b1f2a286413e843d021e08fc19793fb0bee026440987bd000e129436b905b20ba41a4a318301207d1b5e2bc85870076419431f8a77054a02e44ae44a5a08e43f488581b7060242aa003c35b27f64cbc3fd8811104a03a45498a5f046e08d41bc81a513920e3c5008f95143209f4087823f0d4a0c1c0039047037a3b8a003c23711da001c01d905a81d308dc11a8379034a07b40ca837b0eb23e54549810f1fb649c411f80e9134e0cbc4a68237046a0dec3b28379034a2a4c4d3877f087a12944dc89bb1f2a49c40fa81ed032a1d6437e87630fda144425586d7259626fa36bd0c10772213441886d709de26da860c21728f224ea252c10f115622bc40d885328d24e341dc89b5137e085c252893a929b26e44dd933b137e149c463963f296d1fb690c89ba81d3043c5498237046a0de40d28fdb1f2a49c411f89b90726291c29780e90fda2532832c10f050208d42338635054e040cb2b80bf012a45f24a6c019046a0e4c4dc8a470a5e0e54087823706f206947ca9271047e0d6c2c585790b0e16048c0910720ca4304049803b1dc61fec401932f0f7a2534a019393238e192c45599191036119c48b80be9dc7441c832803b2d3623b48dd84c723b51fb613e91d881d326e45498393148e14bc1ca8f95046e08d41bc81a524e2183413f87ed01d2268415280d314a2185c51b47ed846a4602074d1030bea08d4306827f015e08dc2ce918f13722a4c5238545046e08d41bc819506f61bf41ad810f24fe144445787ed0382518c01f811f01d208f4cea8ee2a4ff1a34b149696a4e3281c1c989a29fb72a4c0879271047e3f6a938c237046a0de40d2837b0dfa3e544dc8a07141e268c106852f33a2380ca894fdb937208dc11a837b06f206940f687591fb626ec8d792198a4e4cec4df4fdb9fb646ba88fc20d2a253f6e11b823506f207b41bd8759137214d4297933b152d2a4e1508a929f2b08dc11a837b06f21d8cbb04a93821e08dc9ed8fdb05463e544ae8ab104321e1ca8f9923133601dc27c99c115265dcc50c4f9593b60a8c9ed8fdb1f2a256410c9219153626e45168911310a447c396838d3126271413e922aa43308642bc85810a4e179488fc77d046e08d4c42987f223e27ec1c58395145a1fa44e2511f864a0d3c55789951426141437a97a89f2b276c9ed8fdb021e3e54938988530fe48641a7894112b624dc11f85d9223d49c61518910a46b036c9154f95821e19243be80e50432547cacf95e70cde02bca94810b0c1a1f24d1288ef1f2919be08780e50c9208d413f860d0cde23bc3e4949b131a257c915c21f2ad9380e3068e02a44308d48bc8247221d486611b8235127e0e2c1ca89430fd2) (ReplayFast.packedGroup 6 0x19343fc46558f06001c08782a5128e08d4319827f015e53bc51e86550f1a27642e682372ee6290cb7989768113129411b8235000e194c0448385137e086c3c587c3054a18cc520827f015e043c07282350216444c8bf87c7048a213c1dc47c3894a02241c2810f050208d415389c50f86183413f811522fe3f9c12391128f87043c32489bf0f16086cc4f9501065e439c4d14089846a443c8bc85790b02022412485e523e11ebe2898006811308d400387210cc60a94319827f23e66014233861f11be217c11a910f22f2007c00b922104923f8c8f8808932c2103cb5091ec8a831924cee44a5846e08d40038653145208dc11a80070ca626942528a1b021e0a041538237046a001c329810f128603944d2820f0c6609fc05785410f5321443e4810500ee25c22a0d9c3145d129611b8235000e194c50d810f054a28b42528a1f0a2718f440944a58c92083c29993e32dae4b2c45e824d10c50ec63618304838f14bcad041bf909e23ac42887c9021e08d4c338e032a4903a62a38545150d001e0df81c701d2001c54983b1036a5c4c25282a5021e204c306851314362944324877b0a8214bc9f4959c8a83040c23394bb149614d410787af29a65354b1c80390a8221f2289c8130c1a119c28994bb1246212c4798849107208343bf83c5021e08ac5148aa5212e1c0caf695150c92616429787310d0e17dcb1c85d50ba21ea2289c923109e23ac42588f30efe119c11a89990a6a1c0c516899d124247ba252ca93000e0ec40da9713037e071c0878a5f054a204c558860d29b10ec60df81c701d210f4549810f01a60ec452f89c9054a52cc5588aab0436266cc938d1d14cd0ec60e381bf01a6001c54983b12e26129450d838b271627ca252c391070e28621d8c1c7037e034c074843d0af216041d88d1d2ce90ec600f8017310a3474045428db0de292c10a8976837f071c0038a93021e0a0411a82a7123e18d4b89827f015e06fc4d389c912761dfc0728217076e21443e488ae837f043c0df895d01ca001c5498a5f13420a0415381c7123e08d431a827f015e5c4c14681050f8e213ca3d899a851b06fc1d8895c837f2a4c003810f05020a9c0e3891f2e2606fc4a3828d021e251c0728a1b032e26841408235054e18d413f80af020a1f0c9dd88f3298626e2146c07712ed06fe54989a1000e043c14082a7038e247c11a863504fe02bcb89846701d2248cce888510f9206fc4a180e5020a48842fb80992c724c9413341bf9246212441c88510f921facce88a9313420f14087822b094a065ca6195ed2a2a14d40df80992c72255c08f887701ca041403a806f0f41071e0748007152615e42c38235051a297c51b81c7054a294431f861704fe04549d741c7952628dc52f810f050208d415383b52e26554c525877d038e228426f827e876b46ac89c8249048e4a54800867b2c624a5c235927a851b001c1468a93021e0a0415382350af2161c31f827f019e5c4c408428d800e0a9411a83b504fe6014aa9828c876b0a9433d8da685c30ed4825428d846a0a9413f80af300a144c55582e114ee0a32289c0af021e1dfc4a6828d14ee14c4a6f894e851b27f4a8140e9800e2a4c074828d0a2652cc4d345138a262a4ca5997128a27144ca5989c893b7554c1534513a9761dfc549810f05020a9c4ed95531276039410b990f10a2144c3e480af115f041403b895e851b001c1468a09115e2aac1c38a28915f28245499713021e0a044578a77054e033ccd681a714660e1c1c1938b140128ce5198527144d29de3c58a932e26043c152891f14ee14c44ae80e5139e266a53bca77070e287a457ca09046a22bc15289fd04fe19ec9658a85864a3df24fec78b0436043c0578a85070e27f44a14a85821e27f44ae48af94122a4c0878281054e2a4cb8980cf130a22bc519839114334e2c4f748af870e2a843c5821b070e1c2ca6688af114a214c45e88c70ab2439c50c4a0995265c4c52f8a1b14960e2c3be81c713e6137c9c54985834e66b2450c10f0502251c15380e5043219ec2ad987728ad0a36074800715260a3452f89a71436292c45081c7821e0a042938531148e28dc0d3891f038d22865498a5f0efa1c0c0878281046a137c13f860d2c0a247442394cd148e069c8d7913d335a0924153867b254d137e08780af019e28244a3428d81d2001c1468a3313922aaca49884f11d621243c5810f046a2284057827f09be18341529611156122863c58543021e0e9411b823505c2495c82f906d20de08fc14283691432432c46742e18f16043c06794df12b90a3607480070efe0b84428884b0f9223cc14688a1015e2a1406d80cf130a2536087894d145126160878029003e009400b821b0a62253c072810500ee2612542c0af021e26944df8531135e034caa6893a914303a43bf82e1109623cc146884f11d6043c11a827f0c1a22844df8531135e18d4b0889c491432a4c3bf82e1109623cc146823724ae075c26f99ad11420c6c49ec15b06b122860d3810f114208fc8d548a19422149c50744df846a09fc549810f0502007c00b893d054d0b861db94932fed0a363bf80e9000e043c11a828d0e6a183413f80af2a0628a44df80cf12990a3638195031451071eafb82a681d3001c549810f036a5c4c07484df1142078c0cb8a1b1452248c29a941910a2212442587eb2782)) (q (ReplayFast.packedGroup 6 0x206440e826104be0d8c11d8239078a20c40f5830f02da05ac36a86d32825077608780e5000e0224d11832503ba08fc9cf982b0619150640b810e85070a0c49f45138f0e25f2252c63d04fd0ec61ae920c86d30ce437a88c0855f14b4a764089800e546404442ad821e0a04153428393f6040c00f8017010a25a44888405037f01dc2ec8fe881db043c11a823f00ee3f32044c237046a001c329810f074a02240768283037e0a841568a29137e255c1b1835d041608fc0728ed9154e59944c842ad86d20ab42a181bf05420abc14180ed011208dc11a80070ca6043c1d28a2d12b20d8c1ae80e5155e59944ca4369837e0a8411a810f0c920da413f80af07624db449d96d70bb2256a1d8c1bf054208d413f9805050603b411b80070ca6043cb6787450e2227ac361899f071224ec40b89c686d31e1c0878649055a06fc1d780ed000e183431e947106d20d9c4d781bd2a510da615681bf0542043c324860d28e209f43c385330a4a19bc49d41bf837e03b44d38237046a001c3298a1b071227cc52582ad055e2944c7c810f0c92183431e881328e106fe157828301da08dc11a80070ca6043c54882ad037e09fc306863d06d2271432499d912bd0da60878385145a150450f41bf846e08d4003865301da2a441578283021e0da41c28a2d0c920ec452081bf0b1228ba1d8c237046a001c32980d3143e14cc19792ca86d308dc11a80070ca603b41418089134a0d740878237047e4632157c28301da022411b8235000e194c08782a30c660a9413f8a41015e0abc5488369134a0d7411f832f118e2134424883127820c3c3a9891686d3085c08780e5070a1ea446342af854a08d4003863304fe601423382a30cc60a0c0768089046e194c390810f004a292c4d38a1b06ba0e2411f919321f6187c46c88e110ca2014b4d9189028e462c8c785292c710a0e003828306d20abc15186330fda281a1b4c28301da08dc11a80070ca628a44df8a1114960e241d889f8855f0a0c0768237046a001c32982af06d228b45098a51071227ec1d8c34f07610da614182af01da022411b8235000e194c087864906ca286c1ae87af10265b5c2e68d0c86cb0a8455642af846e269c4d189c505425dcc3c3895f138e24ecd0b89b6850703b40448237046a001c329810f074a2a442a182ad0f160a0c15789a5134627141b2864921ce5d6445e88c9119e214c36497b527190abe11b8235000e194c0768a9105061e2c156810f070a2814516864921ce0abc3069500855f08dc11a80070ca603b41c2838f31f227ba141c0070c660ebc14187ed13450a0e11a80070c6603b411b8653075e0e143f68a0481db08dc11a80070ca60a0c07682af140a268c1b48a070f1612943c6863304fe02bcbfe85290e861c4450744a5940e001c8a1851314150da611b8235000e194c50289a3032e0ab408782a10546250450987872a3e6784a428a0f1c0e282a1b3ca370542253a157d1ab047e043a156c21b0432083c4d382a1127503b61418a110112043c11b8235000e194c514825f137e0d9c1b4826112661c8400f801704fa08fc8c390ff23660abc15682ab01da3c047e940ed8b3a043c11f822b04aa00d411e87fb0ffe1e6c3fc88db01da015c32686d50c364e7c40f85be86d3043c11f905e86cf001c0878235015e09fc306863d0c6629b455280b90c92255c15094f914950a0e0448237046a001c329810f094a0d9c5258a29137e083432a8957054a2a943248789293e21444298283015e09fc3068824850708dcbb98a890a8e083411a80070ca628a40cb810f074a2a9c36788d706d2461c837828304fa192a32ac367094a292c4df865514da08dc11a80070ca628a4044810f020602e4c02905f04fe0a143198aa5037e527a32ac2372ee62a242a3820d046a001c3298a29032e043c31e827f01a6255c072864b10a2643c3c28aa68c97001c08783a5046e192c0f54367894a08dc11a80070ca619540ca886306ce18f413f80af01a6524c42887c91022269449d819f2bc226ec69d89b49023065411b8235000e194c0cb81991286289caf08d3b14450d9e11b8235000e194c1b38a1f032e26ba1b3c237046a001c32988630f16078c1b38103300a536ca81827f017211ec319881090c7286c0cb89a686cf076c044810f046e218c0cb8367134e24ec88c9187054a0a144e282450492264a431c237046a001c32989a52286286a32ac10f0112195414191aa8f43236c3d04811843620440874813934e14cc51b4655894a001c08782810caa0a9c31987ec8c97058432547ed800e08dcaac8745063a1f0e36183588cab150c25282372ee6001c08783a5054a1954306863d0f86086ca49884d10a224140f5816106360c8c192875b0ec6540c3a086a50fda14cc408c9c50c9252723f6ca691eb229d23e1c10f134e294451b820f0a81195615285790b0208d43f6464baab20c8a252c01f002e0a841518085122262121d8c007046e0ec21b0c5cd2de5022604482a1003e08d400b911322fe091c0428fe68113043c1408235094a02244d38a4b041e0d8415387af14a228dc32485332dae51c42e6860d222a09fc08a8fe686c329641528235000e18cc13f980508ce043c4a380e50cc6150c4978721074a08dc11587830caa281c11f86d122f245dc8c290f9050e0d84157861f0b3a206c3ab88d90c96) (q (ReplayFast.packedGroup 6 0x8ae3c187e683d7083ca1141dd8a5e5df20b1c23302c505b61d78c4482d7191cba6412384a24682076c209163503a61c1982e81a30684bff408981fa600a014d17f048e3f9a003c019011200a4003816b061e162c2c085790b0e1e3431993a7323203a41da816c8113001c014878d0c664e9c11a827f015e0a8c15280e90482048c29280892a06251a044c525046a00a4003863304fe0a8c06880e90112043c11b80e50432540c076977303ba08fc503412381a203a40b5800700521e3431993a7054a0a8c11a827f015e0904385819f0a86198c390810f074a08ac4a78a371262039410c949310a221243e481eb107204149c4836f00ea01bc61d812304be1e8430f4241821e291c4aa878b29bd05b60749286805303a48d580e92272043c1208089155a033c11a827f0c1a001c14694c102da0d9408180d101d206d42c58237005208ac122824904c25dcc25f891121524a748f89089078e04a412f803b2cb109860878a07142619241d9416d81a2043c0b6825f155a040c0748089036a08dc2c080cf047e461c87f905f055602ec2cb85a123624eac8da416d81d2043c11a823f22f105ae04490f5000d034611b8235000e194c068894301d205ac1518a1b042e0ab43e38a2f109e0d24bf7416b82d603460448235000e05b406884a482db08dc11a80070ca60224130810f046e08d40038653054a28b41508a1b0c92287c044821d01d2161c10d949d0c1a033c23381d703aa4c3465a93a281d30d7c141808901d2033c003823504fe18f430682a50542040c087836714e219240b6989e86bf0224003957901d20a34a608283019e08d413f860d054a0a8410e82370ca615e41af843527a65f0c18698f70c825cdc7be832506c628b4528838313f50d8ec4f8a4b06c6291a21ac10f150229f453d864906c71494a38435f846e08d40038653021e193c077835f06c6292c4b98a9686c7022408782370f0e51c4ab9852524ae291c507989f064a0c6a1afc10f145a2a940b78a9a861b03d4999428d800e08d404480cf04fe18f42c3930d33590a0e04480e9000e0a84abc828c82db022411b8325122a495c18d40ed833e03b45218a4b0a86043c1d289771d2605a4a1e40ed800e1e34a25808881d30c34141800701da1e34044810f046a03a40b68a07047e18cc48f827f274e28dc52381dd2af2292a0eec0af021e039410c85250216137c3e0874d2782245a0b6c2372ee603a41418a430a8e05b4087830d01ca07740448007074a007c00b8977010a084403b816906be1eac3ec81912af23a4a1afc237046a0d8c1af8fe082db25dc1a68a5881d303a41a38349132d03a6186810f01ca03a49c688510f92549450b80af00d603b411a86d713fd03a6186810f000e03b411a80e902da08fc319827f015e549410b87c10f8e4f0442789170e9a0ee20b6c08902da001a074c0ed03ba0c3404480072af2001c3c68633274e03a40cf8a9681d308dcbb980e908690c3e1878a6c886b085c08780e5000e0e9411a863304fe02bc18795a9046e5dcc544816913210c3e0449579000d0c3614181dd000e03b43c68089021e251c319891f274e253c4aa830d047e250418784352af2255a21ac5530a4a439c220430f868e24da186c237061a0d748c6430d846a45fa0eec237046a001c3298a2f046e08d4003865303ba25c2156c235000e043c319827f015e5492141c2a301d907760768237046a001c32981dd0f0a0a8c50d41dd855a08dc11a80070ca6250c07681dd05062812156c089046e08d40038653064a0d2cd118a1a850708dc11a80070ca65dcc51286cf02d2151c141878d01120ab44f78a83143660943528f0c855b0a0c108810f01ca022411b8235000e194c1d284350f8a21343d881950772286c10f81d5015e57ea0eec33903b90a0e0448237046a001c329850504c355e451441dd861608dc11a80070ca6250c076810f003e005c0428077047e3f440dfc2a306ad03b6076816b821e08dc11a80070ca6250c0728a2d02d628149cf881d0f92526c4b8416b846e08d400386532ee628945179a1f12e103b60038089055a1e4410f99c5003e005c0b58a83010a244407681dd128225b40df8a1483bb043c32483a5047e07744aa893712b61514385957483bb043c11f864901ca245c40e87c90a82526c4cb40ed803e005c042810f074a256454d899514262abc0728545033e0844b32835d01d905ae0038089055a688c1928791043e671408783a5046e0a0c0b58959153603942a2819f03ba284cbb98a8d155e265427f8169042201dca6b41dd821e08dc00f8581002e09820b5c2ad000e02243c8821f338a0a0c0878237003e160400b816b12aa1c2c0ee894104c30aac11f90fb05e246549d5919104aa02147e741dd8112001c3c8821f338a25542a2810f0c92688c19283a5046e5dcc4a9895b126e13fc36787810bb24b9a0b5c10f01120a0400382ad043e1e44ce282830e1e05ac130891103ba007c00b8085037e08dcbb980e90f02043c32483a5131a26242ec870b0d9e4cc2130c2610422265a130c089000e1e4410f99c502d6043c07283a5046e2a7450a8545033e5dcc547899702d255aca4d41dd941e282c3d6816daaf228420b5c019021e03942c585810af2161cc8c80070112688c19282ab03ba0aac08783a5046e08ac11a823f273e3b648bb90fb2316) (ReplayFast.packedGroup 6 0x153c2a698cf0cf6179c2be89e6845b26bc11684071e8508b617b8ebf12d2119c7a68f2d09925b841168f0485ef052c4d789690a9a15442e293dd003609f4bc6422d85be4c820a5c9af12d208b40a58f4d080e0faa0a5c22d112a052c3af87670e7a26bc4b484670b420f6c4cd83dd080e3a847a584c30e4e3d147a3868512da1abc47a88f710ca223446d899f1e7e143c224800d05ed267eb738ea31dea59cc746499b92d20fac79643db845a26bc4b483d107b61c9c7a583eb934623f21edc96908ce22542d0975510ba238c1e8822d029626bc1ed84c912d25b847828e9b11fa3a0c4cf849087b7168416f9888845b22541f5899b136e0f0c264836b09565b84341822d0b7a3bb476f8edb00860b7c1ed422d8b4208b44b4846713565d5479d8f0305be1ad447a87f90be617d479796e71de526ae2d0822d10ae21743fc88e30d6a0b7c4d585f30bea26d4b738ef0936f22541f583c3045a25a42338eef1f223cf42de93cf2eaa215c1b58683136d266e44a83eb078608b44b4846706d61a0c4cd93cf0e4e3bbc79e85bd2eaa215c4dbc7f90be617d477f499b93363e421f5cf6f0ebe1d9c39e83eb1ee526962a5854f0a9a37f4726850318010fae3938f6312d20f742a5854f07d6227e72b899d18110fae4b483dd0a960fac44f84f917c90fae2a5855109ea0fac723496d8a9e25b428084f71c0925b62a5854f1cae13ec708489582961d7c3b3873d135e153c2a68ed71d663b5474c8599134a08bc3938619112a3b044b683c50fea217c47e8ebf136e3af42618ecb132e3b3426a8e50936f25a423383d308223b3247ec8fd12d1225676b8ed50e4e26942cc896908ce225475f8407134712441b5899f8b063aaa44ac619045e267a0a5c9af12d2119c09f814b1dae3acc76a8599045e1c9c30c89a3112a3b044db8ebf133f0f0c4cf49b792d25e84b6f48959dae268c1178ed5087a25b444a49a38d0a1a1c4d18eca92db25a42de8ebf11fb101c2434895878a186476b85990fea1fe444a88f51e664c9c76596e112d918662f985f51d825b9c75a414b829616742d08f90829704fc30c88fd2dc225c4b708f13023e00fc4b48467264208f479e880307ba1f547c4814b029a060c0dc8e851d2a034c04648fd827e133230cc13f12d25e8417a803f135e25a42338f6f0e4e23f4993856d0bd6198c30c961311c126d62a7854d1e0e5b247a948fd85ea00fc47e49af9ed63b9c1248ec69357153c2a68f112d923dea4d3c6b50ada4dca4d2c6830d0a3a0c76549a3adc23ada4d0cae715be149c570495d92ba31d24cfc5bd26e1267627c85031c09266e3958f2a92d325a47b1854b0a9e570a4ccc6cf0f0229824cbcec10a1e3b2a4cad7eb18b126460ad89a8931b2d0c2938b3c8aef05a42bb49899e6e2faa4bec9771906149c63d49778a5214d47164973928234da4b8c96d1d623a6416f8e9a92db3d5478982dd1dad0dae1b584d092d325b44b48f5108e225c24b6c96d12d35b144b4497184fa3a421f9c05707e525b67b7846f1ea125a62a6855108be3dbc23d8e90820f0844083495f81ce54fa4aece5318ad256eb248b67070e2da224bc34f092e5eec18f87591fdd256600993be92af01146aa495392a625564aa8bfd09ee2fd24aac4f92df1254e71e98bd17f1227e1ee8e1087e713540c181210a16227c3ce888d07e524ae2fb892b33ad253e34385990e5217d435a88f5265e2084b46494d8b463ab21edc59f08ea1c9c3d283da928f59e416546d98db205cc27649438b4e3c9a4a0cd2f1a6214ac6a3493f986e14bc6a348af909e23ac3bd8649115e19c249dc5312a0524de3bd86172c21071e0cc81c6926713fcbbd49318f0e19c23f6c52f0fd924be0f8933a9243082c29b9a10903f086407287870c92222c440881f0f962394a8e491f8a6627c246bc4b509d9231eb1c8865265122be324821901ca214442487c92782546a450c6491325019e03396ec90fb02e49d4486b83621c74bcb48638a624f8a41ec7912db520eeb2384630c0a1d0a414c8c910a6646a412c21f0f226712409c0fd005916fea8685be902303540648540900f12d4bd195a68fdb0664a30963f2e7d1f9e0cc820f33951f4610c94588db313acac386d9058d1eee14d96548b0321ac1f843cb8b021714034802c870314ac32383ca820f039c0b480790702041a3d7d33b03de569a3d6c53120ad1ea62e39912884b1e0c10a807d0849006600c97ec8f430064c0b4771803266923a6c01932d9115e00c84568e2b006438a445b8032116a37ac0193309148e00c85228daf006441446d5803264da369c0192ae1055e00c81568d1f0064a74466f803263ea32ec01929c5195600c93cc8ca30064a28464d80325bfa325c0192be518a600c865c8b7f0064314458d803240222c5c01929c1162600c86508b0f00649da457980324c6a2a0c019263900b600c802c89bf00642c644a58bae57f221ac52b0c8e185c3bd87010796247439743c79a7e1012061c0c30e4e1eec3df88e311c21ad41dac56d26150ece12492fc86cf00f41ea4365a0ba092483e436383f2201a1afc34915150c3e29589aa857f192452a42ad875e20ea155c7730ee10a3610a992685071c4439e41238246622a130c1a9057d097e10d868e828f02840a3424182e220f20f2c47f03c908ce09787d0821f0064140810f285d)))) (q (q (ReplayFast.packedGroup 6 0x2c6e29a8c2e95bf2f5c27c8dd895630ff42e54aaf842a2af2556c3ad0f524f22555d0790dd241f2198c3310672357a553c6df0db6137a2a6cb490a992a9638a85230a41181630287749543008c0bd4a9da7e21dd254dcba51a823d5c6a74a978d360caa3afc75f1b5d2a465488a97255a1bb49504a978dd61bbc9524a93a10e4a4c94390d508924a3a548d23f24761ba491b4a8f8c464e8a39fc0070f1a19bc39f4a8d83ee07c40e94a8b85da42ca15dc2bb00592a260bd820494b3296494c4a878e762712326d7ad0c992a0602f976a94fb07dc0fe813c8e7b161c39e4a4b8e2a292a53dcb99080929de38a851a944b2894b1a4a7580721f543de945c85db0ba4176916494e31cb4395930094db17a41ac83570b863ff2534d0cf098e498a533d5f52ca929962a084ec8a13659c284489f80c213b2146c28d09fa13d45ba8c1707262f42146ca65051a0e4c44f428d979a330c6ea828d1ba529965b88c9318460a3464a4a61a2ba4bd416f922294bf0a942f54a5985ea435252ac69b058d1fc604987f0948f10bc52385ea8a3314645254a47854a291a528c4fd1cad292e3028464948f10bc0464a438e5a187a520d2e9244647f494882b325b528f68e891ab0e5a473251bd16322be1cb489c4a33b19a0ee2345c32f047e1a2a517c1bd185128b604a81b900720304b5c814894531c542904449824206e401c84490f9a0532513c1d92edd2896a5196c8896700e425996ae818f192c01684bf018e288e291845501590b4651182e905a2431a511d0cf05ba482a50fd063048a41da50dc5350a4e31b250cc1a900592856054846286630cc41a58d6c912f4abcbc148298c96046a413c8292e551c2e10a807d2b7d1a2e12c98cb2719125e37a86fa85630ad424b40598e16083c28298e1117a229447f83c50332144445f93bb1072230441883a10f063ddc7bf836f06da1a2cad08095028605040b1961d269a225c02c882719f60ac2509d4170bfe122a42ac4f710a9284625a9990941f168cbaa4a0b821e0a5232bc1f7278a4c3432b84a69413167ca204a07808e265a502c7130e8128062a0815903a1242e28287832e9e242cae749fd814e08124fdc0e70c8e558a4fcc21f287527ce17a957c80cf039c10c87c711d6545c498405b80b6019a4f8c05b1aa9255e02d89568f53016c3d440f780b603da4f7c05b33f127ae02d9752897b016c25e49d980b6650a4e4c05b2c99178e02d85e2938f016cbdf469d80b61a724e2c05b327926ee02d96ca9373016cb8549b780b64fda4dac05b26f91a6e02d869a935f016c99a49ab80b656c209ac05b0269163602d858c934b016c6ac49a380b645024cfc05b284d21ce02d88729337016c9c3499780b64cfa4bec05b266d1dd602d8774840b016c102497180b61a74b8b496d808a3c024b4c05b03964cfa4a6cc9d12f91a6634c8322927f0d2cc3248fd87a210c247bc79d10ae5aaa44ad37507a521562828c008fe3513401d962a8faf1a144a647d38b8a10ca3b6c4330b8a17923b3c5750bc91d7e6d684f9178d1abe207957c8c330a8c2f5456ba2221ca49b04551859a0d522a7c41703e515365648ac509ee2b322a5c0112a55016e02d8f66889321944468efc880f24fc29a852718690f6e2e2840c83e713541f5964b2c39016e02d81f31e3508062f582a5011907ce02d876d04020c843af81f31dd10bde023815e840738444ce8be483f70d7493f4125add2119208ec67b27fd016e02d854b0a9e2f7c7b1405b840604747738f6b12d2016c3b382f72d9e0a8cb2d81fb027e13140928e890a96153c2a682491d763b347438ed5177e3aac39685d9132e398a0fdcf6b0a9607cc0fd854d1d4e074c1248ecf07b6101c2938c9f0bb23282203cca90bb2329a1edcc990bb2326a101c11d1ed625a41ee840f00b60b3418082fd1d4e080c4b484671d7a3adc767859507a6010478742f780b608043b6835905fa0c8c1ab414b852a0a9a08ec96907ba103c233854f0a9a052c794811d07b63a6475e804110aa21843eb82f7059a3b3c0a643db8296080c17bc96907ba016c0a585a7188e1d9c3af95ea8407153c4b483dd0a9a3ca408e84cb2dc20b341018e9f1e463c0c01f81bb029a1f343e9932f1042200411e85670ad21674b4687f11e75080ed0389688297052c13e82f682970bdc02d84c5060225a41ee840f08ce052c7598ed51d7a3b2c76686190b360f4c42b885b0f3a236c1f58ebf11fa3aacb2d87210c41052e0a582f70406101c1ed42038096016c180896907ba080c10081f303f61db40428355003a121c191979b2dce2994492440792d20fa41ee843287d713549bf43db85ee052c02d830112d21d9c3af83db11fa3aac3a1965a87b7012c77082471cf2021400e80db2f350bde0a582f686d7135473f42f785ee25a41ee854d0aa25e344ac843285ef25a41ee854d0aa217149ee801b2f19052e02d830112d20f740fd854d0aa2052cbc68013004657dc0af414b81a625a202dc05b135e052c2d2867b06d615f42f2422d8076585202dc22d029625a42a7854d08fe016c17b97d512e10bde4b483dd09863d8c7ae8f5109aa143c4d2405b92d2052c23f83dd090a08b42a7854d05ee130c7638f631eba3a447738f5109aa143c01d809500b634f42b582fb1e150bde76382f71cfa091c77342f7829626bc4b483dd0b4a) (q (ReplayFast.packedGroup 6 0x415e63f85d9190140fe15a837d203f1d8c75650098416519a7fed4bb2b853fdea4381269fdf2a9c34741df8b06077a59dcac1168213fc59d4015802a503a7f4cd970bb23652751ccfb2f9e10ac7514b9f973e10127f1cfe305de0b5c8644fe3a42e0b7486b4fe1a23642bc16c913492df1a6c4b74fdb9a5a05a45cd4fd7856a0dea7dec2f129e532664ac8047010a1a3ccdc972c8aef13e42bb47e78a521f9a4a7c2db129d25ae106896a929711e44a54a9584263ef236bc0070dad1c2e281870a8c9b19d432646998d421a624bbc53312ed20ce34b894683272a540c944a58f02129238bc34b10650af638b82bc94231e0464c47198e322842502c7911409250e17e89429a071a7c6814fd5885a66627e9c00709bd08ae282822a9367082c4d944d78a5e135a7e8c77b27cd25ae2a2896a892b14cc24a4fcf8f02571a4a5c5f512953f361d196649f7b1924cec4fa78f0251ca7ced9f72b0d1aae3c086aa8e6f1de439b483389fe20ca49fc4ff127d3c7e1d38f1e9f2b1b848ac4651800e19427c8ce1d0a0a2f9a7c4cb73069a39b24b7c62f000e19742c485ca91332264bfc8e390efa38c244cd7cb115a22646db896f16453c46add83471e213e1e1a68b2e951f119c5474f7fb11a49827bdd6792d913cde0038f369eef58d42674f738922570a176c2ed2c053a16742915c9eab5cb47714de79bce3d541c88393186d3dbe661915719893daebfc877d1bd93d9e18f97950af13d8e96e909d08da4af27aecf5d1e060d0c6e04f5d9e063442729c1b71855389e1a4834717212ff61a4834717f924ce7298347069a379244cd42d113256ea456ce311c4236f44998bec913322b4a75885102d223147138e25113231e27aacd19072a31826f3cca31bce0e3c6a9423786360c8411b8aa68d1f5e54347416f979e2eec5e88b8102de2f2a7a9d35f0c353d46930924508ea4972007c00f17e13d3609b82049b0336046d142bd857a0dea7a5cbed177a2fcc9b78b6c9e57491420892509b035d947954d079e96341c68c83891b01341e9fa838f1a0d3d2e63093f5189d3d1ec6492ee9e8b1de435686f29e872f4427e8dd29e7f2dd427e8c929b0f3b0c6d34cfdafea10124e0c9c119f903a60748d869e7b15042774f3b870a363279bc5891a192a2eba88a8b178d3cce10a8bc89e5f0a0c0d94f2d9e5a3e742358fa69e5b11e4236901e9acf333411f8d669e5735ec62c838d1b853c8e26581351e513c6e6168d0f072634a2789d8651e2314c42998c6680431df4010855a830340940c090ea80b314a402c4b3d967a1dd2787d11d22b6455488982b322713c368d59139048e4002785c5e109bd3c1e394902a97f3069c5fc4f05841a0ee2781c33b06921012780c7110ee9272e4e58fd697f307e41b181a517f13bfe7de94f31ffd3bb694b908708f249ea772cee51dda44fc12890069ddb094c12b8fbc9dcb48ec89082551fe139d673a912121fe093489f4e759dda094c12291b098f71d8c63d4e719dca39d412582451ce13bf62cd98dd0c3939d67728e75048e3ae277ad12b24ce09547fb4ef3ac5a08f2778d7c529a21622777c1d102b23412744c7590eca1a0250ece89178e0d245f14a1b943a286c63a85291c150896112811a9ddb465c124923a9dd3001c0ea81d7008e1b4a773caa71d5934160fa80ad0af102f601e80bd06cd06b60fa81ad0d3e0c8a681c377026e0b2a0d7cd051a02341caf28d0283530dfc0d48a5506f506b60d781ad0e3d3b8e1d58579005a081409b83228a47148c50a4ee1860e50ec1654edf9ff249ac12a912c9db708fc5d94a89933e2a2276cc52d0a5237c24ecc9d93292137a76bc04120793b1ecdd8ec706760d0c5ea4ec79d8e101267dc04932f505ce0b98cfa9dab5e1c26f8ab18dba2ac2767d199224609249264ecd849a094c8804ecb848a477a763c34d06922e5a760d45f20a13afec6a925c86cb0d948244ebd8b5a58ba75dc3a904093ade3c686811d6b1d943a14eb38eb65ada758c02d12fa04d42674ead864268041914eab89024ec2753c57906ad3a8eac38e9a85c30b8482f4ea18152148c2324e9f89025c2274dc3dd2b853a661a6834718c93a562a085791c0d3a4e1ff802c9d231414b7b4e8da36e11ac8e24e89869a0d1c6d94e878b361c9cc6f4e85ae4e451a741c007005939fe69884411a2139f634391649cf30eac37097b90c0e1dd2733d16320a211cc8aa4e53b1562f42728c405173614146984e479c8e4212726c0a70059391e23992109c7b5dcc5ef4e2da2d2095c7e14e078b861b8a5bdc95b16f537f603486d29b4f271434d83069ab330b42998d24801f2fcc5de800f175935565e898611bc934f65f28bc716d629bc5ee4331aca60cc4bfd8bc886630cc4b274a8b8a022f52176ca8b05da0bac8784d2f84222b8268ecaa70645343630584de99f712e42764cef93724eaa653cb8d3016339a37cc7810df132663c187791ccd2d0e2e2994893370ea43ba899b168532563b781ff09e131ee30586f4988b05540164c3ba5e640a420f92c098031d8c6004449a19e496483b925508924972611c535303130063058aa697f327bc38f4bf58b96137a5ccc9c52b492a8600d8aa096cf11449994a9b95361012556caa70ee91b661d687750dc22ab20ecc1d90db12b7e56f8de6969317ec5a1c71709bd2cf6aa386dd09bd) (ReplayFast.packedGroup 6 0x4b7415992248cd3044c152835921f6129c003811917f200b416683570c1a0c943cc863f2c6627644f782992fe2160c5528317097e62ec6d1894d0cd247341248f0e8cd35f2c6288da30cd235f422098a50c92335c5c349f793ee344461783931a6d39fe38087e69b4f09248df4bf992fa04cc1834aa395462a7617882d7245129ce10a944327c52926343822c93ef27dc6e1839518b127de1c789f6901b2e6c6968d3109f239fa18ccb031a222e6c69694751a6106b60d694bb063111b6a7998ac86330c640d6846d00c60a9c042804504fe09b467d842d06ae0d640319421000e134417e974b154e0c8c3a5c1ef0ac10c660d694bb04f209f40d6846d085a33ec03182a712b25084a8c8357063218ec3168f9d1e961b0614a81f10ac11036206908f0376410a2fbd84518c910360de81b721b90c661408359059a0d5c20783190bee0a5432c875d14e63d2ccd1933b02f210340f6903e8bef27641408359059a0d5c0fb81fd01fe4f2481f96b32ee60bf4206c40d0b733b04abe98ac881b10342dc8fe922c116e68d6910f209644dc89f9135012617dc132880d0b711036a79840d1fd242f496792b51dee47e2206d28521a647b477b9278863308840e7958b2895072683c823c835b11b41ac8357085a33ec03181ad03921b040038319022a044c08c8083053209fc7269773081a122cb2a90a92ec510360038a9d31890c661ac8cfb085a0d5c03182a7010a5084022827f04da0c6420686bb85721aea0e4c1ad085a0d5c67d80630e960454089811901060a64003827f1c9a292424590692caa02ac2bc81c9005929261ab800704fe3934bb98359064a292454ec97d005a02ac9d1852294931b5c13f800723223ca4016886b17f11d2e236879919f610b40d6835906ae018c15380852842011413f826d0522369c18c840c8db35d2c26f440d800e5d2c26f83f9151e3dccc604319aee6464c7ce41ad88da0d641ab806304fa09e400386d90226046404183190c7618f43168aa71f3a1e6477197f1035a07d468294ab08aa10349f987a8835b0d5c55399cd0646639c0d6431984fa10b41ac82cd06ae33ec20783190c5618e47ce85230cc362b42fcd57d20a211dc8af4523ab86630224dc73b0e722ab218cc6d90532020c08c8113000e09e413e842d08da0d641ab8cfb00c61e644ec83190ed617e477197490cc2008c24d8d050646249c17d8f28863327640418007035a5dccb51830d0bfa58cccd18523060e08141bc897d0b1a0c6422c8a9c835b0c540998317040a00b44f781ad0ee91b6613c846d06ae018c15386d90c7618b47ce91ef000e0d5c553806328420d6467d874a8db3018ca10846d054e001c13c842d06b20d5c67d840f0db218ac31c8aa71f3a29248f7c2951e97197cbf14a4986b20d5c3a5c1fd1e960c8a36cc2a70502256413c827d059a33ec36c82950cb2606c53999a30b1e1d2c5248ec08e9762b4a7983d322261d2c8aa46d98f320a9c67d82930db21d8c26899a323b71e644f74bf981562fe287cd6b10e8d3d2e17e84d09c9b0c540998e4d040911b62368063054a0214022835906ae10b467d863509163acc744827f0f760ad4ce98eac88db530c2364a49aafa4b0c95891f51dee436a236c063054a0214022802f284200544ac835906ae10b467d8325053629242368eb31d1209fc7a582fd2ee60c8ccf381f50d020df490d878d17f34e8c5fc4f4b84ba3a249bd8307056a59549d18f4b318262ec6cb85051b4511b600386770cfa18cc313862f1b4e3e7426f83f92d663ca44358bf908da3b0412490f894930a6c3318359059a0d5c2078a491d1209fcbcc9655274662b4a7991632ba24552524c35906ae19dc33e86330c5e369c26882fd1491476623b98b4a3ab2f3427b8bd4a38f0fe422784de97f3570c8e34a499492001c33e86270cba2a9caf48bf923a929267598a49064547560f795b8a38f36048d64899ab8622628ddc63d31f146ce177969aa3631dac600513da27a10128d7c2c92f5a27227a6d3f30ee904ce0998f4c9aef0cd46bb4ab19562161a8d0c487094e67ea8cac045039607344f8519385fa16c28c8c3ab026a132a89ec34d2279463ebef86971d7704dc0998ebb0589460e20285dd0bb2349a82dd18320b5462e300846286530ca45db4e2397de388c27f8e349e031e2462a46998d3212fa3dcd1470f724142302c7911e0118063008604a30b145426551818caa661a8bed65b334545de84684712561456610e943a88db4afc23692dea2870d2cbd54cd789f208543348cd6a28304c417b500b8fba402a89ec337172927662b896628ce719cc4ec511fa1364b6c23892eea0f3010c83c50ada15a263a88cc5dd0bb637a288acc9516792ab61d58aaca2234a4c84e81b721d54406cf4957d249a1ba4927446d88da427a87dd737303543e68db906308da471287ac7770771439e3c099daa1af0dcc865d669059543264ac86faa18b5bd4b5e50c1982a0cd46b950ad8af615cc2f350a98dbe1b84553844f0819425eabd8622a11365cc0425085a6423b5e01e8ed6a0f300ec01f9042a0d341a4b2a506fad626674b2a506da1d2426c0db929094eb06dc53a4465949a1192834d99d2dc91d9e2be87669af30e4c6bc4cbd99d20e3465e5065a58e53cc8b3505fa57653cc8ae505d8caa129a82dcdf50bb237ca82cc6471af9))) (q (ReplayFast.packedGroup 6 0x1632063c0c7011a52ec0d64a399b6617646d841ad86b206b417e8357018e02341529773147106b61ac8357018e023408c81132e5e631c0d6804705f63d54bb9875b28f202341528a398bd62f7cc6041ad86b20c1c1ac83572ed2031c0468299022a5cbc18b82b909a206b413f965504ea15cc246962e835b33ec04682a50bd60454c63860d1d7a119c31e80192716172c320875d28f23a8cbe581ad2359288e6cc8dc3070a320a509c391071e31d2456c41d22c117e6386874087675834c868d28835b3144c318da2818f0ecc15280c7035a0d5c1ac82fd0bf209e4ac388ad148e0124759972d010922b613c8277059a001c20784310bbe178433f8679138a137ca0b8a131c9a4e8ca6195c28bf3031c0d683b306b20bf416690ef06ae0a6c1528015000e103c192806b0bf209fc02280852ee62c34b96875b0ed63accccb85cd085e300421e94c309963ca428b8957040e22b42a6895301ce04343e088812a86329c50b8f6e915b28e495d45f9854a001c2d5867b0c4e2a9cb968085009210c21d9c0c715be0d5c1ac85f905fa06b4a5d83b28a4731442ec984487675dcc14c800704f20b340898115115a291c2d78a230d7a417483483b30a45288e08a8113059a09e414c977307ba22b6003840f08621d9c2d3905d20d22a3cc2588ac8bf317e4a5d8ade8bf32b7c08a827f035a2b7c08a811302320204041835706b2031c00385ab17ea194417e90ef064a561c2fc842f149a5e44553849b1dc65cc45118f228bf316ac30682cd08620f7426086c303ca18fc99c99830bf262ecae18da3193a2a922fcc5f923592fd6cc3876b21f65c3477142dda4260b7486a4adf818e06b40038959002a0a9cabd835706b20bf464c8adf04f20a3c6c98a47009216bc5fa8ea73399364e1ab835905fa0b342188a8f275657a40f785612b0e103c2488e1c95bf001c4ac8015054e0d6417e8c9906ae09fc2d58d930862012456f4d93823a5e444eb95e899330d5c022827715bf3a9c6cd446d88da3c3a063c0c706b10ece7338cd71f2e0ecc8e843199fb60c6252cc2f1304525be52c9138818f06b4063958706ad128e0228a0a818f031c4ac800706ae367c251842f0cf6177c2f0867912de01144b68579161a673426f827709a2011400a8959000e32648ca8c0101ba114c09284c892df367c251867f0abe031c6cf84a30cf617842ef842f09a2103ca10896f161a293e547827e92df0d5c1668007193209fc36d8aa70c12284c456d5c31c99128e6cf8357018e256400381ad064a25bc7598e891c32507c25180af008a15e475699cd115a119c06e95530862293cc60986915be14c466b4a4f800e01ac12f98c10a9a04241f087c70b12213c87a8680915b3a24a0f8431298601140428b0d04ee3a244ac806b1d36364c24081471e26117c3bb97011cfa12ac52788ac9b273a2475980072e9616242e58f36913322646de4a4fb0ca22666c983871c65128e1ab8eb319322564003832500d610c402480850af22c34756827f1d82180c34087770f262264529854d149e3e5c2514a4f9e9661a452789549e974b2cc1695f091333acc0248959000e15e4756827f0c061a043c982750ae63264760806b1d36532c44c4f138d024e5cbe04ec184fe0c1c15a87ba91333a24a0f800704fe0c1c15c82b50b12595425081d71b02226273ecb231b7a21e46db4e198536367a4b7cd9f018e06b433e867706ae001c313862f154e32644b783069bb73d8c8ec9176915b22b4c2e8dc11b723d5c5e448ad9c625fe44564d9f86ae0b3406381ad081e0c941538ddb0b9a10bc5268e191cfa09dc6cf4e7d854e55ec4ac849108c24e8c7268b3b13ce388cb688bf89c9b4e8c82f4e1dab86417a70ccddb085e031c153835704f2367e6cf84d09bb706b406382a706ae00544ac80071bb601242bc810f339a3864ba58bf49c3309e42d6862905292fd6314829504da2a9c5fa4ddb835a10c26cfc01512b2001c02382fb0af2366e08795229afb4af4a79915e99af4bdc8e6824922bd20364b9880c97f336e45e484ff1b81128e8e892fd0492458a063c35919ae001c04180810232044c08a8bf9005a029cadc80c682df39f488e40c78232044c66b80830102001c5fc802d014e08140b081ad018e0c941ab8e4d02f20c1c14c8115022602acbf380a70e8a0454a65813f0226128c152806b1b36291c26194bb0a3a35f45298bbf3176368c4a692cb14e605ba6cdc1152996044c2518a8f297635f6ae18d812521335e06386d7822a09fa334c15b0dad031e08a865104f206b41ab9587018d17e66c08c511b463c4c2d9844120b1031e0418081000e044c08c835917f200b404882cd022a0a94081840f0cd210bc3b380c70bf2335c93d45f98bf255f47fe915c99af4b0c95e9147211a1684610c1bd0175031e06384c88cd352ec33449e79c3a386427f8be6924f42fc876824921651aee1c98d9a8cd3044c0d682a506b210c41ee85ad21f6129c0418081000e04645fc802d06ae045433498a718420c1c35d8315124e279a610c3dd059a1834192813f05f6130ca1896c318424a449439087252611c474d4c2198420ace97491fd25b60acc9114c21854a3a6c5df8c21154a1e1cbee8cd719413086be58299154a335c610989f02de31742bb8c60984319243238c2099af14cc2968ddb070a367a552d2eb23fe) (q (ReplayFast.packedGroup 6 0x3b869658e0d24de3322517cfd9310a28bc77089f68b6719242d952db983a14d45bc4ee19bce59e464e4a2f9fb2621451789dc92ab2efc2a689550cda60b447488ef11ca20c43e493c129362eca4aad2d912aa2efc2a68f8501ce19b447787c9293647cc29a8b652ae62d82068c0d11dc14b66508877d0f0e39aa409c0f910254b56b0c86b0a5a7001ccd681590da54b266888c59071235ea7ffd1a7048e3ffa963d02b048e474a624c38318914b164b78e3f22354ade7ca835488db11b495192b58bd627fa959d3db06b14abe37486b0a55b3dec9b552aba4ae57a2954cdab071e31a24b3c75b12cd4a9e0db90b6a54b1dbc277511b95465f926d4c5a51b51438e17782f121c53fae7f59189048e446a951c43b281610ca950d147236e091c80740ad815a15027f2c2471fc94a764dc93fea537001c31c85870e811a7e34f95ae99ef346467b8cb317462a546a74377840a0ddc6aa528f8af20c8a946d1392afa49ea558c76515611f4e9ff87d30bd54a2e1bd83790eb25622944d7571fb149fe50582a6913b2274bad4f3b9e7636d293cce4d054d49c69aa9700988f311cc35526b8eb649aa937c649313d49b62ec866ca38317649d051b99282354a8a8c1a70a3945262ec8fce97672e346b99351176540668a89019048e4702808d0112372091c8a4526b8ec61dac59e52698bb266f2933c139316542d61dd83bd2675402605c81089eab2c0c6998d2b201230ba623d47f0cd911b62368699a7b6031a236c5190d3211b490a83ab000e09f4063801512b20eec1de8c47008e0bdca108579280e017cb7195e91eaa1dac36d87a11731311e04685ab0756001c623862b09364214bc884308d33031c1dd8959002a11b490a83ab000e09f4268804705ee26942bc9407034e13247ca869888db11b42078a02915b22b48a350858d721ce43d487a0940751b4063446d88da146615080c688db0d54166800704fa031c0468959074e0eec1de846d008e50844d2806300be10c42d2811d31ea1d9c4dc849720ba14646ed905f0912570a236c355059a09f4236846709a216ac36196332e6216e2236c0c7077a0e9c0468355059a09e450184d105fa16ac36186bd334658cc4ec973113de10c437184e708d9280e06383bd074e02341aa800704f209f431e862d09a20bf435e8019210a0ff436e941d086256f40fa8a031371421600a808d210a414c3d45085886226e4829c48909961454794503d995a33c458188171a65103620694f3210a0f5443087bf20a642c481e99d72169313e651838b189d289e51384ce942b00f4828476f8ec61dac3b78b3c8bfb17f450a4ebb9d760b1a90ac34f018d414e0db81bb20a535ce6b98ce7286e4e7a4b7d21512dd48de61c8d57071a342290aca5922ca0bcc859517786922de289bcdbd312a31f27ebc71b1fad2ff65fe8dcd069a45da30ed2150c393dbe128825722d91bc63c196fd0f061bc24d1c9a3226e3dba914d7290c3d27f605189fc9edf268c7b75225825e2722760c2b91d81488600e81010265486e93792750e5649b278dc1771e3548662fa9192951f2a3cc684f1b81fa603a61fd813306a2b5a509ca131e3505b60b68c3f16d20ce463252178a62008290ad35f07ad34160fe8d04a4230294102520d87fa2d2459e520b88ea41ea4cad8651329481ecdd8b9b06862fc28ffc1530396016c01651f981b6526289ec20b15913eee10c820f15650ca6194913c9cbb14bc72e4f43806e010c7dd475f8ebe3d0c28184f5179947ce6048c1709ee30728f8cbe729ce2e128f7cdc11b7a14145e442bba81a0aec1bd4ff3a49a3fcc12a9122a3db59fcbcd51d98d721afc26f51ad859658d4cf8519781aa032434749c7938e03728cac0070b0e507a8c9c59d26f208f27c3d193068e3e1a8c9cabd06922b328c8c185030e3eba8bbcbfd179545ae5598abd158e29bc567460b8c16037289bc27109bd443e18296610611182e05082730c153d4e2cd8f5307b143ee79f8c6ea1eb5b9413f50dd8b4e1342854d2f3213611ec977508fa4c2497423d90769eff4954930846f24b92f167bf92449337001c1d4899b0ec63cdc34d837a96f7368c4ad85050bed256e4ad8b7b17ae0e145e245f7b08a17da840c47324a941667fa904b8306433a6ccc3371759364e6cc8d9289ab4b5426a92eaa08744bca79924ca07f4c847e14ffda25653cc9244d439a8652e27edd1272afa49127b9c9b909bd3bd655383209c9b197c7b94e2d9dea38b41298e4c9ee703fc14a4f6faa62137a7b1c3351ad93d5ec298df09e9701dc59f4f138cf64e8a386c70d10793b8e86c89549d832a9c18e4ebf97c217645f14ebd82660b2a759c0770422519a751c33717653a2673484ff1cad39f612391968d6f58d426646b18d6e15a43584c4582ba3112555caab2101399e17892329c9b09448184e1d8a5e2d423cdc06f0f35386632498629b5317142f34d9f8a06354a6cdc13706fd3666cfa913b05ce45aa3cac7951f15364e895923705e249a26aac13305912a2e5458d54865366ec1a1832899333afc9224c01b176249c17782d922392fd61c483951b512c36c58928095bf19542504a75a502418485e98b114ea21141cb4aa5a08e06dc855452398a2148c2ec85f78bee36141c68dec9427284c6da839518ad031e06383ab06ad0f368dc914904924b220d6ca07079a) (ReplayFast.packedGroup 6 0x4b1452083c7269e0d522d9c3a731b61e44502929b04fa0d544e492aa86ef5f1c627422b85b20ef413c846d27b6130c2d6804f074e0ddcc0d863f13b2077cb9889ef0b66057c1aa81a9002a4d3c4e5822b310916ce1a786e313fe10ac44f942086ef0b641de846d009e4a6c1bb815f06aa387c09595e886ef11b4261896705b20ef494d87170e821bf450283a731b61814315829707764f6c003860d069e0bec2d9837708c663f400d80f9015227aa1bbd0fb06ed1c5e1fe84ea8b67636c26185ad2c6210ac9944377b1022fd45df854d1d3603944ff85cd0cda23a447788e510621f249e0949b273e2ecc5b28bb11aba2ebc3c38219339d0b6616c827d13a50b66306846d04fa09e415985b306ee11fc31e871705b12b56c1f8ad5163e0e1457342d98bd615842af81ed03e21d643ae837f26660f942668c6b01d20b62635c307027649fa38bc35908da0acc027855f0eba1c5a54acb9b19e234446568a951a650dde1ac846d0b5a0acc2d995190c7e58bc13c85eb06ae3f5cc42837712b916ce2d9835896e7351427f8ba88b6711b41ee85b295c30f8c261855f0eb63cf4c7984ee8b672b84183846d07c616cc2d6981b04f232c2570c46d07c616b42d9981b0e2f09e40aa927e8463256c29185f70e2e01dc1184a49af6e3162406cde1266a319a3b7c7890772273c42681e7201516cea8c82b384fa274c15945038b5a18f49c181d6856716cc159846d101a09e413e832512de1dbc0f2850301d2379cb3c8a4918865f4a524d0eb213a4b2c729476f88da2034159896f0b6609e413e85ad0c1a18f431583e70026636c19285eb080a4cf43b794092cf207dcbe58a7b052a4b74231911e8edf33fc68385012fba341c6c185d71f9e577c97345b388da1dbc1598307101a09e413e80070b5a133409d86a10b660f9415389478c52282a2d9c3070d4204ec3cc85eb0b5a1834192863f2c5e31acb1a89472a6207dcbe586590b66310c736894d16e62b8450d476f88da20342d6863d2c5e4ad2159c46d0b5a20349c1862d04fa09e402784c308fe18f43b780071c3e446c159476f88da16b440693830c5a18f423f84c3009e09e413e8007059a0bec159c5eb0f323c3c1599213210e4a6499e8a4885670acc5ef8e330ede5a7c79e45b38b66409497b842325dd203623683dd10194a1e1fc865b094143ee1fc84a099630a9c1ab82b7141530d690a8356913331ac162480d84fa20340eb8899186a09e43cc846d0b5a606c31f81a913b24ffc4ca4899986a1e6423685ad0c7e32c4406cc3513b24ffc0ef846d0b5a18fcc0d879903ca09e413e83250986660c44c81a906aa4d3c96283c7223e20324cac1df132906a62fd83a9267231ac0d4499581d24b1487d4899864a0bec0ad933911322dec99e8e6d2525226688f92ef2522265444c50fba67a1012658c30706ae31ae1d5831713dd30d661a82a6945b28b4b774c3586b209e461a846d31b60c1c1ab82b707c6282a61ac46d009e0d64c6d8155141528b62928533186926f66a48d1719ea2e8454a8cb08a0725bc84389bd25264a4494390d5186e30b42818a2c96e32dc487d8c6b09f22daa99ed291252a1ba494c53378caa4cca16cc96f252a26f420282d90bae30e26f0c52d0a6e378299ac52b18bd476e8ed863ea6374c6c01c803f20a14c6e859803b208928b62388a2c98874c6c4de4ae198862b82719ce3312b93ce60de8f38a653259c2e586a2a50b101469684ff1735434e40984a6993f434c17a92849887327c4178c42a64b0ea41614c07980e14042818bf096cf00b44098b66a63b564470f821f2b2549f689c81bd20a147fe003967f0e99421617887d6a03f1cec8424e5f856a407c1bd4e3392b6141c2fb4cf986ea489238bd83f15aa1c5c5a74ca7839a47fa627ce330a5a397a5facca719f249f45c8422b878e2fd41158c4e99f3329cc05980c858310145848505156d04061608fd880cb01940804a7f880a439c3c1855d11823f3c4828a7f19f14c6e0dd81bd2089431e39c8cee8bc71ce439d85e29a4b6024268415782ae3cfa67fccff1a490b7616e82ef05ae431a6bcc4f71af13d5603b8f54a6232dd45708c9f1d663222986c219191a2a64652530b8ea251c2973cb0b22922b4c9738b0898a705e425b934e97eb2fd4654838b18a5313e6278389304d397672e8e68a5cf083c2ae44e989d212da96ed2dd21cd48de2ec9236a5bb34cc70c8caca4fb13dc2828b88a1cf10146598c371a9e34c48738b0881ef5acc55080f6a4df0d5c7538322a27744ecabe927ca3bf077c4ec85ab3302606c2544d59819203540164d259a42343c6928d592eb933fe67f8d0f070a30b27efc07717191a8e3d085870d453f66b4f928e896f507425b80189e7f07dc0f881ce9e7759e4b4f84629dc34ff4ad24e2589fa38926bccc3301722c124e9c93d03ad108621089d3083a108c80749d3a57e107c813437792b617dc291850700fa40c21b1c315062e0ddc1b18204938327044e94d238ef25bca63ad6071a46600463a4d23872a0e246c6495d92ba3cec6bc835b071a257265fcdb11c2a0e4c6384c2987d24d224e9c2f12076091c8ef49c185e209541248fde85b3348c5808d0f13a6349a156c2d9216503a64e08c29055a03a25b8cf3f0a0613d45b849c1855a270461440d182b603422d9cee1197e36c46d78a8b0b65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac2163c2c7194232a42938c9a967b0bb470f82d495c30bb4b8e82d493af341477a42b985722a9c190862913ad2aae1fd90d295332aac98885fd0f0615745708b7715322dba570c783069a452457190f319152aae650930d15c902b60fa81fd01592a8644c81bd0376410253fc3dd08d929de06d938a93d70e9cc6d8a050f2227224e9c0131c5526560ac815300590b1e72e85350a52398a162c2c71b360b124c7cc432221227e0e981a1034e12fa44cd0cd247206e4838469f825e1a7a411d12729e6491234fd71d0d3e0b0a3b6cba5156e2e8c9348b7c8e1b036402846efa46641dc92a925d1e724962351d0f91c9917fe0d48aa1307917f610a8fba84570b1c1628137281106a62fe9211307900ae13e81a90456075c01542e7a22e495c6fe81d483bf1b6c18e41a9835203a40ad802a83530c24074c02b035203a4b98889f005603a40ef82e705aa38fc0d289d9000e09e4ad795311692263c2d68310863f149460842e781d25cc42fd40e9805603a40d4c22b035103a6173802b344603a4763840f04f203dc7ed804f31b6054c50542e7835200aa07bc76d01ed06a613e81d681d300acd1182a680570b9c13c80e900561a8c2d6831f03be18fcc0d85ff04560ef40d488992ede0a5c306832506aa3e5426e45ff863e5cc417386ef0bf50ace15980f68bf70bb444f431f8d4616b4173827901d20a5c1d3802b0c1a001c3c8862b0bfe0efc10381ed03de502438685fb009e19cc70f896705aa0c7c19484dc8e1b001c386867312de101487383c709ba0d3441146a389a21a8cb98846d05ce1bba44fc19308091bbea24987e8d4711b4173827901d20a5c1d3802b0c1a1e443158639077e07b40f794090d461bba411cba51c322df2377c0070e1a19ccc3f80150dde0c6ccd889c88ddf0ca416186ee8e1b17943b385c316860c8419482c50ddf5dbc26e46a38c1a00ac07483a7052e0b9c23687910c720efc10381ef04f207b4a0483110bf717342f297910b86489419082d50652101453f941d1a7d0b9e01582e70bfe077c074834f13b20ef41d3846d0b5a18fc4f786e30bf608ac18382792e6209f435b837f2cf207d40fb94a119ae310c4a693111cd90c66b3c910e85cf0b9cb988309059a09f4015831913b2001c2d681e5098629dc0c98e6d22be4bec84e882325d50c66173973105810c46218843b00c65082173c0e9077e07bc1828309025e1c344b3832085830c240ae908908750ace97d82e7252509868b2957d2585064ec0e86ef303d03a6153802b056603a4184827d03260bb4763840f24b6101476382c1113e291ccbc8aab2af6274a0c9c02b056661ea07fc533342903a615383110b5a013c0c9800704f203a407f81df2e6218fc4ca85fb04c22b8207fc0e90622013c0c9802b0566259c70f815f00463d9a07bda031cce449a074c02b0566064c18885ad04fa0eb4261804f000e03a44b382291c3e265c16a86a301fe101438b80f71a7e447c18c476db4060b9c17591388ddf1bb437792fe86230a9c3b6819300560acc18881df2e6227acb8284c91a4a5d0c25f49eb9c7e27aa188c193062127de1348e3e8edb0a9c0c9802b04fa03a4188c63928920aee3b6843a81d30c9c15981df2e625c7416a840515562a440748c3f1bce27dcb828c9d01724b2c615419380560acc0038305025e064c15c82bb0b5a013c57082a685770a9c207802b03260c441598305056a0b3415d925b16f62c7e890957d245d0aee015819305660c1415c812f000e057415d431186220a9a570c10f057618fc13c865886233e1c0158933218a6344be582b3060a064c15a82b9025e1834003815d05765cc47889a2b28de1d44291945b152251546f642bb8c7218a41884193854e00ac1598305025e001c1d681930b5a013c2618ae113b2077c31f91db04f217ec15d4ae1809e0c1409798db062309e45054193922a00ac15982cd081e064c0ef9731221e5c1492d91011cda0c420c9c15d05660c14097827915c2064c5054ae1860a58d42644a9b96920dfa15dc2cb0dc6503415d83ff14c908c65fa8bbf2cba1532015d3db15c23b1ca8c973100560b6454d8959002a60a413c82a704620a040ef82c92e0a60f458f89f7248616b4024981b14152a6ea8c802b15c20a9c14082791d8e0b6454d85ad03ca18fcc0d8b1f01d254c40fb8294963f448486691e1247e3bdc9184ae180560b641844ab18eb64b92015d5192e6200ac118812f1c3e0bdc027843a84630b6416a8279080a4a2c520402b85b25464166827904fa0a9c1828281025e00ac15a823112b2011c347876b141508c6b98813f000e10ec0f28ae104623b92015c2d9060a04bc15382792a32077c8878ab1008e282c3ae876500564cea558d51905b25cc4c3f4a9bae6210ea520c0e9152127ae16a80e9152210124e9c9d301723d545cd49d3985630e4c828c30913f433c931912713e64912339c67315625d2459e45ff913e17fc315822b08da16b4306832513a63e744b784dd880a0f1c873878325ce5ddc460914911362a6c6a08ba52eb6137403b94fe93a70a5c16c489f8bfe0d5237ec60d080a439c81e86fd00d6630427b8c3319e635046578b05041e670237ec9cb1af227722ffc22b05b228141a786b7060d16ceba484ea84570b6423685ad09864f6c115815b02a616cc0f2863f03be17ec2ff95af1c7e) (ReplayFast.packedGroup 6 0x465416294172caa1b6c08042c580320a8c1ab83ab04fe39e41668325081e122c9d194c3096e570c34e84bf2276667416245c98f3e1f3a2dcc3ab000e02842958d87060e137c18b86008a57056ca6e44f7a02e40342398f9a89cf008c25c8f3c83b3561c0ec44dd84322aba25ed32514a912de26583010991126e6328c6109ee3172224c011003a2aaa206d57716d10eb61d691b8845b566c1168e3887fb28b461b43d58ef21cba1d8c77910750eb64b989410a4a35321bbc377129a31f4651852b192d0c761bc969f14310b1688f8d8085832dd4ae08b78846332f4612402b80562d441188b3e805700ac4c642318a562d62116d59b195214cc73441df8a6214dc61b402b8a6214945aa4019803200ac31a8a7e825b256c03b8ad48057006413e8279000e04b41d382a3077a11b42d6802b07c613040ef834f0d7a1b0cb9899a313b258cc4f786e3188665e44ff41df825a0064151846d00564f6c263827d03ae13041de85ad052e0e9c13c800722fa18ac39c90c7203e1ae48ec87170872077c1628c010df9077e003917d27b60c94306849b09ba256432a97c1263662ec4938cd705de444c8ad905112564552015c12d054600aa0b6c077174504b600c827d04f205b42d5812d0cfa18cc31386770cf6077a074c3a901d1077e00380c71f1e10ec21c89c5098e0f8c26f81d7298617240ef82fd045a0d5a0efc1d7145d04b60b680190f8605b400c846d098e0a9c26083e30b5609e4c0d917d05fa04b20b6c01904fa0b6433e862f0c66189c33d816d000e031c1ab843b154e0f8c2af8357018e08c4bb4938b03bd08c61ab80c7000e0bec0ad822d9fb2077ec428b7b139505b61ac801881d359e41bc81f712e1006607482cd04fa09e4207800702da119c31e86350c760f740ff86bd003208b41818231052e077c48a8822846303a413c827d02da18f431a863b03fe001c35e8019045a0c0c1ee82bb12b20054118883309963ca4bc684b703fa664a118c16d0c7618d41ee82bb002a256415393ef074e09e413e80e90c7a18b40ff80070d7a00641168467059a18342078c5320a60b0494e8fef0eee00bc94688231afa417c1188245228e444c8288ff707a90b0620784310f521ddc411905f04620ec41269160845b1af49c583dd059a001c0ae815505fe13144a3871708ce18342078007054e4fbc15d831131ee1734bc885c3063a434c4aa416d81d209f40b682a327de07fc2d586c3334658ccb98822d098e13040eb99830dde3e2466b422d82da0a8c07481ff0d865cc42d596330d7a0ebc166827d081e001c11682c106060aec00a8ddb075a0b2c1ad8e7514ea1034a79905722c10eb64ec97431e521dc40f681f5275a1d6c19042c18d865cc4188422d874e056c79f81d113f23e2c10f830302661d6c19082ca82db03a4166827d04f2001c0b6867d0c5e189c33b867b045a1af416083e3098e130418181d7298608a41d6891507fa12f422443fd85960054c3f42c182da19f42af816d0cf661ec4ac800701d208b435e865d0c4e0b3413e840f08620fe41fe84610b726344ae18ffc845b05b433d86770c4e18bc33e80e904fa09e4003830902b605740aa82c10986530c11483ad122a08b4b3c86ef097b59e41d48c6b241a17fa116c305059a443c25e86831e423c74745822d1d710eb6003987f12b23fba0b6c0e904f2001c0ff82a70b561af431486c103fe16ac07486c30c7e58cc15382cd04fa09e430683ad098e13040eb87471526263c2248a9902da3f5c5bd43ad854e0eb407481ff0d8616ac8ed97312c6627643a3843106225a8c27384ca876353cc15cc253257d08ae7b7903704a63f120efc63b0c5a0ae2074c0e907ba18d431e846704fa09e420781ff287e610cad28ee103be0ca473a822b03ae0b3c2029237208508ae074863d0c6a07fc1ee943f062104b614a8a7d141503a607485ab04f2183400383b122fa04b431587390e760efcd1183a7052e4fbc94e81ef0ce61ae477a832904560b3c26e43b18cfa18cc33b867b1e3e2e62096c0e9054e0eb48be87390e764a7476398e481d303a413c827d0cfa18bc3198627054619dc33d812d0bf506be1fc905c825b0c441f184c3298606bc0af8b3d1c3e04b42028379148106be18883e3000e3b1c0a99257254a61fc4ac99791dea434c34f846105aa1fa48a88405078e06bc54883b123d131aeb3c83a91e7660f422e869b189f029482e4c43815a13b20b6c1d7131e05b2608c2ed1c7e0b524b4c1f912d125deb2091fe82af001c0ab437792ee0dda053c0a721ad041e27e810697671e1ca3547178dba1c5a5d8c55325b118161d38604975f033c8ac428d881e0a32033c64700cd2d9e3c3951e96cb07f47774a6d8b4e29b24ccc547133116061e18580940f1dac63d496983da25a241dc4ff2e8d1f4e050883a83f70b5c0fd44d7841a135a3b8c5ab0ee11db674d8bde863311d474341ff84f209f4015863b0c5a001cbd083dd099211b469281ff02ba0c14bc486a106225e442e185c509d210cc4ac978d0d1e0c620ffc02b07ba11b426497a104f209f4233840f000e1f4c9ed829703fe2d946c9876c8fa700ac1ee8d252f4209e431d82a706225e4450580470fa525564aa905e8edb10147fe99bb0ed913a65558b6683ff12dc27481ef03fa07fc92b8a0708652d961e382d50d423dec71f4b4991c6)) (q (ReplayFast.packedGroup 6 0x3aea1b3c78d0b4e1ce43128675150e3dca089c11306cd016e152805a8d2b26ac37e464d8c52278221fc43f292118c621e94ca8c5b05a42828077069a5de22dec8c303ce523a2c7c34707710f0e10984ff0d9e0d2cb4343a982d213f4c51436b8ef6185cc98436787ee64ac49784a684b3084403c85070f0a0d2cc9995f0835b039c108834b2fae627c42887c911125c94085411d8f0e51dc7d3411387ee1d743b59740817f103c0458063112d02f605e842d14bd02f608e8367148e045405e851931c502f61b382a1018e496c15287670226244405f905d2f220dac15085eb0106293405e8115035a1e64ae19115092e116c38f98fd2fcd06b608c8560817f02f415282a1018e0d9c92d806b0b9a045452385eb081e020c08c82990b1e16f4089836b0ac2496c2d3858f054a17ac2078911149a17340818a0b0f32570c717965123de325437d95bd30d61e24048884d109e2024475825904b608bc31884a72f861904055866b0c9a17d41d490732482493c316803b2aae02fc1e181ac8c9b479483591e311ee4dfa318c5c108ba1dd4bf393f08b7b0a943ad876b28f2661c5058e2f2ca247bcc358789109a21244278809278223ac12c825b0b7a1da452293a1199d16f608192450753010c1e9885710c21e743df937f2cae41d21b5c2a1018e045414c82a50bd6020c4888a4d023a0d9c05e81130b9a0ea42d3925b06d612263ad863086d753dc1b5930f094d0ea6a7b82a5122229343b385cd0bca41742e1925b06d7282c15295c31c5e47bc40384f130d6117442480ad278209743b48a451f2104761b380bd148e044c08a82a50b4a09e42f58767149a2444b98811d01064174a7b846d0b860dac64c95c308b6125c27896c330bd0dae152846d24b50d9e05e8a47022a0d9c1508f4731a10d9e05e83670b4a0a9413c8325022604542e682a10532001c2f587672e620474862891501064174a7b85c32e860c84682893317ea2ff421e87870c924e84077956886cf02f41b382a131a10d9e523811512590aae19889d51eb906b62de86a92a1102f60d680bd148e04541528489092252ec15582a106ce46143cc929c86cf291c08a863d09210aae15082ab017a06b41b38115148e12442d2978d2b0e5cbc2078467018e18f448a8695059a208a1b3ca470232044c79141ad817a046408a83a703f21d840639479035a073c1b341ad874e031c1d58a2c817b04540d680bd074e1d84063947927160d9e7af83a907560e9c8dd891516f63c5205ec2a1017907ce0f993211d0a44ac892904921fa44a41b5836683e7492490491992482491c79581f28c5b448c83987f123c5102684a872921050d4601e84092a6902f60d682ab017a001c08c81150532031c089897d008e291c15289d50bd629340408561005a0d44b2a845504fe169431e864d023a2a9c3cc8f4c86a3612c2d2827913ad02f605e8119022625f45448007008e0aac5238115054a17ac52680811d42122205ec007022a031c0d682cd008e119c52381032e860d4413f85a50c5a125c37a80912e5e13ac20784c5122a2c7c3b9957d225a41240de80bc8ee741cc891924b13f230821a8c279092106b61558a470232044c08a80070ee606b41d383ab06a228b61938f16835b25f40d64773822a5cbc32889d28557044c15284a72e1a297c1558772943341e476b47738226129c041811901021dcc52382a512223ac215fd857057d282e5058dbd04262fb2505c21b1e6527e62d085a3249d0abe6e28cc31afe37441578c5c937b1dfc39a498d88ea68824b9c75d1d6925c69e392f28f5f12d43d7933b0ec65d9a4aac63308d917e62fc8306827b07dc09e480d901a29224a6c20b017207024a3d85118e501461f1805089ef13dc12a904e9283176c735463b854a18ec54a8cf70a4a26f2495c64925a123465b58393178d20fe3a9956e907716a41f34833993e44d23e7c48508d91e962d6846c8b8f171c9d947719b6231c47048a6f1c2918ee152863b054a33dc9658b971956085441f47699c365b64668472f87c6116a37ecd5506451bbe0db90928ccb19941c78c4889ef3cb427b46db9f621be2360c25304a2405234fd2a91a411a762eb86f68cfb001c54d422b84563b7a33bd6ad1e5d19ce177957c8ccb5fcc62b42bda6720af231fc7610ed118862cc862126be4d5a0efc66503be18fa332cd37163634c2169d02b1f820b7c7f642d185a20b4a32ec2452379145e28b88d105e2413a28bce47211504e62cf87a4815304e4054851702490b7616e98d28b27164c8b8859922e5164e2cb85930b2245d231fcc3d0a66354a31dcd1b2596353a1feca2d07fa5bba31ad205253e48b49829167260607ee2fa81fa8c53175cc8e42bd857a137a313d1191471030e2cc80c28bff06e429f42dda2da09148eb42ad85ba447415691388bf75f6c63243fd87fa14b46a345b98b16046a26ec6652e89097e12f84dc87b7097c1ed8211165504f60fe813d102512fe104913c80b7016c25bc2a306b10f6e12f84dd17a10b169d7847525410406611978080b7006400384d105f6056c0aa815d02020a8c13b80c7062210cc2ef85e10cfe19e41ab83ab2ee60b142dc80a1298613a4525802d096e08a41bd926700b50b168d8832303fa05d4cc483da820313440ae815502b60bec00c800704fe0a8c14d83110bbe178433f867906ae) (q (ReplayFast.packedGroup 6 0x69449284e927160b3c8c146dfa43648fc91c8727247913a6926920f247613a489746d9aff20a8c50845e3807a383a2d5c5ab06ce178a36bc49f086119467668ece893709f432882a10b9a183404082a50cd20c9423684292a320a64c2a97cb12ce13c4b63835706460becc408bbf17ea1924c52898f093519a6040987a8b031a142c046619fca45ea2fcc59f0d69020628c80808aeb1bbc87043638d360d8a274c2d729e5020604080bd31c90466930908120ed020e08098f081030a840038ec7122a0c940408083048200b4bf8811904e709cc1a3834d1b0909ce5e18349177504660418325122a3b1c1208081000e00b41399743054a43141d08119069a0d24d028bcd0e0626641a4834d0c82191c3248bfd17021d1c27484590d45046648a8ec701060c941208081000e00b4bf88273022a04642ba86690bed15d605e83251ce909ce0038ec7122a0c9413985830aea3b02139cec72e6e24541668115017a103c13987a10c7a1b7c2e598d119f61982139c6d701060c9448a8ec7048202040169737022a02f4055830d04f209cc2fc8cfb0fee172c36c47f7ad4e2a9a2fcc48b151d063e3ad8317097905463c8821f02b61b0c54181510bf105ae516818f070a05ac5e4418f977a05ae0b5818f06ad110611f8cba831f291451c87f71446063c00c98f8831f1fdc5118d97145e28e40c794f7226d063e516838514be05ac1928a450fee288c282818f163a0a94b9b8d9506be24fc6c7995f1b21063e03b818f0376110251cca450fee288c51c863331f128e65168a2f070a05ac6cb8d890bba01f428380c70bd640c2517c16b018e28e47f48a2f1b5617ac03e9026945f1fdc5118a45145e5cdc0b58a391fd236546cb8325145a0824525913723de455c5208db894971fdca7b8a22945f28e46ca8d971646687c7598db91b6e1b840bc939502d6365c51c8b2300ee3fa40638dab0bd628ae283903082d71fdc5118d97145e18cc6ca8a2b02d600645918dab00f2175cc6885eb011a3fea515c7f7144628bc3198d951b2e28b41c28a450d86292c2eb8a55145528be5178a4494bf1e043c28a391b2929566cb8a2d070a292cb6097431b2128ae6cb8781145a0824b418a2b070a163c525884d120a6532525ca4b0fee1d145114a4b9b2e35ec1a58d89145a08243fb8a230c1a18cc6ca8a4b197619247f498a494970a6400c43338f120e7c19986d12c122782516cc59149628b463e4a4b9b2e29264138b6c948b4b245228c4b070630ba522c385071e3402520d95f023a36da51cc7f7144618cc62c8d7b071263e46884a2bad0628ac62c8d7b07123444517c7f731f2288a515cd9702d62c8c00c882f1b5505ae3fb8a2331a253dc3fb8a230c663fa45e48c591af60e2468897371b2e36543c0860d226e47bc0b58db7330e0fa43858a2b1b56657c6dc4a2d8fee546451149f981ca1e8e3c1850100f61e8a4ebc0af14b91fde3fb97e918b11fde1c987f692fb49ac275492f85de4a42488cb4910b923de0dd81488bcf171421485e6912f02f4216990090ab19e486948339352031a408c54b00be00444b481cd133d1fc624093468e3f1c0c1c699fc8c7f210c1cd40d58c76496c19087f10e3e032406a80cf34460b0c003955912e618fc37d8675194e2a340a547f18e3e036c31d82c3045655e47a895c28f33525c4f0471f8d2a18ec161822b000e55e4aac897331c6495c0eb815902a6131498c84ef2b862f7ca6584e921e91a5616187448c770c9cd118ec68a07001c40881d0864f63e4161c5030ca25cbc31e808d130a60f413c9561053209f4c678633045611b4d11862b0c72183400395791f46011c4eb815b064e0b0c167863a8a0718cc115832108da61fa115c22b0a06194600c80cf0ca108ae190871f01b61d142d793470f3210ac65a84c12632683caac84ef0d8655e413b95610d2a0a5c11546958e3e1d1406786c3196a683caac8a8d06423adc35c863f054e1a54d114799996a1d1438f8a8d0b5e130498c95590d7225cc06d8321000e129c22f82770b96161c686422b84560d64716422b8eda0f1c1ac8ee504561dccc3483831b3a368427f8bc08ee7149442a954b181d1d8613b95608e3f32d40eb46a99a621d8469945a5ae561414bc944e78216123c1ed43cb8df6139c7494321864209f419080c9019e1c7c35480070e8a169cb3783cb039a072c2f581530b1a0aea1e5c6a90e3e0c843a285a70ece5e442f285c30b8a035400380c90df60f2c44f84ca8797033c0f8821f029709dc0a54321864216942d3874486431aa40eb911724ae05640a98321017a4b4c00d83cb0bc90c860eb938b24ae445c38f86a90bd617943b380190b8617143a2863f098a1dccd1183211d8e4c4cc7181f3859e07ca3b9d0ef0d2b0d5410f86948ed30b34a7947619f0a2c0a38fc71f0ec2036cb18987a8ec316a40eb84c7009e63fc3a283e70ca20062281c4850a051c7e2d486a90bd6179452388372f220f8c38f80cf003263e43a284c7341e0d641aa8791043e671caf4967b03a51c7e9c582e7043e0d6237ec7850de51bd68718832834307dc0d083ca8d5318ccc7c82a30c660d644b986a88d030a9434046a98cea1e3415280070e8619bc340c08d30f519d63c6868085cf001c17341ad8c8e06b216fd1b521fe0b7c8c342ddb1a6635c16e46258c8e192466d436386c6) (ReplayFast.packedGroup 6 0x271a603cec325392666761899898033b0c6774bc39d8635525dccec3231504ce761813297333b0c8d746019d8618025bccec31e4527c676189f092af3b0c4ab47a99d861ea24cbcec3132d272676189c8938b3b0c4e249b99d8626e24dbcec3136d1a6e761869a935f3b0c4d741359d8604d24d2cec31349267e761899e90e73b0c43947759d861dd2102cec304092d9e00c827e80470a5c0114b5185ee512404098ce9693569c25a98b8967f3b0c003937b10e64762599c535041e567c9de93f880473b0c8d7802324412c7e76189fd04e927de108950a8b834644be8458d9fde245224fc2a5003219ec152808d13fd0d4e03b8bc886570a9400c423592b260a2119cec305f604bc0c78235163a08cc18a89fd06a6127c4fb85eb0ece293471f837506e61dd42c68205065617024fbcec30cf233e44db435385f65b1c33f83bd0ece27dc153423385f608cc1de8352963b0eec1ac449f9d8609a414892248657127c409804f086508ce19582330cf21d9a41fca350bae20fa58dc20d1791003e0078b9a95b36244b0b4aaf980e3d5a555c01909092a9e8e39336931b34446998d2b1e022c0a369c6d303a5188617984790e521882234c98d25c211a497c49898cfe19e433d800710aa682c253804503ee09fc4c487ba8bcf16a42f349cd809e387a4deca2f080912ce297870103320834428884b0fd6211c47981c3038a52dc28889bd280a04842594947809e012c248452d8a5a273218ec00704ee036418e45f18be20a2a44ccd512b95111e4a395d52d3a2dd21e2c3c5012a111a069c0d32e11103644c982108192a862fa861c9537036c2484a998f123c1254bc1d92559158e99d8562952b031c1dd89f09527561c1aa4a91b27e01ec03e8ac0902b11cc40a4a8f883e4bd2544c479134d2a1e46d89a6823f060c019811e902b17cc04a93732aaa2052056c0ad09e265243b18f369507323c1c38c4c94ff400c81a8729206529f6a6185ea94eb5a243584a5f886617aa52ac20d2d09269e3948599134d0216971930108e6428a029c053010918861e0856d0c41261e0408084827304e44c34a4bb28a2b62522c18305811ad639590f68783166435a9435078116d639485990bea16d446c8821a65e2084343968c8943128485980331f812906b9588c1120a14143c195370da267246ff4a39a78220b49a84a2f8f02452a4f7c4df0b0e27bc3a14a2791c64c5a3dac4190f6907ee2ce81fa94474b7c23792f6823f047c343943294330484179934126b11ed60c187b492d35664b21815b1021259ecb7934a8d6720044718803007e0bd434296bf0d6508ce1198a9690233b0c408458f8426163a00fc01f12cd1e960fb896887e710641f943518c7a0d420c7c76b031d18ee192863a897f0f4450c43db87b6097e2a9825e826f083c25f40a7826e029a317c62f0f4928469449884937707dc8d049b584322d9a4d1c2cd144d26660258ca68c3b166c30e4989800e268a4b3c011155524fe0f894fd102524be21e94b8918f078ca4245bd87461de4368875688c716f4adb445d88c6313c22e48bb8f021dec70b48998412082c1068abc8f43677cc5446339542226483d81b721a10d461a88019054218cc3d0849b8f86126a3d0c63306a2006416182a1010209e41ac8357314e1a7e0b598848c670d443198019010261fa319c35100320204319849b0e721cec738929c86a322ec463869f0f4236ac319827d04f224bc6fa85eb069247ac821912f20fa4934049838f04760d42497c63320b522ee319905b0f4236ac19286331be61e24236822b18d222ec69097af109e23ac306866c918f1e846d586331be61e2406a8c69041a0edc42788eb0c1a416c336469f8f4208ac34f88bb8f4236ac3198df30f1218e4306938304561b0c6348309041a0b645ec858f109e23ac14c8cc70c92416cc2d47a185460a84599860d1be6231c497827d27de37c43d088bb18d2688c9158df70a4e37ba45dd3ef1be214d476c8df71bde1e441df871103da22ec3a0492fa7de37c43c3821927c6230c4759611052e331a463c46d0f4a12149c187a183ae263c634465b821a4f5c4984563891a0dda250c035007e3eba200d0e9125e4572186c7a10cb64ccc0f884a10802171418692870e8e272c2b18bde8cbb19748a647f78fee1e243bf8e368fef36fc3bd8dc28f43196c186928701191bbe0db90f08ac7158c9ed82a688af4e6c22b44e98a1e11bc46343ab859a0d621d3c4910c450c7e2be8007154e57a44da82c8855714d470e41f9931214c418f41d583aa35dc60e41d5869a0cdc5dc40bf83aa045405f41d583aa023400c827f039a072c4ab83a70756245478b41d584f209dc0ea41f384ee54f414b827483ab02fc4ac80d504fe0754a9e829703e609d20eac27f01aa131c4968491008e02fc042806312b2495c0ea9553053613140f982750556496c27695c283e715cc2c1938b0d8d0756263892d0922495c05f827f054e09a4492831b0662011c0428063098a07ca05fd257098e0a9405e821d017e501c248892d124a0c6c150833131c902fe92b804701020874a038925063607540fc808b00c6445c263800701aa0a8427491df08ce245405f44e9a4ae020410e9407124a0c6c0ea81a703f25cbc263978d322a376c19880bf817e0b3e0408018817f495c023808b011a26ec15280bd017e)))) (q (q (ReplayFast.packedGroup 6 0x142d3800b030e005c02580010a9215142a380071eb63d0478c84af095a04a42e28301001a15b43418f090f4a112c26f892532723d3a002c0051ed1014e0028f691cf6001404380011e8210b402940879cf602f47b440539cf60004acc80631e81002e002801700960004005840f083e3da47a08e7b00c602f4043400b9d8a00262a3854310b25732002cec5000a0b34b1d4005800a005c4088115284100163428e7a80030004002802f001600247bc84c51d5d002600489d50f3a215c0298411000a049cae68ec8824f0024029841113aa1e7442b800b005e1314ae68e9680a7002c002802f1eea1314754400b8012000400581271f05002e0048001024e3b44004812708220004ae688570f3a0fd4775400980163cc2000c0010012119c00580170a92151c7988f611eda166c20882f3008a02f41e988570f3a014c1f7400988ce002c00b85490a8a151c2418f311ec23d3c20880090ace1594221932d07d900262a485450a8e65d443a83ef00121112000c00b07d200bc0008f6d0cf6104c167843288272ab48564001800a3d6c17980bd0016005c7988f61082200047a789772966104c5c042f385e6002c7988e7b0b3626243ce8857121e104e23a8f6485e7002c1798f35083239da179c41508223a02000c5490a8e166c235879532ea21941f78857000109ee209802e801700bc20980059ec20014798802f0b5e002c211888f0f3e224443b80171d4a0bcc73d827b09021fc4b18840f0b6e3da213dc0171eca15247a7997d2de23be413d8f6c88470014205400b800a65642058ea4800b15242a285471ec2104421184af095a001400544238a92151c44788930f3e21741f683ef0aca3bea005c00b0ad2599c1f743b58f5e1d6c29e41e589d62ac427640179e4a3d9400b83d10f7a3a3c2a28543037a0ed429d40179d1e00bc79884c7002e119c752802f0a8a150c2608f6532ba3d6a00bc5391e62005c7b0802f0b5e103cb178e7b08463da200bc539081e3cc474785ff005e005c01784c71d4a3d947b681b908f615142a1853b005e1424458401788fe20ec33d80170b5607922ffcf311d1e00bc2638ea51e9e293c7b2453d8eb22d2229cc40b1d1e00bc2a285431e623a940eb8f65037214e463799ab18d914e67478f65037200bc2a485450a7214f4cd58c868a7b3a3c7b281b9005e15142a381133356324229cc1b9005e16bc2a485450a8e150c64489bf192e324c1fb872e88df11bc73d4509911a6564209446fb2d2104e2608f5a881700bc2638f3082531a340949676824f104c0938f4885e7151c2a18183083221a42a4854732a100be7b8802f1eda3d941798f3108ea14e41dac8b510ba283c76242f39eca00bc7b68f7105e63a3c29e8ea5076a15142ff85710ae616a41f08f691d8a0bd4459846f12ce3d3c7ad939d096a3d8428482551e82102c73d48b38e4e14e445b88fb255e3d821dac46709020ed22ffd3470bfe3da4459842b1ec214247a048b39cf63da4342c2551d8917fe20785490a8e150cb1884291ec239ec7a0818332d514f61798e8f1eca00bc7b68f710e4e16642a285431ec2130c7ad8685287265c4233846f112222347a788b311ea028429e98871c9e06d416686ed29ba5b1c78c43b5b2aa3d3a179cf71005e3db45fe8f5b1eca1c9c4ed8f3111720ed41798f24876b1c9c23d85430bfe22d446e88b711f60ed49934bfd9eca11eca1c4b818a8a151c2a18e291c410fd62a4854707e9293e04a85490a8a11c4cab8a4e8a13151c2a184170dd214242db48758a92151c43a88650f3e215c77d83ee949f15142a1847132b5276e2a285432dba11dcc5b48b989863a923dece8f1eca11dc7984127a6ea16da017cf71149e09f4093802e8d671684359402f84f2006413e8f71005e3a3c77c8ec51e4a3d9479880930b42276a017c27d1ee215142a185ad07ce4e0c0178f25131e3d94395853d1d8a23b440288b8824f119c13c8e8f1df23b14792803b32fe200c3de81271ec9293e7b8827d04f2040c7478ef91d8a3c9404985a105e202ec0de8f6493b711dc0de85e293ab104c2db403d807a166cb5449898a92151c02b841507dd1e56235996286532a1463589d518c20c944c48795043e4eb43b3875b0eb224b400a832504ee465c4ab95af06520b2c0e5830293130c9463089db011a10b400a806b000e0f6c1538f87122a17842ef898917fa4e3c3e08881149e09dc8cb91b1087a550c7138b81069a33124eaca8518c2256419298d1240e31cc3ca821f275a2754526875b04ea465c13f4c7398e60d346cc4c739ec62fc24edd3db13b531aeb188a8498c30a84067938b1d8d315e5f283471b69314e51192fc835324b40d48dda989f2784bd89348989b085cc85436586ca1942625c0790422230446187dd0f8e06440f389f698931d4c37c4c438ef6576261ad25f186a409a52ac785332a2952556c0070b55172eaac85cb13dd12f655684bc86db065c1b64c37828a4352328c6511d9d1976831847923a11946328865c985f310c122825323b90d961b28c2f186e11e4621d171049a442261bd055049a411a1b2c9ed08f20d92617c24504a6419c23c91dc9847487c124918898434154953913e93df3b0c4f74a959d862a52607cec31d7916ae76185aa93fb3b0c4fe43679d860d9a4becec312f90d8e761836283533b0c0d449c79d86) (q (ReplayFast.packedGroup 6 0x130c050809d0a3a0ddc2b245438a86034c1ee80190a8a14ec0038147085e10a402680af0b52173418384dd06120d3c2f287671e1a170c2a4845b235a159425683768acb40948e6824722bd15265df854d275e1ca47718547982e395cd0f8e688a87034c2a2853b000e10bc214804d015e16a42a180c9149a5e4424b8bbf0a9a10443c4814b30f2037c626454381a60f7402680dd013616a42a1454581a60f7402685a927b652cc06e809b0a875e440a5453d8a7a150c27f916a8a872b745a78b2714de2d1a29ecb5f165e2b945378b5289af14f426b8b6f17fe2f2c5378bf68a7b39046e28c8514de38ea26bc4ff1c963734ab28c8d09ae390a29dc0d3085e6202284ca4d1d55121650386fa828f034c21485a9028e4a1cd0585e4828f16a402680d308521214284814702b60c1c09d84cc8a13001c86988552f21121606984290b520a94bc899868667435439486b483774a5c393929281a7034c0038a470a1216a49a38467090a01343a28333019661ec9d781bb05f614ea0ddcf0d0e520b3425085eb0cc6187c46f88e10faa20149b48fc12166457c0dd814900ee2b9a29dc5eb0bd20a8c29cc5c324dd14262428e9f25c64c0497d9165148e40ac01a82cd2c8a1cb494c44dd84fa4c0487882cd253245942ce803f047a200c3ea8a4720564bd40c188f725f512be10c865a895b087caa04313847e245c3a98312894b001c35e86c50b110ce697c872925f50cce06d9708853f19ec14d9879148e2a6c194429daa4e62fc557425985864e9a0bcc209068a5db204acc81012a31e40bc8259054a2b6c5b684ff00ee0844a6387dd109a5a142844259812a31e4640825909fe2db212ccc8118fe025463c825915b6687c5b6425998fe05e4640809518f21b3c82b86f9121a214c29d817910562db20bccb6d069a320204acc81053e316404a8c6916da05e4152825915b505e6640809518d231fc2eb829f16da0a7462086e102f217ac03e97431d5a031c5169006853f12bc64084ad012a31a464093db18fa086441f829f18fd0a7604a8b6d19021b44634850706720ccc63f85d7105e1be456d890d10a620ac62c829d18d2320419c833318fe141c36885d70df228e4480433399020ccc3c28508866732041528adb0bba4d0a04acc81012a31f41998a4918b10cce1518b6d18fe025463e84a515b6320482b817e812b4f6ca618c59094a55dc640878516da0d2c1dc884f11d621444448adb022631dc07384d3135a26c463f85390c8e64c4a5f96d1269231342f985cf0ba60fa4b0f80952b0e219c3cf8c4110ee232c3828332894b32041528c7f0f022db429e84dd18fa5cac46088c9120a214c2528a2e89bb2db41528c7f28f253dc3cb8c8309ba316229ecb6d054a31fc64088ef11e22314429972b18fa51e43cb97d718b114ee1508c58853b0a7460f453995b631fc3c48c5518ed14261518c5889bb084c640834b30d6137463485070c5113761098c81069661ac42689050ef6198c82b992d18f2044c63b8eb329762b6a252c7530cc6415c640834d0b1e1be462c8505094912be1508ada895b0d345b6429f84320a7c4fc8c1e8873173421c44a5a7b631f2241d1a524e50b66126910a8243176433181030c1a00642f5808d02420b64241827d200e12b41928a1d1d8e0d241a69a05122a63bc4748905094a40ec3959036894b1a942528bcd2eea4e2c4ad44ad8206006404686630bd63fec61a835889070b6408180190c1a01dc03d8a1d178e085cc35884f11d649b216cc1030cc60b6403b807b003217ac30685d90f020a5c8b08b83048e597216cc1030032023433185eb0bb2409a090c1030032023433185eb0c1a17643c087210c7a0b0c31c82d909060a9c13e83af1f8e3e94803987f007625549c18f991f660bbc1ce884510861f54400814d11f2048481d84c120590b661618103003218342ec82d900ee01ec525866d11e2214c14b8a1d15322f1a16cc2c30c7a040c00c808d0cc617ac2ec827d052e3e9416c8ffb06920d34c6880b916d10b663e182d88907040c03b807b1522292cced8b8288ff08641058b7488df1ca453a994e88970d3c7ca4445888a141c712444597e213ec5f4444388ea457a215c0351f590aae4d082ab16aa14a45ac4423a25a4c84925441f8d261a444db41e18b3e4d9a0bfc2190f0601dc282834d30ea56dcaad875503ce07840bf441385fa5b1a164c2c90826075c17f841485931a5c10f8791275a671c17e955d0591104e3b08925151a1a5c2098bc3043e10561ac80d488270bf406a43678e721cec1b38c06882361a48ea84f90a0a375a000c0010b790cce00083328817000426e43f580024f921f7c0011f990fb6000933087670004b0742f380021ec2167c0010fe509ee00087aa825300043f7412780021d5a043c00111a9019e00088d280a70004467402f9852019a00bd14521ca0bbc41a400b87661fa4509400986c65dba002c5a7138a137a000cf61001600140208001083e151c2a181830a16228c42e83d90b36002400b827d1da5000600480011ce500260008e7b000a002c20f818300110006000806312da005a000c0011e81002e0008f411e620014017800b081e10ac237400b805e005c7b285af0a9212143f8827b1eda3d3c99596f0800b3a94205802f000a131475240059d4a014c20f8ec52b9a215c4468865005e) (ReplayFast.packedGroup 6 0x69caa18205087a2d9207ac121065605245f68333043a03d41bc81f9034e5c540ac811b07f3267c045437986660d460078bc902922fb463092ca866704845f9800f179205245f6833307220e1c3968b9b177a4b2c0d28379056a0cc2199c149015a2b040908bf317de003c5e48bed292622bc7268b84865702bc19580ad019e0ccc007927886672b04007814917da04845f980ad17de2f9c29595e10e5a4c7a195c0af0292003c5058bc917da02b45f7832b17ce191c9ec949d05062b02195c0af02922fb40568bef1c9a2e1428980cf1581003e1508bf102922fb45608219015a04845f78297170a0cac2ec8649337a2f64b6a800f2b8505269ed98d117e252cc04a814917b204845f980ad17de26049ed8bc912462134428889b108e52ec1998be702262fa42af85610eb21d740f681f108924ccc253843d07d20fe4a5c8beb0a3e115c25583e109c217640908bf31792248c4288847087a52e45f58bf117d21b3c4268905015a260452a8f450d4a1164268433396362f240568bef0c8e277a14ec1a5056a24a20a4c35131a20522038c07101c657c20a4c29d158202b45f783511792278442788eb10a21fac426890502422fcc3bd897f13062fc42eb864d30e219b422287530c8a190c3068613076a1bcc7a28beb0d4e1ca43938b9b0ff21fd43e6814909ea29bc0e180b52d7d052604a814902b60cca1a8c79706a2512c04a4351853a2b04ca0832b815a2fbc0908bf30ef60a5cc8b8b84853b02b45f78bf10bae0a845e482832966025458d82bf05322e12141c12117e60e441c3839317362ef404a815b175d083ea5980948243083c5e480ad17de2fc4c6885d902421a9436183592a3203545f68a0b012a0d7cc418a5517ce1b4414e8bac82431d14141820f015a2fbcc6880d5012a2c6c5f8812106a22b0441f94f717d90a0e2d68954841f02b45f7820f0bb22fc2107cbf105060a841078be90d9e0caa107c0ad17de083c1aa8ac102421506ce38f94865702b45f78297170a0a843c0832b121223ac8e0432b815a2fbc56081210f02083c19286f30d4a1d12141c2a1015a2fbc560812131f1083e0568bef041e2fc42ec86a527de2fb4c4d8ac1323e0a5cae18b852e86205c5d6420fa7de2fc4056989b15821e44d11809517da083c5f7878702420a0c5f599e12a3e0a5c5c240ad85466344a618bed179202b49c68851118a0a94af18ac0815b530c5f68bc9271a2144462868d0f160a9456082172b8602b42ad800f930207e4a5484b50e2e57d42a0800f07c21b1426440ad8bc2530c5f6868d2b861e345e4938d10924f0442888890f921e2c1528ac113020cac9cb8be72bc23154057806b05362e1434291f12a8609741f4843d086e5e1c1f183e101591a3634685e1a9862f245f6878b054a2b044c08bf131a2670c4268851120a2314a9c8bd90bbe1784aef92cb2b8619ec2a0878d0d2115060fc85412b751a462f085df0b9a19bc39e8b3f0d4a1b24379468d97b20a940468a9117e21774813468595822e144af8be68ceb3bc433a46838fee282c5f78bed17e62b045e48b85072222bc1db45b783ae16da2d6c49f0b5919f6024808a8b5b1a0c33e8019215a16b4b1789fe8d0716b433e8019270609f411585b68cfb09f413c85ad05421a0cb179383297a5c5433e94090bd61a7a33ec5ad2c5e42b44ec867d0d3d1a0e20783510b5a02044ec85e513fd16862d0859d2601196e30b8c42846b045411a42e985d20b8c86a462984ba274230fc27f16ce50922ffc20d042e2b4a1bdc5df1e1509c6138837a8be719e400245d38ba6010c01d908c8ba728548a34039a0f2413401c90ae8b6f263c04a45418e2a5c0a279c77f33362542201c541005a204c20184f3095116aebc286171f9d14662db85190b5602322e0d2150dc516f618383588b6f291c73a45ab885e62ea2c7c115011916260f893de812f010c04b408b930e022a2b4d7d10b8241622b3c1d71f2602522b2d9df1cfa3fc22a4cc752bea286a2a2c29704ea2d9a2a1d29125ea0bc48ae453d8cda4f5c804453b8eb61d8c3b595af139114e62c5985488b32cec9428e2317f25b44622845913cd14ae5e48bef1582582c5f34041808200fc7df44f597922fcc3f68bea89bb0d5c92d441b842a13ec3c1855d1182226cbad87dd0d9e531c20d956e89af2bfc68d8cab337a3462237d3f313710ade60484f5182d0abe3c2877f1cd5051e08a895680130b3400482ec826700fc177966a81a72ec42ae409d813a033c06983dd009a09dc04e8111022e0a9421785a9018a0a8413e94bb0e8a04cc18285e5000e15ec2be8fef181e2454b3c8377233e44b41238ff8826701340698429085e027406282a10266001c17d85390b52027415285e48267001c0888117060e0c24099802d2f9a0d5a04ec0d30a8619ec39f85df0a760f742d482770cf219fc1518147061214ac0ad84c32986028404e851d13360ddc5bd9292828f034c1ee854305460d5c15b84292b0e0c9414d867b0e7e177c331853b000e051c21780af0b520b34157801b2c8205d4295955300d2673426e8f0d0a9a104406f84df275e31342f786d908dd0adeb3f82b7311d0abe003804d015e00b46ac80a1013a5fc42068a290a7a135c073810b0f8e213c786895b0bee05ac27f9685055d150e2a18aab31f1150e06983dd0a8a10bc2a1852b02b6))) (q (ReplayFast.packedGroup 6 0x1a64068c36303fe0114068963106ee225c11a821f028e195c0e5914521ca20d423492bd256204cc960437786ee15cc0ff804501a258c405e8277054e225cabd82352762005406384a3178a1dac8cb891486ef02f40ff82a704ee0054bc884a283ff07fc1b1c0bd068300642f541ff81a258c449640d18b6e03442d3808b00c2017c0ff8007149a5e4418f8ef5242a031c27383bb06c507fe2db80bd011a103c4ac80d10b4e225c0039631149a125cae192bb03fe0d543b4915c83ff0d0492d40d181a216dc35482cd03fe02f4046840f112e58c4ae1958718e6208a0ffc0d1033b1a4c92d40d1833a1aa42db88972c6202f490a9421018e08040ff8767149a256403083bb01a2026cb2040d1881e0b3482f95c30a8a034427684b52d5a0ddc2be419d8d5216dcb1880bd0d6a48543b3808b002a2a5403081ed060e0b2c0d281b1046a067235ac3090d5316dc44b80bd00d6173435a86a90db255ec15383bb0a9625bc6988d33160632b4257c649095d152ea10854b134a195c54046d9ac6202f469586d92842152c54a81a509924dac88d46d992de34aa354c6b50b6e58c405e85cd011a005454a864d09a20bdc3a281a7034a13249b5911b075a1aa235ac0bd01ee34c469986b5160512be07284ae8dab039c32384ae8d6b003c34fc17f080916de02280470b6d0d062078a47001e0d0482f4693a39609148ae4691843e12b404d94068d071e4410f8682867f1e1419f958c8d1b0f74ccf4631815e18c2342c6a50d291a0e14b870e86d3031c06a40ed8ef20824076850506d11a06109889d2d0919de008801b0d1d19a63348b39054219dc70846699c2219a433bc8271b6919a670882a302fe3852333c6470f0e565a32dcb7517820e3460b464d89360062220c4411ab517e61668c10893702044ff86690bf20a8424d45f981020a942fc83dd254517e6152973085b71a1c16d87290bf1192e29b887c8bc32a9c82e45b5b45e40222d9c5f51ea516b68b2916320a2444cb88932f11b259cc8af457da2be55f495e4571a2c653cc9604543841602e432d452b869217644ef83b90ea66652289d3ef03a7087c0d3922b0136074a27ac13f335d139e1de80c689c3248cb1f94b888cb129c232843089bb1df4463952089b3250470b44cd922a137218fca4d1a3906ee53396b0819306ec94c409b927a07340e5814713fe1734003804b039a5574064864b0daa026c4cc815b063e072c0a394b3099a446c0ec89eb04662a5c264927104fa150c2a68bf50eda4ebc1518bbf0c2e19242a3832b2d99133600381cd0192026c4cc815b0396051ca5984bf86aa1014ac38d3f310103260e681cb02b6001c02580c904090c7e0e681cb02b6012c18f8205000e03261aa80c90af10c7e26284c7039a072c0a3955d02b652cc003804b03fa026c4cc8a6508660d545ef89cb0bd6651cb40948d0cf20c7ca234483944a133220fd447083e50fa22dc7290739116610d8219165d115e16d85b488a3114424544498f163daa222c07913ee21c4213442b84321e8a141c3470505071e1ca81c682ff17640bf440b8f0247020d0c1f5034106be2b881ae807312fc01c42718e3609c2157c789055d0b2616182c886f3010c215436f822a256200fc01d003d0c7e2b8831e86a31e4433b43338562397a195c5530ee50c6e34085ea85b3199c20542bd8ed616ca141c2130edd068e61789ec8343068c0d04257800e0af20d7c57d035d08761668ae083f33b1c48a82b506350526241814904a60b620d4d0cf0352094c12690aa835342dc12290c2833b263c0d480948337303c18341499d9645ca090c711107903d629897e081e71df4c2040f1815e5262056d8a11d7d00beca5901c801f05245f68121005e56ec0078bc917e629ac04a402f82422fcc0078bc901e600bc1c38bbd04d22e14078814914162fb40568bef25964f8c4da8c61158103ce078800f17920524a818bec81e304845f9814917da07e4017825d036a003c5058bc9015a25fc4c180f10e5a1c94a49885110921f2441c80f3015e4e2c5cd80f515821a0cb828bbd06de078c0ce819b021a00c4060879b0f6d03d6090814917da26140fc40f382422fcc07887250e5a05245f681f9034e66b40078bc902922fb4a498849107221443e4802f04ba04845f980ad17de2b0427388af03c608745c240f1805e003c5e4814917da04845f980ad17de03cc56080f5070e03c45de80af04d2144c5c240f5829202b40798ac102422fcc5f6800f17922fbc3bd80f4843b0dbcb828bbc81e7003c5e4814917da04845f982832926213c475884b11e6282c0568bef0ef65274c2e866d0ea203cc398402f82922fb4090832b005e087412b956d03f1095e1a8802f829202b4560802f0656003c5e48bed17de04845f9877b01e203d6a49991130ba212c427875111e623ac398866d01e71ba45f840f182422fcc0078bc907224e2c5cd402f801e2f241cf814914162fb40568bef02422fcc3bd898101ea2f9c32380f11582039c07981f90e5a1c94a49985d10a2212442787c91112014c9c7934909b22fa4548934907d200bc1f183e108b503ce0a4800f14162f245f680ad17de4b2cb6a82570fa103c61958981066607dc07880f3132a5c52199c21d015a052407a8be702422fbc195800f17922fb44c08299170a4f0c6308bad271a4b2c42881f91112) (q (ReplayFast.packedGroup 6 0x14a61800527b6001c2d3835906ae0bf43a5831e800b001c2d38005054a02f420985e50b8a0a841ab831f2f9a07bc0fe81710b7100162e685a7064a006406b81a1000a008c17e80e90bbe001c2f9811b08ce0b3420786a50e1e0f742438453089e5b9412b906522760aac16382a3321204046d1411b81ae001408d82353101046e00c80d7000a008c17e830101d206842ef80070be641b404a8271053609fcb2a8a5281d3008c18082fd0342001c2d385e52f22170c07480c706ae0a9c18f81fd02960a541358051251d03a62d385e500460c0417e80d708da00140d08019069e03a408d83e309821c5c09e967f2c8205ec4e3413da0da0a5c13f809520de294a08dc0e901a2169c28a40e98b4e179408d81a107ba0ef460080232f220c0417e80d70032132c0fd83dd08da006423780e9283a05dc18e849081d30f7426580e904ee124208dc6c3004700140d080d70b4e0d641de84b7287e30040b5871101a20aec26392ef08020ff2002c1bf0546169c002846701a206fc08d87910342089c35c86c3000e0eec1aa85e51802293415d8f9d0b8a1c4c38884c708ba0c3415083c70f22008c156411b883e06fc15181bf0d7a0c041918943000a119c0d0800700320c942d386a50b9a03449d58a4d0b8a14e41f184c10e2e15e408d84d5027a06ba08dc223230267b408d4579837e0c8c0d093ab0a72130438b85c50b4e001423380d10d7a001c00c83250d4a173456f82a109ab2efc2a693af0b4a185c26a854708f63b8a29cc5a7000a119c068851585760682191d3db037d07962ce8ef2837f06fc1ac82fd0d861af406381a1000e035c1bd827129862dec78641bf837e104c2d3800706ae0c7c1ab80c702e205d40038538837f169c06381a1000e0d6415390ef06ae4eacbc882fd2bd207f414a814b04d601442bc4005837e0c8c5268005069e0792020c64927d65b349e0854711ca21ea002c1a106464eac2e28005037e29341ab83dd0b4e5e4402082fd00320aec1dd8515028e124228ad99d003226ea191c1bf05fa01040d085df000e09c42f940418a2a079402081bf000a068406b857b07ba1b0c1918b7b29864eaa191c0c7037e0c0416681a1081e43540c18efe808306fc00283230a2a031c18082cd0342035c00c83dd0d86256c86a8d0b008217bc0d0840f0b0e198c77e91932269161e2bd93aa8a2b0c8c252c2a314990c8e0f283bd037e06840028301000e00642d383dd0d7a1b0c1bd84df180211bc26581fb8a2a121a0f2c1bf000a068400385a7018e0f7435e837b057506fe0028359083e05ae0d083dd000e035c00c85a70d721e444b99559338e27bc30298070b8a0d54191958703de07f40b88b792f361242002c1a1037e10a42e2842d001e103c00380d703ca250c0fd95c327b64eac1ac82a50f2612941668b3b000a01dc77f827102d507ee2d381bf0b8a17940f289430da507960df85c5000e169c2c385e5003256020dfc1bf0d862a4ca8c95c2837f06840f284c103f6079426081a1037e034421941bfab86561c0df41e583420c942e686990602132c0f2876d0e2e561c0df93aa83cb530c9ed81e5297615842af8e2317f22cec0f8875d2da2129c4f34699a88e5e1c95995c28d230a8c06341fb8d3210ca0d0c619034217ac3c992e514d9068630c85a70bd217141ab97cf0402620206bc0d706b2035c2d381a10bca001c00c85f30e1e596a0d0c21f01ae0d54348955d2dc657a4955809b341d035e06b81fb0b4e17a418081d7341e2a34b848b4314da087c0e98b7881af07ec10085a70bd20c0406b9a0f034226a453641fb8602075c392830105fa169c0fd80d10bca0aec02681a10e5d07ee36181fb05fa1b4e151977306ad07eeaa980af0e4a0c0417e8019064a1b4c0f681f1043e20cc38a84332796130413b8449244647f497492f3252207ec8ae4449854a15344a9841101ce313422497c88e2b103c1668019064a1a942e68429054a1cc44b88715207e4042398c2c52b851b4e2ef80070be6160c3928301341e2a3444f84cb085258c402680690da51cbe0039a0f13520c7c1ab47258602009a338c6470ce11c6e0738647277252fa162c2c50af91c560078a0b00ee2d04c1c8b228e1f556443947058422143a338c7810ce1046e9d8811a8b4b2efc30b8e5b1812169472b46e3977e2fd4450841083370d3c0cd46d98db2103c18d46e1948e61ea36cc67b0e8a1b0c25b46b58a6625ea354c0e527a91a4e0b383128c5f671c00c83be8a1f0394afd43418e921d4433842b789c2611c28795108407080c15b899d14a10a367738356837b3e7c0de902480330d04146801914050d061a089fe88db0eec11443418cf60a341a04447818e27fa146c2a1018e27fc24d82a12976111c06382a50f9e52f4afb829930aa18f43178da92cea6524786988116e20a343af83930405111e24d82a508da0a841ac87cf271652ec3179383018e0a942f58a11088e272a2f9c67f0be5195e1ca8c368b6f04dc2fe8d2e8ae709a4726446983ee54ea1bbd16f121d0d8e08a8045219107fe4c782c0826745dc5b440dd940e46c470340d18266011406880bd12b252cc06e4133817a25641b180d12c6207fc9d18133041d07fe100842d01a24f6c05e82a72af629342304133836a04cc06893db017a0a9c1b19631274607fc91993db31a107feac2816a8267) (ReplayFast.packedGroup 6 0x2a5208cc03522064574523916119f6454c88e82ad0a9e456c08c814d89820c1a08cca4722c233ec8a9915d223a153c8ad840509821ba48b240358a32291c01a82ef124d00d65238035022b1a447be40358a32291c67d8927007e00d47be91cf25ae006497e98c10b3a08f43fd88010f3a210c501840f01020fac15392ed04ee0ebc260909f25fe06dc22d4035807e165c124919b047a20044218a030032146404082a704ee0ebc83181b7147a0e72001c00331590036023808a80070034960914700224b0c00191f504ee49ec846997f0ffe236c01a8663125a4d8a01ac00323ea49ec8a38011258609dc846997f0ffe236c40088e3001a4b0417892a101a2119c4d3400d800609e48fa400380064b0400c864d001a451c92285eb057100368a3800325820064922867b0571000e8a38119001a00d4807927b0c5204540a6924505c6000c0bb92c2800717d42ce8729030e4cbc1338003012208f440087ff1086236c1cd9373036a119ca6e41878e52210446c839b26e606d4233823482f71a1cb1488212a59053601a900f0c52045493d800d0136512417d8301243a253c9614035a28e05348a38035001a17d42ce927b02f60b3417d8301047a487496188210ff505ee8a3817b2586004412a92be82f700340bd908d24f6026c0259147006a17d447682f10ff6208470f921c82f7451c01a81192c4a4cbc3fd8255257e004496188ed24f505361289244801b451c86d803f023217d42ce817b064a49ec177823d0ff6200c40087ff265e1f5442188db04ce098c00698ad0b9a004496191b70e52653c76e814d050a0e64104899282d705ac9224119823205ee922914702d709148db411982d60464846817b025e0bec019417b82f64b0c0b5835b228e436c47c8187228e4a8490a92bb26d61acc95c4187a28e23e440088e32c6a4ae49ac927a82f70044c56417780220ae20b5d21d06ba49ea09ec6e50dce1bac1f6411984ba380a06ec0930f4e5c4203fd4912b2a513a02ac55f0b121582026c379047900ce04d979a804b001c02784c31e7a13bc92b89d28047075c0ac82e68023004400285a70046009401981770c9a037452398f701a25e442f285c3090e18141df81f108c900ce00885eb009a0094a448005027a134c02680bd02323fd4326840f020605ac007919b00aa05ec019807f0f661e749bf9251106e3d420bdc6a514d23d420b5c04d000a02f47fa925b0306433c26381f8827b00941908025009a53dc002811924b600445df829917ea192420885cd2f96264a08cc0250d863b1a026c007027a00940118011000a169c1b385e5149a07e415385c5064255eca8c816b098e11842b4800f1efe0464099804d131d05ae2d380110bca171452685eb000a119c1ef849702321db492d413d8022080452380d10c9a124413b813c81af185c298946e804b0044526816b27b605ec01280af000e004400285a70b9a061c14b82a10bca07e42e185c500d60d8c0ce854d177e2fd4084864901ad061e0bd8025000e008c00285a703f201147f7416b82f6009409e8277004904f600885a72f2207e405e801509460a9a08cc011000a169c526858c81bb0014c3d402581ba05ac26384c1106e04f4012801101a2001413f81d7030e06844c78119000a15a409941a1a12e06ea0c3c1d7001e159c04a8633030e41b20b5c0dd002203440fc413d80225cc2012d3db002203740688007004600142d385eb0bca2934b9882bb098e13041f181d70e2e3fbc012925b1fea433c3198a44804b1c5c26393db18e615a401240dd802217ac3269498804706fcc3c8022804b075c0ff90a88047009400281bf1fea0684011843309820372011c0252966546400281a124b606fc7fa813d27b600442d386a50b9a17a42e181dd02d62dac5e38be3035e083401195bd0d9e2f6a0eec4c703f506be5b58be117ba2f1c5f2820d035e22ec46881dc835f34f45ee8bc717ca06dc0dc84f281bb154c92d84c7219e49441f99258804b001492d8011035e027c05081fb004a2f7c5df876d0982479c326926124b2497492a86150c2e13a2012c0a1013e068401285a704461304bc384eb0c9a03720d7c00524b6068401281af08ce07ec3b683dd0447169cca384c112f907ee0df81f98342004452f41bf8036004c04541af8342004c00880d114be001400880d11fea496c2d384c707ce433c3268183211e003a0d0c0110b8a4eaa074c0cb08a1004633f82a5000e19e44e2817706f619ec0bd8011090e18245b382a50cfe19e44e281770022157c151817b000a001c1bd85a70cf661ec24384530c02119c00a8959081e011406d80e91d2a08a43638147059a06cc0fc8822802305dc002817b30f610b4003867f0cf227141bd867b0b4e17340d081bf1e260a6c15198d12986496c152895900d6001c35295c307b606bc36488730df613c4ade86c7002207bc1668ee90ac6108a0dfc2a5000e19fc33c89c502ee0dec30481a10bbe187a0d7d5c323de5d0c0118e311ada1a2c66a41a182ee0014c3d842d054a00544ac80070cf6169c0579829008a25b414f955305460c8413b885500c2496c22488d708be12120bdc00502ee10bcc3d4177800a0c6a0b5c0051fea412c92d413d8832494208dcd71065e3732080c575250503a6337958081af1f043e493c111de28bc4988d7280471bf4b459684800b))))) (q (q (q (ReplayFast.packedGroup 6 0x252c901410388ee004a067ce99026503369b4802b100215b451340c58d5e004a040c5072b9900de84d80372146031483b800513ba004c002909f083a0f448288a03210e020418886732089031601b90a30022427c1269062806f00dc50f9050806f004c0628f9f2c4621844029051002600dc00c90a126d2421a062c0131406421c20789f520a102f605c958280cf1b44033402b8e520792012c2a5004a17acc3b802a8177110c00940a988ea4bda015c013005602f40128a031ef9025e456915c805700ac049c01113fd00ae7e0902b00560bc4800402b80560f44049939926423f02049c02b1f3e3f042d18103003209e407b8fe72002024c0de80ba805709f47e090292056400402193691006217c04b9024804b02044ff80110256020401290011f8240ac178849b0056103c00189f31f7a1f5c7d780cf2041009601280c5019a04ac088811704ee001c0af81350b16001c24d8003006e02042078433087626bc1fd83ff002202a40bd824723a246ac8e98e8d1f7905ee0019163227245948a2856a82bf126c0958003010210ec008817b22c6456c8ae91392206459450c824b2166057c893417b8936103c12391d1239246ac8e987292109033e01280cf0102126c20781312f360b341624177a272458c88991650e5216ca0afc12b000600dc01280cf019a126c2078111022e265c166830105f60984abe9163227205bc3948138804b126c207812b000605dc16680252afa1ee2012c177059a057c24d812b004a174c001840f07ae15c4a79885d10b641448b288e311b62a2489c417781020a841ac987a82bf02040958011087504ae1e88012823f0f449e8859b0b2a004497e4119a6160082042c315231d013ebec8dec808347cc72a8e88806b003c0a28094804b4f44008914e804713dc51190a6803729c419c40138026000c00d8119000a291c00c804f275e3c34c408041006a130c3948745004627340af911b02562ea4012842909da05da012cd2914fa367a011c00500321d1404d94b30046080ccf780248047026c5238429163a008a020c11905f6006c00385a900824f6c1ab8561298607bc18f40418232006400d800505f6291cc408f0d000e16a402784c302b605543a2804106ae2decbf88ea704e23472020c019000a1d1404e8a47000e0eec4148619106e291cc4093af000e16a42e683dd008212944be40418eda153414b82a304fe06ec5fa8bbf04ba3e5c020401b823227fc501811f02b60f7411a81190032001c4ff8cfb3182031c9ed8a03009e022c00d811f04fe0a5c17d84c70986056c1ee8cd70e8a299483795c3045a02143748c52823f27fc08c80c70776013c04584c7003a280c040851927b60ef467d8019289220441ee8cd70e8a54f40e9854b075a0a8c5518297173104663708f7c805740a478390008027000c009802b148e3df414b80c68187167411e402bb0f6004c001802b1f8227fc08c915b018600648b1801122ca44e4394896f0b320a6c2f3915d023e4dac1348a96818727fc00891651f8200648b190b305020b3404e9051227206dc8af85ad0e8a075c061847b04d20a5c04a807b07ba257208cc9ff002200648b184ab22ca3f040bd9138805700ac4ff40ab9f5e095487640a3a96a4bf2015c01900260a0400180110b4200ac9d7829b0bce6204abd80a3005202ac123902b05ea3bdcb5d8509203502ae8e982f51dee4f848e2850920c5028e01584a104ee3c344b7823d10021ffc47188db0146091cc2691d32386418c3da89a6814740ac7cf89a7102a119c311901a813f61fc008814c80573ebc8598247217d004e003800300560464c3d801313fe00442d484293102027c1dd83bd054617943b389b927b625bc051953306ea0c1c25f40a3814609bc0cd92b7078d027e2d48011013e19e433f85df0156181c4db85bd062e0d5a055c4df0d3616f204fc2770b9a0c9452685e5054e61541468b43262a2c7c11282070dc5004e4ff987b003216a40ce8013013e02ac24683e6833b61ec2d480110bd2651c2f58275054616f42e18375136d0466015811930f5061e008987e82f742cc8ad8a1922b905368b29899205504660158003003227fc00893af1e1a04640a687290069053600c89ff002225bc0a6809d04fd0536008801931021d1400c8325196e09fc057814d0bce07640bbcb730809053615282a3161e347c0728c4d0f0a101208ccf0d00324ebc008896f006a620439485990232047c123917f231a17d40bd411fa166047c88e41199fce253c7f64035a58e4592015c007000633ec5238049006a04647be80190cfa006c03080c714060eec04089f1054609fc01584f114ca0534cf7402b94060f740578a030102031c9ed98c100d6017411581a719ae00ac08487c90eda2fd45df88ef065624dc2a34119948e630452380070232249c0bb80190092291c67d80c701160d5450183bb27b6006c00e805f00c2267c17e80811a06061c3b6846704fe0174ad786b6830f0eec00c970f09e2303c3b5858504fe0f8454f860b1da905de28c8cfb242a561c0c382ef080a031c9ed8d3e8233291c7be40358006291c54280030092291c67d8007006a449c8a9916122ba440c08c8177030f0064523916119f6061c2d786971e4e19d42098973054e0ef42e54187a2ca25bcb104177a2ba105c17e921522ca029c3748d670102) (q (ReplayFast.packedGroup 6 0x31c404880a3237618f40508d27015e0e3c28c8490812336c40368e0d011a382470a8527018231c43b88091015e02a46f940c19c2a03040368e0d011a382429380a31b62086c49d95110a3237cc3068a9a8183028c6d883911a4e163c9c540a39b6201b4706808d1c12028c6f985252596540c0608e15197e0e44693815b03022f82060cdb100da00940518e0d011a38246f9852525962cd43c5863b18e2066405c8495213a349c13e98f8816b18dc16487448147023405180b5015e036c3b840b580da38340468e09014638542938db10152540c1c8938b1a4d02a60368e0d011a382470a85271b62086c6388cbf09c2544421e9848814701b47068db1011a028c0548c7131d646ec693838f2a0502a69c58414814702bc06d80a19c2601b46d8808d1c1231c4c758199067e46ec693406d81824f6c6d894b3011a38240368be08123083453784e1072611cca88406d812201b46fc408d8146030405183b51c02023405085131b6102865f08e1309fe1de40b4834b09ea2262046cbe1016a37cc0508c71015202e40468db0816b028c05a80c1aa32385205ac0a1015236c43bf80a31a6a37e407389cf17c102a69ed80a3814638340608e15016a02846f984dd015231c2051ce0d014636c405a80c11c2a032491a8c70819314d494940c1814636c40908d27104a31c43c8871127da1d0400c8e13077e07b45f0808f028a0d1426290ce816b028c6d880b51c2a1c44412812127da31c4693801907120efc6c581ed04f20dfa05ac0a31b62028470680a918e2567c1c688bd1b164f0414b96791996097407296d92a4237e4a528df28153028c6d880a11c1a074c7c58be10eb2384cb81862d1c01028e7068e13104e2f82050c0251669024663882090a5e06643bf8393124600944288b350f92039c4d9938f02fa25aa036c025166a084c3bf8721075e32fc1db88510f9231c442388c52b3e38343258df301220434036808d016a1fac53184931a6a3824a5c82b70a5e070c0a083c48123039c0728df9199634d43a3892f1c11023663882130efe1c841d78cbf076e21440128b350c9637cca6d808d01ce37e2046c2130efe1c841d78cbf076e21443f58c710ee234d4706853527f252946c5404b804a193404640438fce2f3a016c487092202842688d250992251c01683fb024900f604d8a208077046c19b83491ac100c6012808c805746cc9194029805200f4025803100261a4407b80c9340e08d2014c01307a2127c02586630052174c051815f012100a601d915f020603340098043018209dc01482a3006202a4152866302221b6478682f1187e00ac03d85f51fcd044601d92930026010c01882a50cc61ca41788fbd03ca119c23585f5144247ea066c49f275d030624f93af0026012c4b78277018262bc08180cd1e19040e025803b25f50306025896f002662bc01480a9093e0a94331916522c644e47e081770e521b64c81402980260f4424f804b27a2198c9d78f0d018209dc01491651f82444c39485f50c36237c42f962322b900a606082771e1a127c9d782cd0096004c331804300524b1c2fa802a81833c34c3d849f275e0b34054804b002600dc13f80a3018208cc8b2816f0e520f02018c0a9002200ec97d803b020600c49494103893e00ec97c4031802600c44b780c9315e033633180cc819300ec8af40c1802602a424f80370022028c8b29163227218848594031806202a414f803b01364972048d163227245943949228806300dc01e8031022a02a4008803b093e198c949915f25f2033497d403b8026030424f804b003600ec048849f0d22010c3319229275d0306025803b012204ca025c011015100ee048849f0cc6458c51b803b315e48a201dc03b04ee00ec02580910cc6127c8b191391486237c42f83d10152444c00885f522ca032418c88971d09024624f801308ea458c24f801308ea4a5c05482a500224c04178957d081e02349d7403b806e040c01b803d006202a4008809102224592018c03b00623f02048c49f0152004400d80c101221efc43081e100250306088927c8123045424f827f053600dcb1b80c1012204d41ad8111227218fc08b4135893e198c3dd827522aa4b842f781e4822f00dc24f866310022374cbf936322c5045624f827f0152004408b80f68193127c8b1859b07a20ddc7e040a9893e0454064916104fe4a5405482cd05c60bbc16b925f21da489c025809b1c3d02a6064849f022a4bf490091610cc6004c02180a92431032608a916104ee044200dc01b0191045609a85cd022905360638f7c828f07340e58146826b17344ff41118026028e1e8803d093e00dc0518135002240accda8a8f022253cc08b814c826b00f44ff40a387a204d401e80370842127c05184791f7a621209ac3d1007a127c01b813502f611e461d417ba6420bc401e8f0c826b04d435285a3006e00ec01e849f0cc605ec1eb94f310b6236c9d79365022e00a20bdc3d102bf127c4964135807a61ea099c0f7264100f6152967d0079016eabe8002807b04545238011007a016c100411792de08cc88d403d807a045452380030022127c08b926331c63ef49194117807a04545238003093e045c17594f3048a197208bc03d022a004412291d2807b04545238003093e0044331803722c645943dc803d10b6236c9b191388223127c33193012056) (ReplayFast.packedGroup 6 0x34540b18467081e0f740018405172e53cc27f915c87cb058c1f2840f07ba15f21f2c4650052346c14c80dd1856082c3bd89fb1a1d058e232849300520f940b180dd18560a6468880b908ca00a468d80e71a321e1c35a443f887a11d206ec40529660a640148d1b08ca2e5c68c972b1182226c28280dd1a1e199c21e8493084211d41f281a7087e147223ac0db2995037623280dd053111ce27c818b08df5b4c27144659d8e1192236c5d908d5119620280291a360a645cb846502fe3462232cd13080a11945cb80291a360a640899a1f1a2911aea8797590ea61b6a232c4050052346c14c8d0f172e118e2eb87810a0e1184478890d326a61c2230c7cb0fc627dc0f395a2887f12ac25a95db1a29037603c80dc87cb344414c8d1b1a2e344c21f888111ca0f941b58d1e87cb0a6468b8d1b1a22344c21f8881117a3e3468c888b0f9655e405e8c2a8253039c296403d9a1e0a6468c84050a025ddc46188eb1a3600f468985d707ca04a4abd4163880a0a641da8d15172e687c68d41299a32346c1f4870b172d037668c80dd10f20a6206ec783080902c629a944f117e23cc9dd88bd107223243be83a1343657b40cb93f90e064dbc05887330d0e058c09480dd04f5117e352852a81bb038c06e445d9fbe092a05ec20b01790d2e1a5868088b319348fc42a780520a9a229c0051fe90da604d8368858710849f640b5858602d2228c49f32a5113e1c984b2889313fcb2f43b7859a2cf21a9c353020507de0fb83b6885f185c5e943f58abe0fd40898bc7076a2f3c331878f17ae2f542eb94b316d214bc2f592f687eb52cc1da8bcf0abe1e3c5eb870117aa1d6c3bb8bcb0c8e046c07383c116d2066421784ab269e13bc5d5816107461b441fa442f876a2f3c3bb878f17ae2f5438098470c8e046c4558847110e4d241f495871756019e1d180668153057405444298f0219aa211c063331d0f3e1e799228843193400c803130f5107e9ae81e312f51076bc793a51fa510660088a4709a104a61d280e50251105e6ec8dd318ba37446a1855888272f9403b820c881b0d0c2ec8a2f0ea63d121ebc3dd090d00f63239870805b25cc1eb4007800e00b2012c02500790f2e00383ca80bb009402e4065804a0192017c025005d0d8e0038362880700942db4401804a11621fdc0250bfd0fce003840287db001c2df43e7804a15121f2c02509ad0aae01282aa87c700944b443e1804a3d2a1efc0071ab10f6e0128b6687af001c2e543c7800e12f21e2c0070bc10f06012840c877f00944c643b7800e24fa1d6c00713dd0e6e0128a94871f0094525414b804a052a1c5c007251d0e2601283da84bf009412f4137804a04da096c02502590c46012831086f7001c8694379804a60a21bbc00718890da601291ec86cf00942fe435d800e47621a2c025187d0cfe0128b36867b00947c34339804a2b5200ac02500290cb60128b3a8657001c8d84323800e3a9a190c0250a990c7e0038a00863b0094a6e431b800e1d3218cc02506590c36012981085eb009419e42eb804a3e02173c0252f790b1e0129640858b001c37d42b9800e195215bc02513490a9e01282a6855b009456542a5804a24e2151c02512690a860128948853f00944a2429b804a2c3a14cc02515fd0a560128b00851b00945824285804a2c2213ec025156d09e60128aba84e3009457a4267804a2b42131c02515d509860128ae884af009457e424d804a2bba125c02515ed09160128af0845b00945a24229804a2b0a113c025164908960128ace844700945ab421b804a2c82106c025167108260128abe840f00945764203804a2d32100c025169507fe0128b2c83f7009458941f9804a2d020f2c025161507860128b1483bb009457941bd804a2ad20ddc02515f506be0128ad2834b009456441a1804a2b120cec025157106060128acc82fb00945af417b804a2c420bbc02515ad05be0128ae282bf00945594151804a2c6209ac02516b504ce0128b16824b00945ae4121804a2be208dc0251579045e0128b26822b00945954111804a2cba081c025164503de0128b3081db009458340cd804a2b1a064c025165103060cc94b90fca0702054c3e50e19028e01485ea8123229c043408d80ee01b6231972a80b3385c3348be4802f005c638806d1b16016470a838d0119016602c8d2701220a8459a801718e246ecc7c8df304fa028605c803680db0164693801718e202440368e0d056235940508e151c2603b45f040a18d86281202cc01718e2024402c80a103da02341ca8e15338e09e4a0440a18122016400b8c710c5e38541ca808d97c20234036801731d6024405082a116690166046806d002e31c47068e091b160e2470984b100b22f8200bc09100da2f8400b8d8b2a7a0694256809b1322349c7099735068a496a00bc0a31be6024404680a903ae03043c8815134461f4c6938019002e57fc3a240c18152075c0578be1011a38240368e0d014637cc2928e150efa3e8c9918b3481532f84054815b1a4e028c6f9809107163854d1182c30456026c49640a9811a38240368e0d014637cc2929735253d028e048821f00da38340468e09004e564c1508be102b6362c59a8d270d063854293838b014351b403b90048123028c0488369014601ac0128b3500da38346d8878b0436023463898eb014216d46f940a19b62))) (q (ReplayFast.packedGroup 6 0x34d46e6864701ce0e840e68c0b02d204ea0e6d9a9087a14840f6856082770ed46eb40c5827653140d8871d0a4210f46f680c506fd04ee25f813b1bda37040d8871d02225c14662864901ca24dc47293c1051609741bf413b83621c74047878f2906553c9c294090c5618e4350813b0c461d0415c86c3078d031608884bf04ba09a466293eb103a4f0444488e5292224dc6e68d35020502ee9ed82a68057004c893840f2b9a2184402808b0056433a045d25b002619342078047039a166c0458063018a02ec87e912507a6215c42e885b0f3a238c45a88db07d6076489484c52266269c89040c5808e022c0e680130c9a103cae6885d116a031416681d9102211e4905426daafa004a0ecc0470116018c92d82cd16a206d405f869505aa1b7c15981d90a7e154c02041cda4b6004c326840f2262573442b879d039a011c04584c52346018c93283eb24a5073620780130c9a44c4ae68861100a49d45d38047011648f4408997f20fd072e258819d095e2dfa098c34d066e12c40ce951f16fd025e1a68ea28097118419a84d48053060419a8150803b004c00e841907a2025c014801d22ca10648b086e922b900a600e90b322ca282442e88e30096458c4b786b10e5244e200ec96d00260f44098802922b645748b2859f003a018c0e5910322a60b1c1f58467112904c620784231d0900a609881cb22ca004c2cf83d1228200a48938019046a0bec8b1848708ce447489c831b05b6018c47d8e851d3900a68af82cd22ba004c1e891650dda07341f1998f31fe018c74280290e5644e20e6d15f081e19348b184430e4e2444cf541cb839a072c4cf83de841b00a42ee84d880b309b432c402997ca016462b80291c22016419293ee80b3083400b854d1b6a2784424883910a21f2402c821108264e3c6fd8e1706ae687c70294a9054e15cc72697731c16363412e82a906e1153601493db1c21016601884131fe900a62a98058802f00a400b40d18052034226cc02909b10abe01482ae81a700a4069454b80524eaa1dfc029077d052e014814a8a8f00a431342bb80520aea2a2c0290b8d0af601482bc8a7300a45d840ad805202b2291c0290a4514b601490c48a2b00a43b3451380525bd2284c029149913f601498ec861b00a418644f980522efa27bc02918a113d601497dc89e700a4b9a42ad80520ab2278c029187113be0148d0889d700a46d244e980522e3a26fc0291b9513760148e4889af00a45fd422d805208b226ac0291831132e0148c12840300a410041ff805207fa0f2c02903c905be014816e899300a463144c380522e92260c0291a8112fe0148de8897b00a46a744b78052378a259c029180912c60148bb4894b00a45bb44a18052377224fc02919d504d60148134826700a4099412580520492090c0290241126e0148d6a892f00a46ab449580523962246c02919c912160148c0c88ef00a4730446580523992230c0291ae911460148bd2888b00a46ea443980523292217c02919a50fce0148e3487cb00a469943e18052306a1a9c0291bd50cc60148e6a862700a46a4409380524ad2016c02d0842024c3a2402d88421d14008896d00c6017c01487450d7e1ae44b9802d0f22052a179c029085e2f5a14cc029001e305c30b8c1283f3003c1f0850500ee07e2110c07b2061083e03e811a838f312cbbb41c181c604320cdcd87033506e610d8db51b6636b46918bc6831701f403d818082c72ea403b829a814b00c47fa4065814a0192082c7290081040e0078103020a36e40148dbf343e3702082c00f020a36fc6e098d102c5041624f81050062003c0818dab00f603746e098d10a0e062c6db84510db2114c53f8dc283171774007850731a201ec07389f708c211143e2890d0fba202437b98332e76096a082c10501ba4d3c255958707d2044c6db818b012a040c1da95191b76370cc2388ab110e4d24a618dbe82c703740b18102831752cc06e41639d66118c6d581131b6d04166af80dd02060ed46dd800f06a60cc410881670372058c08281c11982071c3e081d71072370c6dd80950316097413495151af5071e00783310206357c0b380dd076a0d4c1088dbb0382330408186a3271e36da0e0c3a301ca52cc04a8199059e0bcc40d8831062504166af800f02ce0cc408180af020a3304382819f8f8a1f0441893c10625041606e83b506a6040c0078211015e04143e08d5f066206e40b181671b760e8c0e08db701ce09ec0cc819f012a35ec1109540838303741da86a2820b040c08280e70d4636da0c5c1991abe0e8c081827b01ce39346db41639b86059c081821101ba0ed41d1813f03121f643ed87df278220b49dd87c7062633040c58163015e000c082815b03c6025440681c08373546406e418b8206084409f81890fb2229406e83b51b76370c0b1800302b605740aa8095101a043c0cc8d4b308e52e413d8d7b095610f407397e707e636da0b1c7db277603741da8dbb038e083a083c3e9087103760818dbd001e00a46df817f1b8100f614082a6800710840b18003007a0f7424380031a32119420280291a360a6421e86670a0a2e5a03cc43d090d00f6014803c8007000ca8c8d1e80070a6406e8c2b041600a468d846501ce0f942978d17076a34540018d0f290222143ee8b9700f205a408384fd0372062a001c0dd18560f942978d17076a) (q (ReplayFast.packedGroup 6 0x5d0c0d040a18e0612b413c40538da20e8c29882ad0c2e1e1c1ea891300a6192404ec2970379023e0ad80210302087c00782ad0c2e015c0d2878708420c1c2ec85ab0642140ccdf97a5033a023c16599f32b8a005404e9892811f087c1568297135606f406f957280af003c1569519044a185c01082ad33420a5c0c0819d037a17643248a3911ca10a2010c2ad001e185c3bd815b2966015c9bb82ad0c2e046c0d2838900ae14c407a88c900420e1c42986a504f20c1c15a82eb271901ce07d83df02ad015e15681a50712218a017c0bd27ae3e9a001c02f02da000a017c073080a023c0b2802f01da015c3c4821708be5e82039c10700e6450c202808f02ca00bc08f80ed00ae108442687dd0f12050410b813f13a606240c6855f07ba01ac3ad94fb128e10ec21980a10796050a083c0732286023c0b2802f01da015c210878903ce03c462640ed82ca220c039405782ca01cc0a0808f080a03b404a81ad00ad03b642887c901da01cc8a18405109e23ac444808f02ca00bc1d794f502c634ac1df93490ce201ac0834163823e00bc0398165011e21443e480ed29ea450c202884d120a21242108789073e044c696928507861b3cc9682d925e503b608f95190282023c61e8d3702c6402202bc073228610140b28789011e0504017840f023e015c076416580e60504047811f2a32125c278839303062134428816511361fac1f285372c0224840ca819909de0c4c38e83b50a3e130425595db0809060e08f9519092e050427883930efe643c0474165805e047c0a084f12a32125c039808f042e213444d8165062610142af8561076a1d640f684c12f3e147a0b2c84b11e6214442387eb07261dfc29781992b3a52e40e2860d0c6101ce039840481db30cc0898c3080e7047ca8c8ba9098600bc21087850282023c10b8b63124653d400783dd29f6121c5ce843d089a13845d04057842e0ee4426890511361f7427f81692e4664b41a595db1316015c03985cf07e217249a940a589564d3a017cf03075e0d6401780a4811f047c9ed8003011e000c781840503ca1764076811f2a320a6c0b28727188d03b6076816da7b6047a0b2c00303ca047ca8c829b0ef614aa076c1410006047ca8c8345035e101413e82f506b203b414a850724b503b608f951905360f2442887eb028a496c0c184ff03860a341da80ec828352cc08fc4050282047c13e8165052e10140a081ab023e098413e972b118623ac2054165904e000a0a1c011000d05060a182a702ca05045d481ab0d3e047a0b2c165023e08640d5878708421014a8f817f102e648c5ca8541173d05960a181ab02ca047a0a0c143023e06ac0a08165880a05fc5be41418282047c10c81ab0c921eb439087872a3e513cc9195e7080a05947288b9f102e48d47ca8cf4828306ac324811f04321e1cc8b816d11de26f2058c0b1028207aa0b6c1ab023e23143e48889289e567c2f681c1080e02bc0b64143852e050a0e0c1df03ee0ff20b6c42102da532c616416d887a11340b64143823e08640018405028606ac08f87870842117c3a2414386b206ac001811f080a209c10c878708423b1c5d4845f0dbd02c6a2788bf27760864058814305f101be03781c085071b4419b85d90df106ae08f840503ca06ac26141fd81721ad20fbc711058506ae10c99bb011905b60d784f1292230c20b2c405023e14145cf99a72c35047e5d199bb097a0a140b28421002606ac08f800303ee0a140b2842102da40a20fbcba30f1201dc14189cf0f32400407081b708f2178a0d5c4bd050a2e8c14b81aa82cb12f41428ba302ca06ae65980e529361f24477840b0809059614b80c702ca3fd40b6828482cb00ac53d925a828b00ac7fa41279fea00ac01840dd805a1242050cd35173a13fc1da8d38811f52cc1fd4085805e0e541c7407f83fa0212027c08f1bda044425f80c51bca013c632959f0f0e100403f951f198901fe093808f1bda12fc0628de5009e3194acf88bf11e622f441c85350f0e0a04050807f1b0a17dcb9c936f0e3e1c0c599836d2e22184c56c873280ff023c6f680c51bca013c6328535022212fca5294a31b9a10f403f40a1822203140278c6501420372093c08f1bda044425f80c51bca013c6328535015e2ccc9b68d852e0a3312027c08f1bda03146f284bf0842049c06e804f0a624be2093c1271b9a1134a8281ab0eca07dc9994127834e03146f28421022212fc093851d096a375ccf184751b65049e25f81a7022203146f2843d08aa199c06d8411063e54ba047c0c51bca044425f82b3011e319498c95072982373421e8667096a1042047c2b32376023c00184bf018a37943c38bd5028a049c6eb8ec70aed049e0d88d85074206541598711018a37942008111097e12d428d843d089a373407386471816059c9a78d62811f0acc2338721097e03146f287870802044452d8a572906023c69d843d1b9a039c323866729222204443881f11ca33140b284b51b0a375c1d08197059e136c09383410e0e1c24c9885910ba24dc2159c0c51bca044425f80dd05660ae4632891f198a0b1c0d88164858f12fc3c381111b0a33f481142b9882a0ace21098f8818b52cc63280c51b0a12fc088813b1b82150ca8c8dec83b3193497c41cda966319209dc0c51b0a04ec0cb8c6501b6241a09dc11117aa08440628d85097e) (ReplayFast.packedGroup 6 0xa9a003c45103fe0004018801700f612fc0518547145500060008007094254641a981ff005e040ca5983dd0782132432684510a5a14bc248848700ee02bc21e81450182031c09f843b08a65e82003d51900020d4c0ff802f020612fc228852d0ef201dc0a280c707ba0ed421d8361088900060178103000234d4089855f07ba15843ae864d03e2124402a8007003e66344b6854b0875000600983d100021934029803b003610c201dc01307a2193401d843b0037004400d403b9faa0532000c64d005e040ca598053000204ec6ef81111b9a319438080e70a5e004cab383d100f10006029877b005e040c00083b5019201746e3400189a6193401781032966014c380800118b614bc04380bd1ac21b4401d8a3f1476089c2ec80530ef600bc081840f0aa622a44528847120a244c03382830de61aac32186450d4a1a9c2b787f51146217c1ee97a10a160f4c1ab808b00ee404a043c02f02061934ac3934f07fe0f7424884b901b2032c74140018c8e014c380850d0bb21934017810329661dec207805d054205dc14f852f000210a4309860f01ee22ac42388a7110e019c0bd958707d2021c36586cd0fea233442f880f07ba121c21e96e509325bac075826507a647da043c647010e07a4052849881ef00bc08194b302ee014c32680bda972029621e83d680031c0447788eb108e0004c2380a502f501762ec864d2966039c00986710e360f44477843d09161f2405783c10215014ea8c8ded2a322f5c0838113025100bea59811b08ce103ca8c880d00ba02f4029802f1bda377c08880fb1b9900be2ec811f0c2e49b447788e70fd61f24423887f11e61cdc07b80b9005e082c29e810b08fa371c03b81e30e02611c4a686ab282903de113830f019102f60ff84c906a6137c250830f11561f1c05e405d82365464326811300ba119c40683c1026e04f419e8177022203dc08b830d019200842ec861709fe1124380992d214a06dc4818734827b00dc05c8c5d18ca687c5b4413783fe114426484450a5a12fc03b80b909fe496c0638fa080bb119c02e99650cbe0a9a02ec31d00ba0de421d90dd0575014e2648c6718b6014c62f411b876a046a094c35301ee3acc6e7411f81ee00bc6e7411ba9660f04a8c864d009e047c08d81ff0a5a11441a9844500ee0ec208fc04f0c9a046c0ff852d08a213241a9844500ee14dc35684ff028a40bc00192150999046e08382a72e0a046c0108bbb0a862da208dc6170bb2046c08b8c5d00ee14f208dc617343e13fc0bb85372609041e5eb80f7343e376207dc701025103d653b800281df00b4a4c40ed88421242058c1970ef614d4b9c80b080a7014c1b540cd84be11b45ea40a1860a0b54001409d86ee000a04cc30305a2000a004c0090336000a032c49d00c9023e17683090005015e158800280a70e0447740218042057c029813700ae0ab40d293e3118623ac047811b0302102c04e408f80a606941d7808e80a7546411293db00a5023e08d8057067a4b2a029c1810236008402980cd02be113c491405780a60334010815f0a5214bc0d295190449014e1568057044a1dec02981bd0c921434010815f05460a9404781a527b6046c1e083931246536415f88511092184c30b860f11124f0441c800f1a6a08a407796d92a86097404c9679295e09e437f83b30d120db2047c2ad00ae0894010815f2b3e2304461890511d6023c001840d0301023e0298057044a0ab4010815f06ce023c13c871d03620dfc12e959f117a4f04435819d055a06f4324823f0511023eacf88bf11e64eec45e88390a6a1c0c1c697392bda0be4a008a790005015e02b808f001d015e010815f2a3204dc0d28711055a014c0de86490586060408d8a3504120f748dd82f530ca0c8440387192e661b741ae405380a6015c007405380a60894047d519034a1084010815f03ee046cc7c800305ea514a02bc053044a1c44161811b055a54640c081a5294e0d7c114405380a65c1413c405380ae0824010815f00a614dc1568617071a60c448d88eb31de0ab202bc2ad00a6185c010815f0a6e0762029c053034a0084156800f1a6a08a432393db0302046c1e089de80a700840af94cf052e046a010c053055a52cc0d287870042000c0c08057044a1ab4047800f0c2e14c405080cd0e0210d490b83d50452076c48e88c5108e57e42aa9461087a0c8405ac4ab07ee5e74276876b0afd0286a5981a500ae0894047800f0a620ab430b802100060604356842109764c24a2385d9260d023e22c805280af52cc0d28181055a1e1c31d805702360e24b42884d120a023c0d083210d0a5722047c63b2966060402b838902365a1442488390042000c05a827907065254066938905524d6c18c4057855a176434a801108421a0c115800f005a66ca029d4b3034a0ab4104805300ae089431d81810a021a54352892b0139015e02b94b3041206940108003055a23a448281810d5a14041a1869c80af014c10494b3034a0ab414b8bb30379014ea59811b0712015c029822480af0824a5981a5055a18ec41f818080a752cc10481a50042000c1c897190301008653b8021064e0892010c0210302003c02b81a50a620ab430b815b0142014c14b81bd0bb20e94324813d1fa1014e010815b014206040078057034a14c41568617011e1a941ea805312320674482834f1eb2)))) (q (q (ReplayFast.packedGroup 6 0xa9c03680770176117406b807b011a00dca37408d8a4a02061618711171501b6153801f00fa1764010834d010201ccb958505118261d44828c48803f02ec00f802f0159007e04b806d0f0202ec00f80bd171a092c1a69a1f19ba62fc1fb8145000a2e3428482a719720d541d186d102e60234048815d06f5024665c824b042204ac2678091060e12d461280c103323382060c3f705520fbc06f84a681230fdc0b9821f12c611a40e780d11e360f7a046c0050ed60af49ca84ab03ea07bc060850307ee1dacade8ce10c8204ac612997701a2023467487010122611a060c7650842056c17d82b720024c3c1be8230817b025c00f812b00da176405d80bd02fe03045fa83f7317e01240a2800506aa0324062876b0c8256f4b6684d11716056c2948b60819303e407e837709a103161fb84a6818301b405e817f12c201cc20780970926176405d9923323e543c1e7846b1182230c3a986430c8a079c0718049113623ac3368599317e2e24272858109c502f6039809700da1e042ec8021069a242c9a28263317e077204bc06d0bb202ec04b8073017a14140bf811d048902f601086d5170d025e5c6824b1d663362024c097069a0cdc0e5401f80da176405e83f7204e10c40df83f7009219f4162876b003d02f603685d901762fd4978406d81760484274848d04320d3403640ad97063334103801702fe3322052cd93000502361ee842101b9022e12490ba810f33342ec801681070a9c03b81bb2e7a02069ed845c80fb048403b84e880f7095c03b8b9280f3099c03b8b6080e7086410a802080e302ec668842f049a003c0bf8cd480cf056c01fc64d002200fc00881530006145410e82d504fe14ec8cb405d82562a6c068403f82b2028428a8e3f2e3a00fc7c5875b04de1a3a025c6bb150500ee025834d066e12c2017c06f081e00c4033807100760174207802f0bb602b414b93ef093e04d4cd0832501ca11840b3819f13ed01c601d805d081e00c40179519054e000403983471fea0d5c03885db041a40041c9838708720a742754071881e00c401d8001005e01cc1a38ff506ae0c2c02e80192a320abc1538281059a028c81c8fc700f601e4198807102f901ee1a38213077221343ee83a9040601c424a4079803240e4bb982fd20021ca481d407184260d1c51989e300e21e642dd944d0ffa090a039c40f0062028c05690268077103c05185dd081e00ea02ec40f005e00c4037805d25663fd202ec02f064a4fbc763402f805e1774207805d00df01ec03e802080cf028c813405d814600ea017c02f081e028c018818b00b2176c813405989e61352017c02f054e01542ed840f014600c40c5903080ab1084232849f026a039403d8219021a1f1c46180d30aae1e443a1871108ee149429483f30d0610e2017c02f08ca0a5c000852d30c900be2078059014600bc5428054805f103c02c802f014663a202cc2970002100410b8222805f028c14b8291051e176c000801b0f120ee4c328993188e368494a884d10a2088c3218387070621b440487c900f6109c12d802f08f252b202ac5db00aa0a5c0004055b0ca28c47268e4480a71b047f9404f8e420a64079800e800f000419d800302b60c9448a8007054e09040398059011e1b1411b4043ae36004a017c07b0211001e0b8817507be0742000c02f000e0004210804f0bb213d4021805300ba00845e590d91f0a1c6c0578055087a532c081405d800200bc027804300a60e24282817f023a089a029c11517a23acc6e44043809e00bc0038001008604544998bd100ee687c0a28dd3317e0d5a021c04f00020e240178007008617641a6817f1482455c0bd98bf022d010e0218103009e00bc2ec802100aa014ca3740558a6614c45b482b917ad014e01080070086040c02782f3005a014cc5f8fab06ae03545b48533017241ea029c2f3005e184430a897912ea0084000804f09ea17641c48411179a648cc3a80cd323e1b3c46088c30c8a18ec067889b0f8e14cc0fe80ff017201bc0f380e100ea11bc20f40438002013c27a802f0bb20e2400384210d1a03bc15384590e8e6484041843d0822041c97984170d9e455c378834d019e1c8c021404f80020e240178007084237940888bd500ee014c081804f1b9a0154153404f8222013c073938f0fa21f042fd8881087e524202ac001000e00bc1c4811117aa01dc0298103009e377c6f28787084203bc3a384591bda10f473f8c6480a7013c6ef8de50f0e04447c6852501fe22f4a8f87d118ca229466281e301ce37343a3843d296e53246f695ab1b0900de016801308f200da01fc269054d00be00084bf096e07fc10c8513011a1142003c0011516001c0ff84b7002e12fc28981c708a1001e00080311516151c0518007022208846d940078002001c08a89331b5e118c5e84007800213d41c480311516151c051855d30ea23043a989050df2287401790308003001c000802f043601dc5e3402f80f6083a003c007005e073201dc031204d00be0008007018a377ca8c8ded0a8e028c29792f6800f000401880010146151c0039031005e00040518547206200eca8c834d0a0e3fd40dc835706b20becbb9403b8002151c0518fb300760d347fa801906b240e47e382cd0b3a00fc11e880310be40c40408012807700042a380a3000e40c4017cbc709f60fd45e6401bb3ca) (q (ReplayFast.packedGroup 6 0x72440087ff11c6210c46d809101a2145423382cb06b60e641cb8101134e1bbc2044091a7a207244008843259e2c3422d8048811b173486f9281079a42f402486e90e524b5447c4083807e002401c8013059a00c432680110ca22c3485e804905fa308c0089061289a200c3ea9380807f004c16686af0061004e009800300620054004806b07a200fc17182ef05ae049c06384e7077601f452c80110106063c03f96e307b6022e018837506e61dd410286d705220b9c1fc408381163f8a03ec0310c9a021c188403f87a2000c11c823b006219342078015037e002403e82f71dda0f6443087bf007e031c0418087a9320342041c1b504724a5417082492c4e58dc8bc91a90c1207ca01fc03f1ce901f61e8807d01034a5412491aa80fb0044268404580620f6c004c009002500ee28c9280801300c44b680630012004447e4009807601ac018814506de011400a80c709ce25b41cd83bb00c2017c031807d046a051c4d581a700121dac1b18bb90102485424183068103000c52c976f0a3221ba03ec96d00be00ec0358031028a031c1dd804501b601f4001899714b21464268407d8062119c20782cd00eb53cc009405982a201440f040499b4e4b3201dc03104a60c94035896d00be01cc9f78059005300ec14b801f00924304257802880b30c944b6805f00b2094c94a82e3000601cc32681bf081e0114347875b04ee5d2cabe8f8b06561944240823480e70c94000814b06920d1c197876b0cee2eda02cc031081e034402280110026119c19280db076e53ca027c01f002e1084010804f11de23943e493c100fa17b2027c0170042007c3c380732a3e513cb08804f103a1f242f6847b001e02bc02ac12b01d9013e00b8021003e1e1cb08842127d6097413f8051002e008400f80730f0e547ca27802d00e6154c60e92db01b6013a00bc05109aa014409a801f054e005c02880730aa6125427c816900aa0c94cdd803b056213ac02c843901aa14e4a7886a880b303941d28073032e09ec3e086a880ab005c2a984f900a212540b4801f00ee01cc0c887df0f8e1aa200bc01f00a201d403981350d521f1441887c12782020444080e500ee154cba19587064a0fa450b94e7000213741fb805900aa005a040c13500761a4c230407589aa0146040801f00e601441a6850514825cac413925b118600043e386a902660d3c0018075045a020c1009587317e0fa4212801681075cac460890511361f742828783083605a4c4e91572f4e5d6c00b817900d6173409283e902de08ac21b4075948204ccb9588bd11024f0446089050a0a0d343c1946929ce0fa4ac382010d9e6724c4e40518102007c2a9805100ea13e4ba1803b096208fc8cd407580a2008400f80e50856020421080732eee496c45e88c306864f043e38003091e043405780750106003c05c938b09490146040805109ae007c01080e50f06021c057802d12f60f842988535001e036c25240878102008400f80e50856005c3c1842114ba193c01080e5084201cc145814f29de207421e88c50ab611c4a65800e80a30c940408021003e039421580170aa61084039808709f20fdcc5f817309620d5c1aa823f011a09fc1dd825d050e206440e88310f92300c086816100d627f478d8e8306ee0142046c01f00420394040878300e602bc016810b12f60f840cf852702c2235c2424087864a0204010801f01ca10ac00b842100e65ddc45e88c327821f1c247810d015e021c52e8286810f01cc11f824f0962455cc5f84b28107119c00992f30c3a2a842f8408180e6007c32485d9081661d447788e50a0a1f249e0802127d617b412e80af084209fa03ec9d727d501ee1aa84210d2a00b416486b90d7e556495583ac80f30a5c00f4071869e000a037c465069a132a036c6c30005010e23f8020806f0e34058401f803e0a9c01b93db19cd00de00f8b91006e0a9c2a9804319da01b4038802f0d0602b4613806f0a520b0c3888ce280df108403b801f093e03c4737406d854e007c0218ced0f2200dc24f8b9100ee03fc61382590c76338c2928e6f0fa202bc0f38a73027e075a021c037003e127c5c8821100ee27a44f282a70086035c3d688630a6203fc30b802f010e17442ea87530c82190c31288c1117a39bc3e88c2702321f7444d88a5015e02dc05980df03c6079c071847319be0fdc254843d296e48ac6714043884200dc00f849f172201dc038806f289e39bc3e888bd015e078cab288a5008610f4226806c80df01c400f82a70a6a149c613923519c501b6a5b8ce2806f06ec00fc01f006e02ec22e4037806e01c400f82a700da01ec03c807700de14d42938b61246a2e2a037c01f00f201dc4b0896500fa01b403d806f0aa601cc01b87810bb25b34a37944f0ea6190c322861311822414009890f10ae1fe435386f30de20c94098974317e901e600f806d00f601bc2a980ad00e600dc210807100fa17640358021069a141408e824507ba116434680e900f20aac0418e9100061b2436780a907960772036c01f00de154c0568073006e01c403e87810bb20a9c341807900da00841a68505023a09141f682710a5256d40cc8e91117a1d3c36788a511fe0774288843d016901b600f82a7006e01c434180790e4201dc0368529010101b600f807d00de01cc01b85d92daa51bc32189c3002500de00f807d0bb2) (ReplayFast.packedGroup 6 0x1ca435888fb10be04ac32883d308ce0c741b240238036193400f802300f200e401580270155008e00f80390056008c0d482e50025008e00d801f00764fbc32680b700da00e401580170046015cba181a91cea46740d1818500820b04190872d0cb606dc9b64023802e01ac0ea81a91cea46740d1877b030a00a43968021008655440114017802e01ba05bc01f011d00ee03c801a803f193401a401b8c9a006a001c01f0076000a00bc281002d01661408058809f0a0402740518502014200ec2cd33750026004801c816b002422140b380124512019c2cd006502c61408440815b0b341b440ab85020ca2054d8730005029e0048592814b0b345a840a3859a4c7204cc10f003d025e1668e3e81230554001408d85f6000a045c009221502260048fb4810f002488240858012441a041c009224502060048fb680ff09ac00f407d82ba000a03dc009224101d6004825a80cb0024898406380124432030c0091f71017e0048fc280b700248844053801243fa026c0091f95012e0049132809300247e4404584d2007a01fc2ff0005006e00d8001054e00e40158007019e00fc1348e75070a09ca01fc015054e0f6c251896d052601ca01cc12b087500be19d8000803700d4501802f007e0ef400d8039008a0b3403d4039807e012401c83bb006a006c16693ed0c5e1c44004835508962f7c8b48fc322ce13f419f4049801200fc01a854d00360b3400980851f810116004803f006a28dc2a64039a16a00fa01ac9ff00360b342238035002a00e4019812b00f900e600a81d3059a075c4b6806302563ca4cf78362806b27fc00d82cd16a227fc01a896d046a018c54f403593fe111c1de83bb081e006c166812b229e011413f8049007203b401a4039802a01fcbef831701165b8a01ac00900723f8483783d9209e216c01a800f012a236c85c90b10cae5a3a024c015059a5dbc4d1831710de0c540454045852e111a01fc3ab003500ee15a8269066607d449440238996176460a401b93fe111c0958023003609dc9c580028037006ca36402393fe111ca36829702560ef401182770622000c90a946d025600ec17e8013007e10c4245854500ca41a46c386c5078900fe004801f20de413c04a8c21154a08fc6b685d9093500ee001921528da04ac00a81bf060e16c4865804506ea1ea4218402393fe111ca36812b003709fccb9896c80330ce44ae84f7189e02240254013a272002621080130012006400d801105a9006e009800900320234030805b2529004e00980090032004405040138006004c0118009098e006a011c00900320262009c00900320282005c2a71c9a04b40094009801200bc136400980320024051800b059a00ec1b4827f00320024040803f098e0eac14b906f004600641aa977327b60024ae189ca80770064b4c8049000a021a005c4670032002c207804d0142004404b82cd29e60f7401d404d80ea09dc005840f08ce020c02682cd29e6024400280190012198402f8feb00a6115c80c40758016103c2338019014a0284008808300ea0b34a79803a814b119c005840f009a0b34a798009010657bc02f909100a6030c00288010ffe40644718a86809b000c00c8009009a028e002803f05a6091c16f404d8106000c0058311009902460058083001210ea041c3dd00170064004800b030e028203ac0190012000c04880608017002c23382cd005e01d2005c055000608ec06d82770032028c01780810106013400593db06aa131471e802d0a9218d2005c0030016194c33240978032002400180a100c20044048cee5011a016e128805a811b002412982551fe9021e12a8fe2810700fc0404067850241ba030c00920020b8c7fa405b85ae483a024c0190012400417782d71f5100fe54e8019825600fc00c800300920a5c1ac404980121594178809e807f0b34017805a8033012401f801900c204bc0338233006609fa033c049007e0184097818f054e0ef400180190102019c4929313006609fc1ba87750012272c2629a2512e64f6c9a7804080cf00244e040618092000c00480610022296437a802f21aa27cc55440618092000c026c00901020bbc0554049807e006416682fd05f600bc15383af069e00249e8804d1002210cabe901900a6017c39480490731017e0049017048e46fa029c0091ffd01261ad8f76808b029c20e90ca807f00fc0088048807f00fc02282a727de108400480a500921454b8e8e3f2e865ab40208fdd013e1ca42b240498012048a022c2cd0036028c207957d02d500fe04780110036002400182e9219e0bbc772401b80760b3400d403b8012014a00dc02f2af9004e000833909ee012c291992e801304ac00982cd0062103cabe80310c9a002400d803f0075006e02280310c9a002400d803f00910116018864d0012418401fc49101a1006e004803f001a018c030804700260b3400a81bf289a2004421804500360a9c1d7805f0ca2139c180839b21be1ca41cc839d06b606d413a95330c0606cc2bd85830eea235c2e0405f80621934043401b808a00fc006805f006201ac14882970002031c00d81270ca2019c1398385019d00fe009803f059a00c4326840f0012020c8d392830076420ca2680d1085a1fec24592770f3a5bec13f8493074d020e00480310c9a004c166803f0106023418480c7075e48549e88307002a))) (q (ReplayFast.packedGroup 4 0x4ac2e6864d003e04fc023839b00f201740df801506a2029403a8071101600643f087c9080606240b380590a1e02bc076400b80360014095801f0016003c6928032801f015400f800b0036000c03c800502561934056827f0466019c1698a610a2e1544007977300ee0cb2005c64d00360014001801f011a004c13b800b08ce009c9ed809b00f201c4095802d0032008c03b97330049009e024804d2002020422b8060804b0aac02c823f0109008e011807700be012402681052001008e1908059047e021a00cc04f1db6305c02d80530e52022a005c01f0026026c0018079011a01c4095864d063a0094b4f802d27b602cc0078095001608bc11f80b1141a07ec24d8d69006e35ba009c64d000609fc03c801f011a01c409584910256019c9d193db001608fc6b680511ad1002e04481f9010d000e0638003127a007a001c3ab007a0d5c001801904ee00b400580128033007c03e801b007a024404c83570006193413f807f011a0d5c0008005064a103c03e809d06460e2c034848907d20064009401f8036001409584d08037193400d8023004e00e4023801f005601e47c580bf037e1d6c05080ab0d1e028c07a4027804600e405280230072006c3268035005606fc0d18e75004e00fc036909905ba1cb40ea40278346103c05381930292) (q (ReplayFast.packedGroup 3 0x4002806b00564f6c0148509037e004402b800907cd001600d8011000a000c00d8515000219349f78d93043a17e4ba196ad0082027c3d087291fb90016c3c80030c9a04ac00240018036004400180010056006c068812b0c9a00f420c8047014204bc0068491013201ca000c0010016003a000c01b0022000c095864d000a00040038915019e0d1c3d083490152506a002c40f01063d0c002400f80360044001808e8017000c00d8011014204ac326840f000200bc28a803d00ca01ec041809707223d0c05a804526c217d4031400580f601940258729016a4d842b681388007006c005800327b603440358005064a) (ReplayFast.packedGroup 1 0x401880928003000400d800527b6000c015806b0b9a01e400b8007003a0d0c01084af1829001e00d85cd0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37874 : (runProg 6 (evenMask 217) (s37874,get4 s37874 0) p37874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h83 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R (R (R Z6832 u40 40) u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4418,(R (R Z7471 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1808,(R Z5042 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z5776,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z174,Z3680,Z6981,Z174⟩,⟨Z1129,Z4638,(R Z7694 u94 94),Z1129⟩,⟨Z1957,(R Z5163 u124 124),Z1957,Z1957⟩,⟨(R Z2906 u104 104),(R Z6011 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z349,Z3858,(R (R Z7178 u82 82) u83 83),Z349⟩,⟨Z1330,Z4816,(R (R Z7832 u40 40) u104 104),Z1330⟩,⟨Z2259,Z5523,Z2259,Z2259⟩,⟨(R u63 Z3127 63),(R Z6408 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R Z4086 u76 76),(R (R Z7303 u83 83) u110 110),Z579⟩,⟨Z1499,(R Z4955 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z5659,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z6678 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,(R (R Z6863 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4480,(R Z7607 u108 108),(R u79 Z788 79)⟩,⟨Z1834,Z5094,Z1834,Z1834⟩,⟨(R Z2778 u22 22),Z5803,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R (R Z7020 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4706,(R (R Z7724 u94 94) u108 108),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2024 u104 104),(R Z5188 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6136,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R (R Z7227 u82 82) u94 94),(R u1 Z415 1)⟩,⟨(R Z1392 u83 83),Z4849,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R Z2345 u110 110),Z5542,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3177,Z6490,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4136,(R Z7340 u83 83),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4974 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5703 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R Z6726 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,Z6889,(R u1 Z44 1)⟩,⟨(R u20 Z923 20),Z4524,Z7643,(R u20 Z923 20)⟩,⟨Z1885,Z5118,Z1885,Z1885⟩,⟨Z2806,Z5827,Z2806,Z2806⟩⟩,⟨⟨(R Z272 u22 22),Z3760,(R (R Z7064 u83 83) u110 110),(R Z272 u22 22)⟩,⟨Z1274,(R Z4742 u76 76),(R (R Z7752 u40 40) u104 104),Z1274⟩,⟨(R u106 Z2170 106),Z5455,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3009,(R Z6204 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z460,Z3998,(R (R Z7246 u82 82) u94 94),Z460⟩,⟨(R u20 Z1408 20),(R Z4874 u124 124),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2401,Z5574,Z2401,Z2401⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z6575 u40 40) u104 104),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z693,Z4175,(R Z7361 u83 83),Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4998 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R Z5723 u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R Z6922 u83 83),(R u65 Z116 65)⟩,⟨Z1038,Z4552,(R (R Z7671 u40 40) u104 104),Z1038⟩,⟨Z1920,Z5144,Z1920,Z1920⟩,⟨Z2855,(R Z5866 u124 124),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),Z3817,Z7135,(R u15 Z302 15)⟩,⟨Z1298,Z4764,(R (R Z7801 u40 40) u104 104),Z1298⟩,⟨Z2210,Z5499,Z2210,Z2210⟩,⟨(R u127 Z3063 127),(R Z6260 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4061 u76 76),(R (R (R Z7275 u40 40) u82 82) u104 104),Z512⟩,⟨Z1454,(R Z4906 u76 76),Z1454,Z1454⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z5600,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3252 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4354,(R Z7423 u94 94),(R u15 Z731 15)⟩,⟨(R u106 Z1752 106),(R Z5018 u76 76),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2685,Z5746,Z2685,Z2685⟩,⟨Z3437,Z6780,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R Z6837 u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4428,Z7568,(R u15 Z759 15)⟩,⟨Z1813,(R Z5046 u76 76),Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z5780,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3686,(R Z6989 u94 94),(R Z190 u84 84)⟩,⟨(R Z1151 u24 24),Z4678,(R (R Z7707 u94 94) u108 108),(R Z1151 u24 24)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5168,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u49 Z2927 49),(R Z6040 u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3862,(R (R Z7186 u82 82) u83 83),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4822,(R Z7851 u110 110),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2263 u42 42),Z5529,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3139 63),(R (R Z6423 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z586,(R Z4098 u76 76),(R Z7322 u83 83),Z586⟩,⟨Z1506,(R Z4960 u76 76),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z5663,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z6688 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R (R Z6867 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),Z4498,(R (R Z7617 u40 40) u104 104),(R Z810 u76 76)⟩,⟨Z1847,Z5103,Z1847,Z1847⟩,⟨Z2787,Z5807,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z238 65),Z3737,Z7036,(R u65 Z238 65)⟩,⟨Z1235,(R Z4716 u124 124),(R (R Z7728 u94 94) u110 110),Z1235⟩,⟨Z2029,(R Z5192 u124 124),Z2029,Z2029⟩,⟨Z2972,(R Z6151 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z426 1),Z3884,(R Z7232 u82 82),(R u1 Z426 1)⟩,⟨(R u20 Z1396 20),Z4854,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2352,Z5550,Z2352,Z2352⟩,⟨Z3195,(R (R Z6520 u94 94) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4147,(R (R Z7345 u83 83) u94 94),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4978 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5707 u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,Z6735,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z6905 u82 82),(R u65 Z65 65)⟩,⟨(R u20 Z974 20),Z4536,(R Z7647 u108 108),(R u20 Z974 20)⟩,⟨Z1896,Z5128,Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z5835 u124 124),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3764,Z7104,(R u86 Z281 86)⟩,⟨Z1286,(R Z4747 u76 76),(R Z7760 u108 108),Z1286⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5469,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3018,(R Z6211 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z482 u42 42),Z4007,(R (R Z7252 u82 82) u108 108),(R Z482 u42 42)⟩,⟨(R u20 Z1412 20),Z4890,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5578,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6588 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,Z4186,(R (R (R Z7377 u40 40) u83 83) u104 104),Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5003 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z5728,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z6762 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3647,(R Z6931 u83 83),(R Z139 u83 83)⟩,⟨(R u86 Z1051 86),Z4598,(R Z7681 u108 108),(R u86 Z1051 86)⟩,⟨Z1929,Z5148,Z1929,Z1929⟩,⟨(R Z2880 u40 40),(R Z5871 u124 124),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3828,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u15 Z314 15)⟩,⟨Z1302,Z4799,(R (R (R Z7818 u40 40) u104 104) u108 108),Z1302⟩,⟨Z2230,Z5505,Z2230,Z2230⟩,⟨Z3085,(R (R Z6280 u83 83) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z519 15),(R Z4066 u76 76),(R (R Z7284 u82 82) u108 108),(R u15 Z519 15)⟩,⟨Z1465,(R Z4910 u76 76),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z5621,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R (R Z6643 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4363 u124 124),(R Z7429 u108 108),(R u15 Z738 15)⟩,⟨Z1765,(R Z5023 u76 76),Z1765,Z1765⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z5750 u124 124),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3455,Z6790,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R Z6843 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4454,Z7577,(R u15 Z763 15)⟩,⟨Z1820,(R Z5050 u76 76),Z1820,Z1820⟩,⟨Z2756,Z5785,Z2756,Z2756⟩⟩,⟨⟨Z194,Z3701,Z6998,Z194⟩,⟨(R u88 Z1159 88),(R Z4688 u124 124),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u88 Z1159 88)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5178,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u113 Z2940 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3868,(R Z7194 u82 82),(R u88 Z382 88)⟩,⟨Z1364,Z4827,Z1364,Z1364⟩,⟨Z2318,Z5533,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6444,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,(R Z4106 u76 76),(R Z7329 u83 83),Z590⟩,⟨Z1513,(R (R Z4964 u76 76) u124 124),Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z5674,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),Z6712,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z6875 u108 108),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4508 u124 124),(R Z7635 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5107,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2793,(R Z5812 u124 124),Z2793,Z2793⟩⟩,⟨⟨Z249,Z3742,(R Z7045 u82 82),Z249⟩,⟨Z1259,Z4726,(R (R Z7741 u40 40) u104 104),Z1259⟩,⟨(R Z2107 u42 42),Z5426,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2988 u42 42),Z6168,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z3939,(R Z7236 u82 82),(R u65 Z441 65)⟩,⟨Z1400,Z4858,Z1400,Z1400⟩,⟨Z2362,Z5555,Z2362,Z2362⟩,⟨Z3199,(R (R Z6543 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),Z4155,(R (R Z7350 u83 83) u94 94),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z4986 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2593 u82 82),Z5714,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3345,(R Z6744 u110 110),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3618,(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R u20 Z984 20),Z4542,(R (R Z7653 u40 40) u104 104),(R u20 Z984 20)⟩,⟨Z1901,Z5135,Z1901,Z1901⟩,⟨(R u127 Z2834 127),Z5856,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z288,Z3771,(R Z7114 u110 110),Z288⟩,⟨Z1290,Z4753,Z7768,Z1290⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5477,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3025 63),(R Z6223 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,Z4016,(R Z7256 u82 82),Z491⟩,⟨(R (R Z1441 u76 76) u84 84),Z4894,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5582 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6604 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4322,(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z719 u110 110)⟩,⟨Z1712,(R Z5008 u76 76),Z1712,Z1712⟩,⟨(R u20 Z2654 20),Z5738,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3415,(R Z6767 u83 83),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z148,Z3660,(R Z6971 u94 94),Z148⟩,⟨(R u86 Z1058 86),Z4610,Z7685,(R u86 Z1058 86)⟩,⟨Z1933,Z5154,Z1933,Z1933⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5962 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R (R Z7157 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1306,Z4805,(R (R (R Z7824 u40 40) u104 104) u108 108),Z1306⟩,⟨(R Z2240 u108 108),Z5512,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3092,Z6300,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z550 79),(R Z4074 u76 76),(R Z7290 u82 82),(R u79 Z550 79)⟩,⟨Z1473,(R Z4915 u76 76),Z1473,Z1473⟩,⟨(R u113 Z2525 113),(R Z5630 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R (R Z6651 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4376,(R Z7441 u94 94),(R u79 Z744 79)⟩,⟨Z1788,(R (R Z5027 u76 76) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2701 49),Z5757,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,(R Z6818 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z6847,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4466,(R Z7586 u94 94),(R u15 Z767 15)⟩,⟨Z1827,(R (R Z5054 u76 76) u124 124),Z1827,Z1827⟩,⟨Z2774,Z5790,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3716,Z7015,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4696,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2003,Z5184,Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R Z6104 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3876,(R (R Z7216 u82 82) u94 94),(R u88 Z396 88)⟩,⟨Z1377,(R Z4836 u124 124),Z1377,Z1377⟩,⟨Z2341,Z5538,Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R (R Z6467 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4116 u76 76) u124 124),(R Z7333 u83 83),(R u15 Z622 15)⟩,⟨(R Z1522 u22 22),(R Z4969 u76 76),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2546 49),Z5679,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u124 124),(R Z6720 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z6881,(R u1 Z40 1)⟩,⟨(R u20 Z878 20),Z4520,(R (R Z7639 u94 94) u110 110),(R u20 Z878 20)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5112,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u86 Z2797 86),(R Z5816 u124 124),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z262,Z3749,(R Z7051 u82 82),Z262⟩,⟨Z1265,(R Z4738 u76 76),(R (R Z7748 u40 40) u104 104),Z1265⟩,⟨(R u106 Z2113 106),Z5439,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2997 106),(R Z6186 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3975 u76 76),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u65 Z450 65)⟩,⟨Z1404,Z4867,Z1404,Z1404⟩,⟨(R Z2369 u42 42),Z5560,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3208,(R Z6556 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z689,Z4168,(R (R Z7357 u83 83) u108 108),Z689⟩,⟨(R Z1631 u24 24),(R Z4990 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z5719,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z6751 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z6917 u83 83),(R u1 Z100 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4546 u124 124),(R (R Z7667 u40 40) u104 104),(R (R u20 Z995 20) u24 24)⟩,⟨Z1912,Z5139,Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z5860 u124 124),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z292 86),Z3810,(R Z7127 u94 94),(R u86 Z292 86)⟩,⟨Z1294,Z4758,(R (R Z7787 u108 108) u110 110),Z1294⟩,⟨Z2197,Z5484,Z2197,Z2197⟩,⟨(R u127 Z3056 127),(R Z6243 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4038,(R Z7270 u82 82),(R u106 Z503 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z4900,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2477,(R Z5586 u124 124),Z2477,Z2477⟩,⟨(R u127 Z3248 127),Z6628,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4336,(R (R Z7393 u83 83) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1736 u42 42),(R Z5012 u76 76),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u20 Z2665 20),Z5742,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3432,(R (R Z6775 u83 83) u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3666,(R Z6977 u108 108),Z159⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4620,(R Z7689 u94 94),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1943,Z5159,Z1943,Z1943⟩,⟨(R u88 Z2892 88),Z5996,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,(R (R Z7173 u82 82) u83 83),(R u79 Z341 79)⟩,⟨Z1311,Z4810,(R (R (R Z7828 u40 40) u104 104) u110 110),Z1311⟩,⟨Z2249,Z5518,Z2249,Z2249⟩,⟨Z3096,(R (R Z6323 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),(R Z4079 u76 76),(R (R Z7296 u83 83) u94 94),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),(R (R Z4919 u76 76) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z5653,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z6663,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4406,Z7450,(R u79 Z749 79)⟩,⟨Z1797,(R Z5032 u76 76),Z1797,Z1797⟩,⟨(R u113 Z2727 113),Z5765,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R Z6825 u110 110),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R (R Z6834 u94 94) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4420,(R (R Z7473 u40 40) u104 104),(R u79 Z755 79)⟩,⟨Z1809,(R Z5043 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R Z5777 u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z180,Z3682,(R Z6982 u94 94),Z180⟩,⟨Z1141,(R Z4644 u124 124),(R Z7695 u94 94),Z1141⟩,⟨Z1960,Z5164,Z1960,Z1960⟩,⟨Z2912,(R Z6016 u110 110),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3859,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z353⟩,⟨(R (R Z1335 u82 82) u94 94),Z4817,(R (R Z7833 u108 108) u110 110),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2260,Z5524,Z2260,Z2260⟩,⟨(R u63 Z3128 63),Z6412,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z580,(R Z4087 u76 76),(R Z7304 u83 83),Z580⟩,⟨Z1501,(R Z4956 u76 76),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z5660,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z6679 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,(R (R (R Z6864 u40 40) u104 104) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4482,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u79 Z792 79)⟩,⟨Z1838,Z5096,Z1838,Z1838⟩,⟨(R Z2779 u22 22),Z5804,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R (R Z7021 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4708,(R (R Z7725 u94 94) u108 108),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2025 u104 104),Z5189,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6140,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R Z7228 u82 82),(R u1 Z420 1)⟩,⟨(R Z1393 u83 83),Z4850,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2347,Z5543,Z2347,Z2347⟩,⟨Z3182,(R Z6496 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4138,(R Z7341 u83 83),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4975 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z5704,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z6727 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,Z6891,(R u1 Z45 1)⟩,⟨Z943,Z4530,Z7644,Z943⟩,⟨Z1892,Z5123,Z1892,Z1892⟩,⟨(R u63 Z2808 63),(R Z5830 u124 124),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3761,(R Z7065 u83 83),(R Z273 u22 22)⟩,⟨Z1282,(R Z4743 u76 76),(R (R Z7753 u40 40) u104 104),Z1282⟩,⟨(R u106 Z2171 106),Z5458,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3010 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z470,Z4002,(R (R Z7247 u82 82) u94 94),Z470⟩,⟨(R u20 Z1409 20),Z4875,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5575 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R Z6576 u40 40) u104 104),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z694,Z4176,(R (R (R Z7363 u40 40) u83 83) u104 104),Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5000 u76 76) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z5724,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R (R Z6759 u82 82) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R (R (R Z6925 u40 40) u83 83) u104 104),(R u65 Z118 65)⟩,⟨(R Z1045 u22 22),Z4577,(R (R Z7672 u40 40) u104 104),(R Z1045 u22 22)⟩,⟨Z1922,Z5145,Z1922,Z1922⟩,⟨Z2859,(R Z5868 u124 124),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3823,Z7136,(R u15 Z305 15)⟩,⟨Z1299,Z4765,(R (R Z7802 u40 40) u104 104),Z1299⟩,⟨Z2212,(R Z5501 u124 124),Z2212,Z2212⟩,⟨(R Z3068 u124 124),(R Z6264 u83 83),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4062 u76 76),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u15 Z513 15)⟩,⟨Z1455,(R Z4907 u76 76),Z1455,Z1455⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5606 u124 124),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4358,Z7424,(R u15 Z732 15)⟩,⟨(R u106 Z1753 106),(R (R Z5019 u76 76) u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2694 u124 124),Z5747,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3439,(R Z6782 u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3514,(R Z6838 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4434,(R (R Z7571 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1815,(R Z5047 u76 76),Z1815,Z1815⟩,⟨Z2750,Z5782,Z2750,Z2750⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3688,(R Z6990 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z4680,(R (R Z7708 u94 94) u110 110),(R Z1153 u24 24)⟩,⟨(R Z1973 u104 104),Z5169,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2929 49),Z6054,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3863,(R (R Z7187 u82 82) u83 83),(R (R Z377 u24 24) u40 40)⟩,⟨Z1341,Z4823,Z1341,Z1341⟩,⟨(R Z2264 u42 42),(R Z5530 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z6424 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z587,(R Z4100 u76 76),(R Z7324 u83 83),Z587⟩,⟨Z1507,(R Z4961 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z5669,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3274 63),(R Z6696 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R (R Z6868 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z811,Z4500,(R Z7618 u108 108),Z811⟩,⟨Z1848,Z5104,Z1848,Z1848⟩,⟨(R u86 Z2788 86),(R Z5809 u124 124),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R (R Z7037 u82 82) u83 83),(R u65 Z239 65)⟩,⟨Z1236,Z4718,(R (R Z7729 u94 94) u110 110),Z1236⟩,⟨Z2083,Z5420,Z2083,Z2083⟩,⟨Z2976,(R Z6152 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7233 u82 82) u108 108),(R u65 Z434 65)⟩,⟨Z1397,Z4855,Z1397,Z1397⟩,⟨Z2356,Z5551,Z2356,Z2356⟩,⟨Z3196,(R Z6528 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4148,(R (R (R (R Z7346 u40 40) u83 83) u94 94) u104 104),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4980 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z5708,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,(R Z6737 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R (R Z6906 u82 82) u94 94),(R u65 Z66 65)⟩,⟨(R u20 Z978 20),Z4538,(R Z7648 u110 110),(R u20 Z978 20)⟩,⟨Z1897,Z5129,Z1897,Z1897⟩,⟨(R u63 Z2821 63),(R Z5837 u124 124),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z283 86),Z3765,Z7106,(R u86 Z283 86)⟩,⟨Z1287,(R Z4748 u76 76),(R Z7764 u110 110),Z1287⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5470,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3019 63),(R Z6212 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4008,(R (R Z7253 u82 82) u110 110),(R Z483 u42 42)⟩,⟨Z1413,Z4891,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5579 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z6596,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,Z4188,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2645 u83 83),Z5729,(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3399,(R Z6763 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z6934,Z141⟩,⟨(R u86 Z1052 86),Z4604,(R Z7682 u110 110),(R u86 Z1052 86)⟩,⟨Z1930,Z5151,Z1930,Z1930⟩,⟨(R Z2881 u24 24),(R Z5872 u124 124),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R (R (R Z7154 u40 40) u104 104) u110 110),(R u15 Z315 15)⟩,⟨Z1303,Z4800,(R (R (R Z7819 u40 40) u104 104) u110 110),Z1303⟩,⟨(R Z2236 u108 108),(R Z5506 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R Z6283 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),(R Z4068 u76 76),(R (R Z7286 u82 82) u108 108),(R u15 Z524 15)⟩,⟨Z1469,(R Z4911 u76 76),Z1469,Z1469⟩,⟨(R u49 Z2515 49),Z5622,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z6644 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4364 u124 124),Z7431,(R u15 Z741 15)⟩,⟨Z1770,(R Z5024 u76 76),Z1770,Z1770⟩,⟨(R (R Z2698 u84 84) u124 124),Z5751,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3456,Z6808,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z6844 u110 110),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4458,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u15 Z764 15)⟩,⟨Z1821,(R Z5051 u76 76),Z1821,Z1821⟩,⟨Z2764,(R Z5786 u124 124),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),Z3703,Z6999,(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),Z4690,(R (R (R (R Z7714 u40 40) u94 94) u104 104) u110 110),(R u88 Z1165 88)⟩,⟨Z1977,Z5179,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6092,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3873,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u88 Z385 88)⟩,⟨Z1366,Z4829,Z1366,Z1366⟩,⟨Z2319,Z5534,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6448,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z591,(R Z4108 u76 76),(R Z7330 u83 83),Z591⟩,⟨Z1516,(R Z4965 u76 76),Z1516,Z1516⟩,⟨(R u49 Z2543 49),Z5676,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),Z6713,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3577,(R Z6876 u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4510,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5109,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2794 86),Z5813,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z251,Z3745,(R (R (R Z7046 u40 40) u82 82) u104 104),Z251⟩,⟨Z1260,(R Z4733 u76 76),(R Z7743 u108 108),Z1260⟩,⟨(R Z2108 u42 42),Z5427,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z6172 u82 82) u83 83),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3959,(R Z7237 u82 82),(R u65 Z446 65)⟩,⟨Z1401,Z4859,Z1401,Z1401⟩,⟨Z2363,Z5556,Z2363,Z2363⟩,⟨Z3200,Z6548,Z3200,Z3200⟩⟩,⟨⟨Z669,Z4156,(R (R Z7351 u83 83) u94 94),Z669⟩,⟨(R Z1628 u24 24),(R Z4987 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z5715 u124 124),Z2594,Z2594⟩,⟨Z3351,Z6745,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R (R Z6913 u82 82) u110 110),Z88⟩,⟨(R u20 Z985 20),Z4543,Z7658,(R u20 Z985 20)⟩,⟨Z1905,(R Z5136 u124 124),Z1905,Z1905⟩,⟨(R u127 Z2837 127),Z5857,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z289 86),Z3773,(R Z7118 u94 94),(R u86 Z289 86)⟩,⟨Z1291,Z4754,(R (R (R Z7777 u40 40) u104 104) u108 108),Z1291⟩,⟨Z2189,Z5478,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z6227 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4026,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u106 Z492 106)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z4896 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2454,Z5583,Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6608,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4326,(R (R (R Z7382 u40 40) u83 83) u104 104),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1733 u42 42),(R Z5009 u76 76),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2658,Z5739,Z2658,Z2658⟩,⟨Z3417,(R (R Z6768 u83 83) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z152,Z3661,Z6972,Z152⟩,⟨(R u86 Z1059 86),Z4612,Z7686,(R u86 Z1059 86)⟩,⟨Z1934,(R Z5155 u124 124),Z1934,Z1934⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z5963 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3841,(R Z7158 u108 108),(R u79 Z331 79)⟩,⟨Z1307,Z4807,(R (R (R Z7825 u40 40) u104 104) u108 108),Z1307⟩,⟨Z2241,Z5515,Z2241,Z2241⟩,⟨Z3093,Z6312,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R Z4076 u76 76),(R Z7291 u82 82),(R u79 Z551 79)⟩,⟨Z1490,(R Z4916 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z5648 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R (R Z6652 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4378,(R Z7442 u94 94),(R u79 Z746 79)⟩,⟨Z1789,(R Z5028 u76 76),Z1789,Z1789⟩,⟨(R u49 Z2706 49),Z5758,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z6819,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z6856 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4470,(R Z7587 u94 94),(R u15 Z768 15)⟩,⟨Z1828,(R Z5055 u76 76),Z1828,Z1828⟩,⟨(R Z2775 u22 22),Z5792,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R (R (R Z7017 u40 40) u104 104) u108 108),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4698,(R (R Z7718 u94 94) u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2015,(R Z5185 u124 124),Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6120,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3877,(R Z7217 u82 82),(R Z401 u104 104)⟩,⟨(R Z1388 u83 83),Z4838,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R Z2342 u110 110),Z5539,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3165 127),(R (R Z6468 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4118 u76 76),(R (R (R Z7336 u40 40) u83 83) u104 104),(R u15 Z630 15)⟩,⟨(R Z1525 u22 22),(R Z4970 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2547 49),Z5686,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z6721,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z6882,(R u1 Z41 1)⟩,⟨(R u20 Z879 20),Z4521,(R Z7640 u94 94),(R u20 Z879 20)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5113 u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u86 Z2798 86),Z5823,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3756,(R Z7055 u83 83),(R Z268 u22 22)⟩,⟨Z1267,(R Z4739 u76 76),(R (R (R Z7749 u40 40) u104 104) u108 108),Z1267⟩,⟨(R u106 Z2115 106),Z5445,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2998,(R (R Z6192 u82 82) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u65 Z452 65)⟩,⟨(R u20 Z1405 20),Z4870,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2370 u42 42),(R Z5564 u124 124),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3214,Z6564,Z3214,Z3214⟩⟩,⟨⟨Z690,Z4170,(R (R Z7358 u83 83) u110 110),Z690⟩,⟨(R u88 Z1649 88),(R Z4991 u76 76),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2607 49),Z5720,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3376,(R Z6752 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z6919 u83 83),(R u1 Z104 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4547 u124 124),(R (R (R Z7668 u40 40) u104 104) u108 108),(R (R u20 Z996 20) u24 24)⟩,⟨Z1917,Z5140,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R Z5862 u124 124),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z293 86),Z3813,(R (R Z7130 u40 40) u104 104),(R u86 Z293 86)⟩,⟨Z1295,Z4759,(R (R (R Z7798 u40 40) u104 104) u108 108),Z1295⟩,⟨Z2199,(R Z5486 u124 124),Z2199,Z2199⟩,⟨(R u127 Z3057 127),(R Z6244 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4042 u124 124),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u106 Z504 106)⟩,⟨Z1447,(R Z4901 u124 124),Z1447,Z1447⟩,⟨(R Z2478 u40 40),Z5589,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4338,(R (R Z7394 u83 83) u110 110),(R u15 Z726 15)⟩,⟨(R Z1737 u42 42),(R Z5015 u76 76),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u20 Z2666 20),Z5743,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3433,(R Z6776 u83 83),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3668,(R Z6978 u110 110),(R u20 Z160 20)⟩,⟨(R u86 Z1112 86),Z4630,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u86 Z1112 86)⟩,⟨Z1944,Z5160,Z1944,Z1944⟩,⟨(R u88 Z2898 88),(R (R Z6003 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,(R (R Z7175 u82 82) u83 83),(R u79 Z343 79)⟩,⟨Z1317,(R Z4811 u124 124),(R (R (R Z7829 u40 40) u104 104) u110 110),Z1317⟩,⟨Z2250,(R Z5519 u124 124),Z2250,Z2250⟩,⟨Z3097,Z6328,Z3097,Z3097⟩⟩,⟨⟨(R Z562 u76 76),(R Z4080 u76 76),(R Z7297 u83 83),(R Z562 u76 76)⟩,⟨(R Z1495 u94 94),(R Z4920 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),Z5654,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z6668,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4410,(R (R Z7461 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1798,(R Z5033 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2731 113),Z5767,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z6826,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R Z6835 u94 94) u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4422,(R (R Z7479 u108 108) u110 110),(R u79 Z757 79)⟩,⟨Z1810,(R Z5044 u76 76),Z1810,Z1810⟩,⟨(R u113 Z2743 113),Z5778,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3683,(R Z6984 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,Z4646,(R Z7696 u94 94),Z1142⟩,⟨Z1969,Z5166,Z1969,Z1969⟩,⟨(R u49 Z2920 49),Z6028,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3860,(R (R (R Z7183 u82 82) u83 83) u108 108),(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4820,(R (R Z7844 u108 108) u110 110),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2261,Z5527,Z2261,Z2261⟩,⟨(R u63 Z3136 63),Z6416,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z581,(R Z4088 u76 76),(R Z7305 u83 83),Z581⟩,⟨Z1503,(R Z4957 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z5661 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z6684 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,(R (R (R Z6865 u40 40) u104 104) u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4490,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u79 Z793 79)⟩,⟨(R Z1843 u40 40),Z5098,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2781,(R Z5805 u124 124),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7029 u108 108),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4710,(R (R Z7726 u94 94) u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5190 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R (R Z6143 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z3882,(R Z7229 u82 82),(R u1 Z421 1)⟩,⟨Z1394,Z4851,Z1394,Z1394⟩,⟨Z2350,Z5547,Z2350,Z2350⟩,⟨Z3185,(R (R (R Z6507 u40 40) u94 94) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z647 79),Z4142,(R Z7342 u83 83),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4976 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5705 u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,Z6728,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3603,(R (R Z6894 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z972 20),Z4532,(R (R Z7645 u40 40) u104 104),(R u20 Z972 20)⟩,⟨Z1893,(R Z5125 u124 124),Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R Z5833 u124 124),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3762,(R Z7096 u94 94),(R u86 Z276 86)⟩,⟨Z1283,(R Z4745 u76 76),(R Z7754 u108 108),Z1283⟩,⟨(R u106 Z2172 106),(R Z5462 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3011 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z471,Z4005,(R Z7249 u82 82),Z471⟩,⟨Z1410,Z4880,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5576,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3228 u94 94) u110 110),Z6580,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z695,Z4178,(R (R (R Z7370 u40 40) u83 83) u104 104),Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z5726,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,(R (R Z6760 u82 82) u110 110),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z6928 u83 83) u110 110),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z4584 u124 124),Z7676,(R Z1046 u22 22)⟩,⟨Z1923,(R Z5146 u124 124),Z1923,Z1923⟩,⟨Z2860,(R Z5869 u124 124),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R (R Z7145 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1300,(R Z4766 u124 124),Z7815,Z1300⟩,⟨Z2214,Z5503,Z2214,Z2214⟩,⟨Z3075,(R (R (R Z6266 u40 40) u83 83) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z517 15),(R Z4063 u76 76),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u15 Z517 15)⟩,⟨Z1456,(R Z4908 u76 76),Z1456,Z1456⟩,⟨(R u49 Z2509 49),Z5614,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4361 u124 124),Z7425,(R u15 Z734 15)⟩,⟨(R u106 Z1756 106),(R Z5020 u76 76),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z5748 u124 124),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3451,Z6783,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z6840,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4435,(R Z7573 u108 108),(R u15 Z761 15)⟩,⟨Z1817,(R Z5048 u76 76),Z1817,Z1817⟩,⟨Z2753,Z5783,Z2753,Z2753⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3697,(R (R Z6994 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),Z4682,(R Z7710 u94 94),(R Z1154 u24 24)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5170 u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u49 Z2932 49),Z6068,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3864,(R Z7190 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1362,(R Z4824 u124 124),Z1362,Z1362⟩,⟨Z2295,Z5531,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6428,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,(R Z4102 u76 76),(R (R (R Z7325 u40 40) u83 83) u104 104),Z588⟩,⟨Z1510,(R Z4962 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z5671,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z6700 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z6871,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4502,(R (R Z7623 u108 108) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1854,Z5105,Z1854,Z1854⟩,⟨(R u86 Z2789 86),Z5810,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z244,Z3739,(R (R Z7042 u82 82) u94 94),Z244⟩,⟨Z1247,Z4720,(R Z7731 u94 94),Z1247⟩,⟨(R Z2104 u42 42),Z5422,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2978,(R Z6156 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R (R Z7234 u82 82) u110 110),(R u65 Z437 65)⟩,⟨Z1398,Z4856,Z1398,Z1398⟩,⟨Z2357,Z5553,Z2357,Z2357⟩,⟨Z3197,Z6536,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4153,(R (R (R Z7348 u83 83) u94 94) u108 108),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4982 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z5711,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3335,Z6738,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R Z6907 u82 82),(R u65 Z68 65)⟩,⟨(R u20 Z979 20),Z4539,Z7649,(R u20 Z979 20)⟩,⟨Z1899,Z5130,Z1899,Z1899⟩,⟨(R u63 Z2824 63),Z5853,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3767,(R Z7107 u94 94),(R u86 Z285 86)⟩,⟨Z1288,(R (R Z4749 u76 76) u124 124),Z7766,Z1288⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z5471 u124 124),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3023 63),(R (R Z6216 u82 82) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4012,(R Z7254 u82 82),(R Z484 u42 42)⟩,⟨(R u20 Z1414 20),(R Z4892 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z6600,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,Z4314,(R (R (R (R Z7379 u40 40) u83 83) u104 104) u110 110),Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z5730 u124 124),Z2647,Z2647⟩,⟨Z3412,(R Z6764 u83 83),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z6935 u94 94),Z146⟩,⟨(R u86 Z1053 86),Z4606,(R Z7683 u110 110),(R u86 Z1053 86)⟩,⟨Z1931,Z5152,Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z5910 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3830,(R (R Z7155 u40 40) u104 104),(R u15 Z317 15)⟩,⟨Z1304,Z4803,(R (R Z7820 u40 40) u104 104),Z1304⟩,⟨(R Z2237 u108 108),(R Z5508 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z6288 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z529 15),(R Z4070 u76 76),(R (R Z7287 u82 82) u110 110),(R u15 Z529 15)⟩,⟨Z1470,(R Z4912 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z5623 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R Z6647 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4366,(R Z7434 u94 94),(R u79 Z742 79)⟩,⟨Z1786,(R Z5025 u76 76),Z1786,Z1786⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z5752 u124 124),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3458,(R (R Z6811 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z6845,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4462 u124 124),(R (R Z7584 u94 94) u110 110),(R u15 Z765 15)⟩,⟨Z1822,(R (R Z5052 u76 76) u124 124),Z1822,Z1822⟩,⟨Z2765,Z5787,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z201 1),Z3704,Z7000,(R u1 Z201 1)⟩,⟨(R Z1181 u83 83),Z4692,(R (R (R Z7715 u40 40) u94 94) u104 104),(R Z1181 u83 83)⟩,⟨(R Z2001 u40 40),Z5180,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),Z6100,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3874,(R Z7199 u82 82),(R u88 Z391 88)⟩,⟨Z1370,Z4834,Z1370,Z1370⟩,⟨Z2338,Z5536,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R Z6450 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4110 u76 76),(R Z7331 u83 83),Z618⟩,⟨Z1519,(R Z4966 u76 76),Z1519,Z1519⟩,⟨(R u49 Z2544 49),Z5677,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z6714 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z6877 u108 108),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4516,(R Z7637 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1867 u104 104),Z5110,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u86 Z2795 86),(R Z5814 u124 124),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z258,Z3746,(R (R Z7049 u82 82) u110 110),Z258⟩,⟨Z1262,(R Z4736 u76 76),Z7745,Z1262⟩,⟨(R u106 Z2110 106),(R Z5429 u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2990 u42 42),(R Z6176 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3973 u76 76),(R (R Z7238 u82 82) u94 94),(R u65 Z447 65)⟩,⟨(R u20 Z1402 20),Z4865,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2364,(R Z5557 u124 124),Z2364,Z2364⟩,⟨Z3201,(R Z6551 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4158,(R (R Z7352 u83 83) u94 94),Z671⟩,⟨Z1629,(R Z4988 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2595 49),Z5716,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R (R Z6748 u82 82) u83 83),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R Z6914 u82 82),(R u1 Z91 1)⟩,⟨(R u20 Z986 20),Z4544,(R (R Z7660 u40 40) u104 104),(R u20 Z986 20)⟩,⟨Z1906,Z5137,Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R Z5858 u124 124),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3774,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u86 Z290 86)⟩,⟨Z1292,Z4756,(R (R (R Z7778 u40 40) u104 104) u110 110),Z1292⟩,⟨Z2191,(R Z5479 u124 124),Z2191,Z2191⟩,⟨(R u63 Z3036 63),(R Z6228 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4030,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u106 Z495 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z4897,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2475 u40 40),(R Z5584 u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3245 63),(R Z6616 u110 110),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4328,(R (R Z7389 u83 83) u108 108),(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1734 u42 42),(R (R Z5010 u76 76) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u20 Z2660 20),Z5740,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3418,(R (R (R Z6772 u40 40) u83 83) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3663,Z6973,(R u20 Z153 20)⟩,⟨Z1075,(R Z4614 u124 124),Z7687,Z1075⟩,⟨Z1941,Z5156,Z1941,Z1941⟩,⟨Z2886,Z5982,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z335 79),Z3842,(R (R Z7163 u108 108) u110 110),(R u79 Z335 79)⟩,⟨Z1308,Z4808,(R (R (R Z7826 u40 40) u104 104) u108 108),Z1308⟩,⟨Z2247,Z5516,Z2247,Z2247⟩,⟨Z3094,Z6316,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),(R Z4077 u76 76),(R Z7292 u82 82),(R u79 Z555 79)⟩,⟨Z1491,(R Z4917 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z5650 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z6655 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4388,(R (R Z7446 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1791,(R Z5030 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R Z5759 u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R (R Z6822 u40 40) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z6860,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4472,(R (R Z7590 u40 40) u104 104),(R u79 Z786 79)⟩,⟨Z1832,(R (R Z5056 u76 76) u124 124),Z1832,Z1832⟩,⟨(R Z2776 u22 22),(R Z5794 u124 124),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R (R (R Z7018 u40 40) u104 104) u110 110),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),(R Z4702 u124 124),(R Z7720 u94 94),(R u88 Z1216 88)⟩,⟨Z2016,Z5186,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z6128 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3878,(R (R (R Z7220 u40 40) u82 82) u104 104),Z406⟩,⟨(R Z1389 u83 83),Z4840,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R Z2343 u110 110),(R Z5540 u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6474 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4130,(R (R Z7338 u83 83) u108 108),(R u15 Z632 15)⟩,⟨(R Z1526 u22 22),(R Z4971 u76 76),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2548 49),Z5694,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z6884 u82 82),(R u1 Z42 1)⟩,⟨(R Z889 u22 22),Z4522,(R Z7641 u94 94),(R Z889 u22 22)⟩,⟨Z1871,Z5114,Z1871,Z1871⟩,⟨(R u86 Z2799 86),Z5824,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z269,Z3758,(R Z7058 u83 83),Z269⟩,⟨Z1268,(R Z4740 u76 76),(R (R (R Z7750 u40 40) u104 104) u110 110),Z1268⟩,⟨(R u106 Z2116 106),Z5450,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3001 106),(R Z6196 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z455,Z3990,(R (R (R Z7244 u82 82) u94 94) u110 110),Z455⟩,⟨Z1406,Z4871,Z1406,Z1406⟩,⟨(R Z2371 u42 42),Z5572,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3224 u110 110),Z6568,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z691,Z4172,(R Z7359 u83 83),Z691⟩,⟨(R u88 Z1650 88),(R Z4993 u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z5721,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R (R Z6753 u82 82) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z113,Z3637,(R Z6920 u83 83),Z113⟩,⟨Z1023,(R Z4548 u124 124),(R (R (R Z7669 u40 40) u104 104) u110 110),Z1023⟩,⟨Z1918,Z5142,Z1918,Z1918⟩,⟨(R u127 Z2850 127),(R Z5864 u124 124),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z295,Z3814,(R Z7133 u110 110),Z295⟩,⟨Z1296,Z4762,(R (R (R Z7799 u40 40) u104 104) u110 110),Z1296⟩,⟨Z2204,Z5495,Z2204,Z2204⟩,⟨(R u127 Z3061 127),(R (R Z6252 u83 83) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4046,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u106 Z505 106)⟩,⟨Z1452,Z4902,Z1452,Z1452⟩,⟨(R Z2479 u40 40),Z5593,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4346,(R Z7395 u83 83),(R u15 Z727 15)⟩,⟨(R u106 Z1749 106),(R Z5016 u76 76),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u20 Z2667 20),Z5744,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3434,(R Z6777 u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3670,Z6979,(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4634,(R (R Z7692 u94 94) u108 108),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1950 u40 40),Z5161,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u88 Z2900 88),(R (R Z6004 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R (R Z7176 u82 82) u83 83),(R u79 Z344 79)⟩,⟨Z1318,Z4812,(R (R Z7830 u40 40) u104 104),Z1318⟩,⟨Z2251,Z5521,Z2251,Z2251⟩,⟨Z3124,(R Z6336 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z567,(R Z4084 u76 76),(R Z7299 u83 83),Z567⟩,⟨(R Z1496 u94 94),(R Z4952 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z5655,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z6672,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4414 u124 124),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u79 Z751 79)⟩,⟨Z1799,(R (R Z5034 u76 76) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2732 113),Z5774,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,Z6827,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R Z6836 u94 94),(R u1 Z6 1)⟩,⟨Z758,Z4426,(R Z7567 u94 94),Z758⟩,⟨Z1812,(R (R Z5045 u76 76) u124 124),Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z5779,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3684,(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z189 u76 76)⟩,⟨(R Z1150 u24 24),Z4674,(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z1150 u24 24)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5167,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u49 Z2921 49),(R Z6036 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3861,(R (R (R Z7184 u82 82) u83 83) u110 110),(R Z375 u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4821,(R Z7849 u110 110),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2262,Z5528,Z2262,Z2262⟩,⟨(R u63 Z3137 63),Z6420,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z585,(R Z4092 u76 76),(R (R Z7321 u83 83) u94 94),Z585⟩,⟨Z1504,(R Z4958 u76 76),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z5662,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z6686 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,(R (R Z6866 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4494,(R (R Z7615 u40 40) u104 104),(R u79 Z794 79)⟩,⟨(R Z1844 u40 40),(R Z5100 u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u86 Z2783 86),Z5806,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7034,(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4714 u124 124),(R (R Z7727 u94 94) u110 110),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2028 u104 104),Z5191,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,(R (R Z6144 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),Z3883,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u1 Z424 1)⟩,⟨Z1395,Z4853,Z1395,Z1395⟩,⟨Z2351,Z5548,Z2351,Z2351⟩,⟨Z3194,(R Z6512 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4146,(R (R Z7343 u83 83) u94 94),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4977 u76 76) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z5706,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,Z6729,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z6901 u82 82) u83 83),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),Z4534,Z7646,(R u20 Z973 20)⟩,⟨Z1894,Z5127,Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z5834,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z277,Z3763,(R (R Z7100 u40 40) u104 104),Z277⟩,⟨Z1285,(R Z4746 u76 76),(R (R Z7759 u108 108) u110 110),Z1285⟩,⟨(R u106 Z2182 106),Z5464,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3013 u124 124),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z481 u42 42),Z4006,(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z481 u42 42)⟩,⟨(R u20 Z1411 20),Z4889,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5577,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6584 u108 108),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z696,(R Z4182 u124 124),(R (R Z7373 u83 83) u110 110),Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z5727,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R Z6761 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z6929 u83 83),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),Z4586,(R Z7679 u108 108),(R Z1048 u22 22)⟩,⟨Z1924,Z5147,Z1924,Z1924⟩,⟨Z2870,Z5870,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R Z7147 u108 108),(R u15 Z309 15)⟩,⟨Z1301,Z4767,Z7817,Z1301⟩,⟨Z2229,(R Z5504 u124 124),Z2229,Z2229⟩,⟨Z3084,(R (R (R Z6268 u40 40) u83 83) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z518 15),(R Z4064 u76 76),(R (R (R Z7283 u82 82) u108 108) u110 110),(R u15 Z518 15)⟩,⟨Z1464,(R Z4909 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z5615 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4362 u124 124),(R (R Z7427 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1761,(R Z5021 u76 76),Z1761,Z1761⟩,⟨(R Z2696 u84 84),Z5749,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3452,(R (R Z6786 u40 40) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R (R Z6841 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4450,Z7575,(R u15 Z762 15)⟩,⟨Z1818,(R (R Z5049 u76 76) u124 124),Z1818,Z1818⟩,⟨Z2755,(R Z5784 u124 124),Z2755,Z2755⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3699,(R Z6997 u110 110),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R Z4686 u124 124),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u88 Z1158 88)⟩,⟨(R Z1975 u110 110),Z5171,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2935,(R (R Z6075 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3866,(R (R Z7191 u82 82) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1363,Z4825,Z1363,Z1363⟩,⟨Z2300,Z5532,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6436 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z589,(R Z4104 u76 76),(R (R Z7328 u83 83) u110 110),Z589⟩,⟨Z1512,(R Z4963 u76 76),Z1512,Z1512⟩,⟨Z2541,Z5672,Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z6706,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R (R Z6874 u108 108) u110 110),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4506 u124 124),(R Z7633 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1860,Z5106,Z1860,Z1860⟩,⟨(R u86 Z2792 86),Z5811,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z247,Z3741,(R Z7043 u82 82),Z247⟩,⟨Z1248,(R Z4722 u124 124),(R (R Z7734 u40 40) u104 104),Z1248⟩,⟨(R Z2105 u42 42),Z5425,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),Z6159,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3931,(R Z7235 u82 82),(R u65 Z440 65)⟩,⟨(R u20 Z1399 20),(R Z4857 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2358,Z5554,Z2358,Z2358⟩,⟨Z3198,Z6540,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4154,(R (R (R Z7349 u83 83) u94 94) u110 110),(R u79 Z659 79)⟩,⟨Z1606,(R Z4983 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z5713,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3341,(R (R Z6741 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z6909 u82 82),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),Z4540,Z7651,(R u20 Z980 20)⟩,⟨Z1900,Z5134,Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R Z5855 u124 124),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3769,(R (R Z7111 u40 40) u104 104),(R u86 Z287 86)⟩,⟨Z1289,(R Z4750 u76 76),Z7767,Z1289⟩,⟨(R (R u106 Z2186 106) u108 108),Z5473,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6220 u82 82) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4014,(R Z7255 u82 82),(R Z485 u42 42)⟩,⟨Z1421,Z4893,Z1421,Z1421⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5581,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6603 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4318,(R (R (R Z7380 u40 40) u83 83) u104 104),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5007 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z5731,Z2652,Z2652⟩,⟨Z3413,(R Z6766 u83 83),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3656,(R Z6960 u94 94),(R u20 Z147 20)⟩,⟨(R u86 Z1057 86),Z4608,(R Z7684 u110 110),(R u86 Z1057 86)⟩,⟨Z1932,Z5153,Z1932,Z1932⟩,⟨(R (R Z2883 u24 24) u40 40),Z5960,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R (R Z7156 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1305,Z4804,(R (R (R (R Z7823 u40 40) u104 104) u108 108) u110 110),Z1305⟩,⟨(R Z2238 u108 108),Z5510,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3091,(R Z6292 u83 83),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z531 15),(R Z4072 u76 76),(R (R Z7288 u82 82) u110 110),(R u15 Z531 15)⟩,⟨Z1471,(R Z4913 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z5624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R (R Z6648 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4374,(R (R Z7440 u94 94) u110 110),(R u79 Z743 79)⟩,⟨Z1787,(R Z5026 u76 76),Z1787,Z1787⟩,⟨Z2700,Z5756,Z2700,Z2700⟩,⟨Z3460,Z6815,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z6846,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4464 u124 124),(R Z7585 u94 94),(R u15 Z766 15)⟩,⟨Z1826,(R Z5053 u76 76),Z1826,Z1826⟩,⟨Z2767,(R Z5788 u124 124),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z206 1),Z3706,(R (R Z7009 u40 40) u104 104),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4694,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2002 u40 40),Z5183,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6103 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3875,(R Z7215 u82 82),(R u88 Z393 88)⟩,⟨Z1371,Z4835,Z1371,Z1371⟩,⟨Z2339,Z5537,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z6466 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4114 u76 76) u124 124),(R (R Z7332 u83 83) u94 94),(R u15 Z621 15)⟩,⟨(R Z1521 u22 22),(R Z4968 u76 76),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2545 49),(R Z5678 u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),(R Z6715 u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R Z6878 u110 110),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4518,(R (R Z7638 u94 94) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1868 u108 108),Z5111,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2796,Z5815,Z2796,Z2796⟩⟩,⟨⟨Z260,Z3747,(R Z7050 u82 82),Z260⟩,⟨Z1264,(R Z4737 u76 76),Z7747,Z1264⟩,⟨(R u106 Z2112 106),Z5430,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2991 u42 42),(R Z6184 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3974 u76 76),(R (R Z7240 u82 82) u94 94),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),(R Z4866 u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2368,Z5558,Z2368,Z2368⟩,⟨Z3203,(R Z6552 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z688,Z4166,(R (R (R Z7355 u40 40) u83 83) u104 104),Z688⟩,⟨(R Z1630 u24 24),(R (R Z4989 u76 76) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z5717,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z6749 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z6915 u82 82),(R u1 Z92 1)⟩,⟨(R u20 Z990 20),(R Z4545 u124 124),(R Z7663 u110 110),(R u20 Z990 20)⟩,⟨Z1911,Z5138,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z5859,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,Z3792,(R Z7125 u94 94),Z291⟩,⟨Z1293,Z4757,(R (R Z7779 u40 40) u104 104),Z1293⟩,⟨Z2193,Z5482,Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6232 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,Z4034,(R (R Z7268 u82 82) u110 110),Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4899 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R Z2476 u40 40),Z5585,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3247 63),Z6624,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4334,(R (R Z7392 u83 83) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1735,(R Z5011 u76 76),Z1735,Z1735⟩,⟨Z2664,(R Z5741 u124 124),Z2664,Z2664⟩,⟨Z3420,(R (R Z6774 u83 83) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3665,(R (R Z6975 u40 40) u104 104),(R u20 Z158 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4618,(R Z7688 u94 94),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1942,Z5157,Z1942,Z1942⟩,⟨(R u88 Z2889 88),Z5991,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3845,(R Z7168 u110 110),(R u79 Z340 79)⟩,⟨Z1310,Z4809,(R (R (R Z7827 u40 40) u104 104) u110 110),Z1310⟩,⟨Z2248,Z5517,Z2248,Z2248⟩,⟨Z3095,Z6320,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z556 79),(R Z4078 u76 76),(R Z7294 u83 83),(R u79 Z556 79)⟩,⟨Z1492,(R Z4918 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z5652 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z6660 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4402,(R Z7449 u110 110),(R u79 Z748 79)⟩,⟨Z1796,(R Z5031 u76 76),Z1796,Z1796⟩,⟨(R u49 Z2719 49),Z5760,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z6824 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z6861,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4478,Z7594,(R u79 Z787 79)⟩,⟨Z1833,Z5093,Z1833,Z1833⟩,⟨(R Z2777 u22 22),Z5802,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R (R Z7019 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),(R Z4704 u124 124),(R (R (R Z7723 u94 94) u108 108) u110 110),(R u88 Z1217 88)⟩,⟨Z2022,Z5187,Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z6132,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R Z7226 u82 82),(R u1 Z414 1)⟩,⟨Z1390,Z4848,Z1390,Z1390⟩,⟨(R Z2344 u110 110),Z5541,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,Z6482,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4134,(R (R Z7339 u83 83) u110 110),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4973 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z5698,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R (R Z6724 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R Z6885 u83 83),(R u1 Z43 1)⟩,⟨(R u20 Z922 20),Z4523,(R Z7642 u94 94),(R u20 Z922 20)⟩,⟨Z1873,Z5116,Z1873,Z1873⟩,⟨Z2800,(R Z5826 u124 124),Z2800,Z2800⟩⟩,⟨⟨(R Z270 u22 22),Z3759,(R (R (R Z7061 u40 40) u83 83) u104 104),(R Z270 u22 22)⟩,⟨Z1273,(R Z4741 u76 76),(R (R Z7751 u40 40) u104 104),Z1273⟩,⟨Z2135,Z5454,Z2135,Z2135⟩,⟨(R u106 Z3008 106),(R Z6200 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z459,Z3994,(R (R Z7245 u82 82) u94 94),Z459⟩,⟨Z1407,Z4872,Z1407,Z1407⟩,⟨(R Z2374 u42 42),Z5573,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3225 u94 94),Z6572,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z692,Z4174,(R Z7360 u83 83),Z692⟩,⟨(R Z1655 u94 94),(R Z4996 u76 76),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2619,Z5722,Z2619,Z2619⟩,⟨Z3380,(R Z6754 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z6921 u83 83) u94 94),(R u65 Z115 65)⟩,⟨Z1037,Z4550,(R (R Z7670 u40 40) u104 104),Z1037⟩,⟨Z1919,Z5143,Z1919,Z1919⟩,⟨(R u127 Z2852 127),Z5865,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3816,Z7134,Z300⟩,⟨Z1297,Z4763,(R (R Z7800 u40 40) u104 104),Z1297⟩,⟨Z2209,(R Z5497 u124 124),Z2209,Z2209⟩,⟨(R u127 Z3062 127),(R Z6256 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4050 u76 76),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R Z506 u76 76)⟩,⟨Z1453,(R Z4903 u124 124),Z1453,Z1453⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z5599,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3251 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4350,(R Z7396 u83 83),(R u15 Z728 15)⟩,⟨Z1751,(R Z5017 u76 76),Z1751,Z1751⟩,⟨Z2679,(R Z5745 u124 124),Z2679,Z2679⟩,⟨Z3436,(R Z6778 u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z163,Z3677,Z6980,Z163⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4636,(R (R Z7693 u94 94) u110 110),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1956,Z5162,Z1956,Z1956⟩,⟨(R u88 Z2903 88),Z6008,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R (R (R Z7177 u82 82) u83 83) u94 94),(R u79 Z346 79)⟩,⟨Z1324,Z4815,(R (R Z7831 u40 40) u104 104),Z1324⟩,⟨Z2252,Z5522,Z2252,Z2252⟩,⟨(R u63 Z3125 63),Z6348,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z569,(R Z4085 u76 76),(R (R (R Z7300 u40 40) u83 83) u104 104),Z569⟩,⟨(R Z1497 u94 94),(R Z4953 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),Z5657,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R (R Z6676 u108 108) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4416 u124 124),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u79 Z752 79)⟩,⟨Z1800,(R Z5035 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2733 113),Z5775,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R Z6829 u94 94),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37874 ok37874)
