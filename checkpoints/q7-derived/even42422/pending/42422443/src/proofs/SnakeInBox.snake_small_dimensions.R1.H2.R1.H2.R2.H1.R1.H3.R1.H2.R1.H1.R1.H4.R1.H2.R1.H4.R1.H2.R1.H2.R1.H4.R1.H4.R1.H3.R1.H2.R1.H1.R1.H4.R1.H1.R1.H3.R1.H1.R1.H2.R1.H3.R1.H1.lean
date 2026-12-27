import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 7453286336677250744356) (lf 57349)) (node (lf 990879889489084564) (lf 8265105198911463276568) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389107757) (lf 1004392886252634124) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 1044950569250971730) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098481635332) (lf 3473755) (lf 909818391442309158) (lf 9740061028098481635332)) (node (lf 100616656707719) (lf 8265123222106065813544) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480645) (lf 1099000914557960212) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 765686707470549000) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892706443) (lf 819749701120606252) (lf 909828284765143096) (lf 13892706443)) (node (lf 33538124898317) (lf 8855446061760190873654) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 990896932791222314) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 765688909715030028) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 8855211853688846254096) (lf 8117477227315245695044) (lf 12282159239)) (node (lf 7852236837) (lf 9150593984532266614870) (lf 7852236837) (lf 7852236837)) (node (lf 6241820701) (lf 134153237332028) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975708) (lf 7231925398996240449556) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335435) (lf 3359023) (lf 1044925280483246116) (lf 1335435)) (node (lf 1564833) (lf 9297933718055750565916) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 1004413776973873164) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 127558314983528) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342585993) (lf 3228009) (lf 93463857561642) (lf 11342585993)) (node (lf 31338833174537) (lf 131952938975276) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285802430476) (lf 1004413778584485924) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194641) (lf 74772159889416) (lf 7584194641) (lf 7584194641))) (node (node (lf 79724123619464) (lf 12483584058) (lf 9002902921859335503928) (lf 79724123619464)) (node (lf 11611226252) (lf 138552290541646) (lf 11611226252) (lf 11611226252)) (node (lf 14430036119) (lf 909832140035276850) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 1044912086343712780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893333) (lf 927820693713305616) (lf 9003056050843736145988) (lf 10268893333)) (node (lf 135802102669479) (lf 120959097626716) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1044957722250641476) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 891794094777925652) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 945846087204864036) (lf 9463472261)) (node (lf 2214797329) (lf 8855401011470265925660) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 1004392886789505044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 9002641686692668473352) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476885643) (lf 3473785) (lf 9002839868166017318962) (lf 11476885643)) (node (lf 101716168335497) (lf 837769590141796398) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 1004396186532397094) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 1044909887320621064) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 16107724912) (lf 1044936275868319800) (lf 12013756563)) (node (lf 1369155862459154472) (lf 136354475212896) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 67626072629275) (lf 1004410481391730744) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018089) (lf 945832893065330700) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 8855446040869469945872) (lf 990902975944425546) (lf 6107144219)) (node (lf 8120639529) (lf 1004403881100640264) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 108864469827654) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 891794097328144404) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 828753594928267302) (lf 9597689991)) (node (lf 1400995) (lf 117659019165736) (lf 1400995) (lf 1400995)) (node (lf 7181393995) (lf 1004411578487455764) (lf 7181393995) (lf 7181393995)) (node (lf 16712016041) (lf 7231862342004387381256) (lf 16712016041) (lf 16712016041))) (node (node (lf 95118293049477) (lf 123156241842243) (lf 8560199075189475590194) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 16912449582) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 1004423674323501094) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329300565) (lf 666609717912698892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 85772108734610) (lf 8855121781696298680336) (lf 111057922768956) (lf 85772108734610)) (node (lf 3825623077) (lf 9150666037728258162766) (lf 3825623077) (lf 3825623077)) (node (lf 6510321755) (lf 1099000916973879352) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 8117306064141126238228) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 819738700702728216) (lf 1098999263142969436) (lf 51129237020685)) (node (lf 67623924949019) (lf 1004418174752014344) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925283) (lf 111057922941002) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9003001981259928535060) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 9002812838871671652388) (lf 155655)) (node (lf 270363) (lf 8265123213309972791320) (lf 270363) (lf 270363)) (node (lf 516155) (lf 1004400582834143244) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 1098993770618060882) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3408225) (lf 8560280133385698639910) (lf 92918464454791)) (node (lf 1035927981128999074) (lf 9298239969427482083368) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7315480589) (lf 1004400584444756004) (lf 7315480589) (lf 7315480589)) (node (lf 7584210991) (lf 801715505831755784) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 927836092177694764) (lf 1044936275599523896) (lf 1140973581)) (node (lf 3020201997) (lf 119859250413626) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 122606955888682) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 801717706734059532) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 963849490866225168) (lf 945863679390908484) (lf 1253401)) (node (lf 11363716799950966112276) (lf 9298167939321234718810) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709890977949) (lf 1004411581708681284) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105000128732) (lf 801722104780570644) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 882795692287361060) (lf 7158066364012550996100)) (node (lf 1564827) (lf 113260167282716) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 990868890211549196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 134153237332076) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3244397) (lf 882798990822244394) (lf 2885787659)) (node (lf 2751766537) (lf 8855364991469339918380) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929432590) (lf 945860936114782244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 7453367386077380771848) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 13825761358) (lf 9002920936257845018680) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 16107044948) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843415) (lf 990896933328093234) (lf 1843415) (lf 1843415)) (node (lf 136905775554793) (lf 882782498147827724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88520954912905) (lf 8855364976076177129488) (lf 108858899562566) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 666607518017028104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 1098986074036666436) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 1044916484390223892) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1098968476817162276) (lf 10000375941)) (node (lf 10805813393) (lf 9298167905236374257692) (lf 10805813393) (lf 10805813393)) (node (lf 1908935) (lf 860285395295158292) (lf 1908935) (lf 1908935)) (node (lf 16712016103) (lf 6789068426640514777096) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3219847) (lf 990889780730888242) (lf 1155085)) (node (lf 128105521160357) (lf 12482723886) (lf 128105521160357) (lf 128105521160357)) (node (lf 7584096337) (lf 105014501015590) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 8560280116893024223240) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 113255335444515) (lf 909834881834975292) (lf 1220629)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439179) (lf 1004413779926663224) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 1098955282677628940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 9298239956233342550032) (lf 1044950569250865232) (lf 10537361555)) (node (lf 136901614297257) (lf 882810539452432392) (lf 136901614297257) (lf 136901614297257)) (node (lf 106994141370981130044981282) (lf 1098987168514957382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 8117477200926966628372) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 828753598149492774) (lf 11208351879)) (node (lf 95119098552453) (lf 136350717116456) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314800843) (lf 105013293219860) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 738665112927502344) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907479523466) (lf 13087408144) (lf 990889780731052082) (lf 774704907479523466)) (node (lf 129205167022219) (lf 1080983764853276718) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092909203) (lf 122606687453222) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 7231862344203410636812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 7248412732) (lf 1237015)) (node (lf 4094058517) (lf 1117010363385823316) (lf 4094058517) (lf 4094058517)) (node (lf 68725718605909) (lf 108864469516348) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 747678906030800916) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 123155503644696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 1044909887320743944) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 122609640030288) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 6789149506826970382372) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8117396144929766834212) (lf 1204357)) (node (lf 516123) (lf 756690504942682140) (lf 516123) (lf 516123)) (node (lf 1564855) (lf 122604942229516) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 1044957723861254236) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342520455) (lf 3514795) (lf 801734199408476202) (lf 11342520455)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 7315628113) (lf 122606552842276) (lf 7315628113) (lf 7315628113)) (node (lf 16175194319) (lf 828737102253850632) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 1135001675037114412) (lf 7453367412465659838520) (lf 5435957261)) (node (lf 7315234829) (lf 138550948364346) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 1004403883919212594) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7453313345080875483148) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 113259361976336) (lf 1098986069003206724) (lf 84626873552489231146975240)) (node (lf 31339772796967) (lf 122606552866852) (lf 31339772796967) (lf 31339772796967)) (node (lf 123160135155868) (lf 107758515519556) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056863) (lf 7305739396888977145876) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 882795694166409252) (lf 2483101701)) (node (lf 1826967) (lf 136349911810076) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 1044957718492545036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 6051162634893771505672) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3482023) (lf 9002920928561263624234) (lf 5033385995)) (node (lf 57727112224777) (lf 1135001672419541036) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 1044940127917113380) (lf 131405532684431) (lf 131405532684431)) (node (lf 17181843688) (lf 8560172030501967134728) (lf 17181843688) (lf 17181843688))) (node (node (lf 5570256915) (lf 14362894422) (lf 101162318168120) (lf 5570256915)) (node (lf 3154452497) (lf 123159664394326) (lf 3154452497) (lf 3154452497)) (node (lf 16711868569) (lf 105015306715186) (lf 16711868569) (lf 16711868569)) (node (lf 136905775456441) (lf 9002893890470824935436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876937) (lf 1080943082922999824) (lf 945866977925791818) (lf 10268876937)) (node (lf 1515577) (lf 1004392885984198664) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 1004413780866187334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 7453367392674450538516) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 9003001990056021557284) (lf 13221666949)) (node (lf 15100813457) (lf 8855211866882985787432) (lf 15100813457) (lf 15100813457)) (node (lf 1613961) (lf 828743701672427540) (lf 1613961) (lf 1613961)) (node (lf 16175145189) (lf 7748299118475156291592) (lf 16175145189) (lf 16175145189))) (node (node (lf 3020136461) (lf 3441021) (lf 882803388868755506) (lf 3020136461)) (node (lf 1044936279962468516) (lf 1135009369000722478) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12396716473473078771728) (lf 1004410480183771174) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 9003056017858387312648) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 1008923975214694486) (lf 1044942872669356092) (lf 46731190542357)) (node (lf 133602945163411) (lf 1080977167783460942) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 945860937456959544) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 9003056020057410568204) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627475) (lf 8855139800492854706200) (lf 127550597431376) (lf 12550627475)) (node (lf 136351858475176) (lf 891787499385962504) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876163) (lf 945866978798223434) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 990873288056635412) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 1044926379994873894) (lf 13356032135)) (node (lf 1026915284316102818) (lf 8855364989270316662824) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1053955576127045770) (lf 1004418175557320724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 747672308961034248) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 1008895936929988632) (lf 9002956961756329164850) (lf 3154255887)) (node (lf 8633913990596238000266) (lf 113261912113206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089988771729391762) (lf 860288695306485802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136355885498596) (lf 9002749775282748817420) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5838675991) (lf 7600815242275805528080) (lf 120953527566396) (lf 5838675991)) (node (lf 7852154901) (lf 1080987063388209236) (lf 7852154901) (lf 7852154901)) (node (lf 68725718605853) (lf 14965932092) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 747678909252026388) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 927825091759816728) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 1098983321566609416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 127556167467088) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 747687705345048612) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 882795691481989156) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 9297915703657241051164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 891817738975625228) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1098999268176199772) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001325701) (lf 3309923) (lf 7453313361573549899818) (lf 92919001325701)) (node (lf 57727112241189) (lf 11543412780) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241689613) (lf 891817740586237988) (lf 6241689613) (lf 6241689613)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 123156241842222) (lf 8560172056890246201400) (lf 79724190736521)) (node (lf 95119232770189) (lf 117661569302606) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134471) (lf 882803389875388466) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 9002839847275296391180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598984) (lf 123154966773776) (lf 8560280149878373056580) (lf 10330428900450345598984)) (node (lf 93696104730989123407757334) (lf 12818571324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 990899676537126980) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 8560117993903508357140) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3244349) (lf 909817290051633188) (lf 4630618117)) (node (lf 1318945) (lf 1080949679992766492) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 1098983321835044876) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 630578719991365640) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476770955) (lf 3375481) (lf 1044928579286925354) (lf 11476770955)) (node (lf 57728185999369) (lf 9298167914032467279916) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998018190) (lf 122606553235492) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 909801898767892488) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 15033983072) (lf 9002956965054864048184) (lf 12013707411)) (node (lf 7583670313) (lf 123159932829786) (lf 7583670313) (lf 7583670313)) (node (lf 136354475983000) (lf 105015708975160) (lf 136354475983000) (lf 136354475983000)) (node (lf 141303956283577) (lf 8117477196528920117260) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416393353) (lf 9150548910053085855760) (lf 1098989367538090058) (lf 12416393353)) (node (lf 31339772715033) (lf 765686709819359240) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304993) (lf 1004418178912763974) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 8560172037099036901396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 765703200144965670) (lf 1543577607)) (node (lf 352291) (lf 100066832859176) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 882810540257738772) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 6125057697579801018376) (lf 15638241449) (lf 15638241449))) (node (node (lf 95118293049483) (lf 3383707) (lf 891810588123512882) (lf 95118293049483)) (node (lf 1044936279962452104) (lf 14630469678) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 63228026216531) (lf 91265841102886) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 7231790286609372577804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321931657363) (lf 5756068777307456864272) (lf 1044943972181000252) (lf 86321931657363)) (node (lf 1089971177395601554) (lf 9298122896727891165262) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 1044940129259290680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 738671706776043540) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 94568200896536) (lf 9003002015344788996178) (lf 14698373275)) (node (lf 136351858360472) (lf 105012487913480) (lf 136351858360472) (lf 136351858360472)) (node (lf 1892547) (lf 1044946177043005514) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 8117513229723985657876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 8560172046994641551398) (lf 13745036271621)) (node (lf 1368103) (lf 1134999473396285480) (lf 1368103) (lf 1368103)) (node (lf 6241787979) (lf 105013293449236) (lf 6241787979) (lf 6241787979)) (node (lf 7584194667) (lf 8117315064743311228936) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301985295) (lf 13087604776) (lf 9003056040948131495986) (lf 5301985295)) (node (lf 4094009387) (lf 136351656640566) (lf 4094009387) (lf 4094009387)) (node (lf 64327672045651) (lf 882798991828877354) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147495) (lf 8560036924712169029644) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 9297915697060171284496) (lf 891820483728162884) (lf 12282175639)) (node (lf 3825508373) (lf 8265123247394833252438) (lf 3825508373) (lf 3825508373)) (node (lf 8389402717) (lf 127556167467068) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 765693305882492948) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 963853888913047576) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 666609717040283660) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 134153237332048) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 9002776810074652622884) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 801730898994544676) (lf 90117)) (node (lf 990879889489084556) (lf 8855401009271242670104) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389107741) (lf 1004393985764278284) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 1044957723190165586) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740061028098951421958) (lf 3490139) (lf 1044926379995037734) (lf 9740061028098951421958)) (node (lf 127005875314855) (lf 9298140890235679752232) (lf 127005875314855) (lf 127005875314855)) (node (lf 5033730061) (lf 1004393987374891044) (lf 5033730061) (lf 5033730061)) (node (lf 110016824881924623630630956) (lf 765686708812726280) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706439) (lf 837764099630121004) (lf 101160438956088) (lf 13892706439)) (node (lf 59927477723179) (lf 113262180548666) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045637) (lf 1004423674591936554) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 9002776796880513089548) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 9150359758868735950864) (lf 8560199085085080240196) (lf 14429642887)) (node (lf 7852236821) (lf 9298167937122211463254) (lf 7852236821) (lf 7852236821)) (node (lf 68725718556701) (lf 134155384815676) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468946164) (lf 801722102901522452) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1597579) (lf 3178801) (lf 90167201726500) (lf 1597579)) (node (lf 1826977) (lf 10469359644) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 76972189941772) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1099005865245966440) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342651529) (lf 3309929) (lf 1044928579018129450) (lf 11342651529)) (node (lf 57728185999399) (lf 136350985551916) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 105014366961700) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 1044909887320457224) (lf 7584161873) (lf 7584161873))) (node (node (lf 87970662170764) (lf 13087752250) (lf 909828285167910968) (lf 87970662170764)) (node (lf 95119165653132) (lf 14362001492) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804116164807) (lf 97862910869554) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 76973062193164) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715094462601) (lf 7896134284241535614992) (lf 1098986069003436100) (lf 101715094462601)) (node (lf 100617327796375) (lf 12818677855) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 107764958199876) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 909808493555843092) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 990882084149657636) (lf 10000343173)) (node (lf 6509830169) (lf 9150548916650155622428) (lf 6509830169) (lf 6509830169)) (node (lf 1630405) (lf 860278798225293332) (lf 1630405) (lf 1630405)) (node (lf 136905372803303) (lf 6051198663690790535176) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3506553) (lf 882803388063383602) (lf 13624369291)) (node (lf 128105521160359) (lf 12214255662) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192783) (lf 860285396503117862) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 74774039101448) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 16644595832) (lf 9003056044246666379320) (lf 14161240211)) (node (lf 11216124825265393434640) (lf 138553498501216) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 104575551798932480008470554) (lf 891817741928415288) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185273) (lf 990868890010124300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107127819) (lf 9150593946049359642640) (lf 1044946171472969802) (lf 6107127819)) (node (lf 8120639513) (lf 105012487749640) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 108858899685446) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 1466531) (lf 119858042454056) (lf 1466531) (lf 1466531)) (node (lf 6107521035) (lf 909832138022010900) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052579048063144) (lf 738665111048454152) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6346382602072256233604) (lf 9663963152) (lf 909824988512075826) (lf 6346382602072256233604)) (node (lf 90068884532266470469812234) (lf 136347495596078) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 1044926379995160614) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 9002677717688710758412) (lf 8389566549) (lf 8389566549))) (node (node (lf 83572884127876) (lf 85771570872336) (lf 115454224498748) (lf 83572884127876)) (node (lf 3825623061) (lf 981902372551442516) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057755) (lf 107764957872188) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 8560027921910960783380) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 102264782405656) (lf 1099005860212736104) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 990896930509520904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 122609103372362) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1044916484659019796) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 828752495416639524) (lf 77978150488493595035746308)) (node (lf 270359) (lf 8855419023669752184856) (lf 270359) (lf 270359)) (node (lf 516151) (lf 860288693293219852) (lf 516151) (lf 516151)) (node (lf 1099005867796758692) (lf 1099000918718709842) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9731907719) (lf 3440993) (lf 1044926380263669798) (lf 9731907719)) (node (lf 1035920284480454790) (lf 819749693805674540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6241787973) (lf 860288694903832612) (lf 6241787973) (lf 6241787973)) (node (lf 7449731119) (lf 8560090965708674318344) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 981879287706239020) (lf 101162318004280) (lf 1140973577)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879364) (lf 1098983323848310826) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 9002812825677532119052) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 100065222246416) (lf 990899676335702084) (lf 13745439023113)) (node (lf 11363716797751540088852) (lf 9150666047623862812768) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 139103053766813) (lf 909834889686761540) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468896988) (lf 9002812830075578630164) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1089541) (lf 3391797) (lf 7748515306650433257508) (lf 1089541)) (node (lf 1826971) (lf 10469670940) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 1004423672578670604) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 134148204101727) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3260781) (lf 882798992701292586) (lf 5033271307)) (node (lf 7046766629) (lf 1008900880974118956) (lf 7046766629) (lf 7046766629)) (node (lf 131405532717255) (lf 1004418176631062564) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175186152) (lf 882780299124572168) (lf 16175186152) (lf 16175186152))) (node (node (lf 3422724115) (lf 13826023502) (lf 945857082321141816) (lf 3422724115)) (node (lf 3154485289) (lf 16643981396) (lf 3154485289) (lf 3154485289)) (node (lf 16711950551) (lf 990889780932476978) (lf 16711950551) (lf 16711950551)) (node (lf 16712130805) (lf 8117450174931155845132) (lf 16712130805) (lf 16712130805))) (node (node (lf 101715631349909) (lf 9150512881256066826256) (lf 1098987168514834502) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 1004384089891045384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1098986069003329604) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 81371108704276) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 9002956954059747770404) (lf 11074117765)) (node (lf 15100813469) (lf 94569274638376) (lf 15100813469) (lf 15100813469)) (node (lf 1630345) (lf 1004400583371014164) (lf 1630345) (lf 1630345)) (node (lf 136904835915945) (lf 666607515668217864) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140957195) (lf 3375485) (lf 1044932977064640562) (lf 1140957195)) (node (lf 128104447385737) (lf 981886979388424238) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223377) (lf 122606687060006) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 990866692060708872) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893651) (lf 1008919577168183374) (lf 107757508788284) (lf 1677893651)) (node (lf 63225878437907) (lf 963883575726997582) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 105015709139000) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 990868891083964428) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 702645107840745496) (lf 1044956066809086032) (lf 10537361547)) (node (lf 136901614297241) (lf 882780300131205128) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 1099000917913403462) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 8560199058696801173524) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 9002839861568947552294) (lf 13355835527)) (node (lf 125905692598437) (lf 138549740404776) (lf 125905692598437) (lf 125905692598437)) (node (lf 120410416439435) (lf 81370236452884) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 9002749773083725561864) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907278172292) (lf 1008895936393117712) (lf 1044932977064804402) (lf 774704907278172292)) (node (lf 837764100167843978) (lf 1080987063388209198) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 133605361344659) (lf 1098983323579875366) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 7453223273088327909388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910035) (lf 9150287701274697891856) (lf 134148203872316) (lf 1677910035)) (node (lf 7852236851) (lf 1008926169741606996) (lf 7852236851) (lf 7852236851)) (node (lf 51133398294557) (lf 122608834625596) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492541) (lf 7231871355800711905300) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663780156267462668) (lf 131951596797976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126004372998078634) (lf 105012488142856) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 120959097602128) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 747687702123823140) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8560118002699601379364) (lf 1335429)) (node (lf 778267) (lf 8043537106642709839900) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 882810539720867852) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 120959097733212) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432581) (lf 3539297) (lf 9002812842170206535722) (lf 84122371432581)) (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 6241787917) (lf 882810541331480612) (lf 6241787917) (lf 6241787917)) (node (lf 16040943823) (lf 7231952413996934955016) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957257) (lf 1135014320024813612) (lf 882806687403638840) (lf 5435957257)) (node (lf 59927477723173) (lf 1008908577555513402) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426781003847) (lf 105015306321970) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 828739302619283468) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330320810210796666888) (lf 9664364560) (lf 8117513256112264724548) (lf 10330320810210796666888)) (node (lf 65424633258023) (lf 122606687084582) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 122608700489796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 7453313349478921994260) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 9002893903664964468772) (lf 4630585349)) (node (lf 1564815) (lf 138548935098396) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 105012756578316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 6124949611188743929864) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033517067) (lf 3277173) (lf 945849385739747370) (lf 5033517067)) (node (lf 3825541129) (lf 8265123224305089069100) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998051014) (lf 1044925280483532836) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 882780301003620360) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 14631067738) (lf 1098979471933440056) (lf 5570453523)) (node (lf 7583686697) (lf 131955757547606) (lf 7583686697) (lf 7583686697)) (node (lf 2040033) (lf 122607492759602) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 891789697402585100) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393365) (lf 1134986279256752144) (lf 990902974870585418) (lf 12416393365)) (node (lf 3825655849) (lf 747672311309844488) (lf 3825655849) (lf 3825655849)) (node (lf 106390194929471084095471648) (lf 108864469598278) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 882786896194338836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 1044925280752042020) (lf 13221798021)) (node (lf 1335331) (lf 837761893560336424) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 1004403881905946644) (lf 15637979273) (lf 15637979273)) (node (lf 132506789388457) (lf 8559955857719852957704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 882803390747803698) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 13825065006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1098953083654602760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704458261) (lf 1008923977362178134) (lf 107759387836476) (lf 5704458261)) (node (lf 133603213598867) (lf 8265105228598277226574) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 1004418177973239864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 1098955282677858316) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 92369177608216) (lf 1099005860212703312) (lf 14698111123)) (node (lf 136351858475160) (lf 1004411577682149384) (lf 136351858475160) (lf 136351858475160)) (node (lf 1876131) (lf 1004418179181199434) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 1044916484390387732) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 91266713354278) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 963862685006069800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173196812426) (lf 1004423673115541524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 7231871349203642138632) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 10940022812) (lf 990889781804892210) (lf 5301739535)) (node (lf 1053944578863022218) (lf 12214501430) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 105014769451050) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138554908754148) (lf 747674507984289804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5838921751) (lf 756683907872915472) (lf 1098999263142838332) (lf 5838921751)) (node (lf 4094107685) (lf 1117015860944044116) (lf 4094107685) (lf 4094107685)) (node (lf 6510321749) (lf 122609640030268) (lf 6510321749) (lf 6510321749)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 7896134288639582126104) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 1098953083654496264) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 127550328922192) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 765702100633337892) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 909817289648865316) (lf 1335431)) (node (lf 1319067) (lf 94568469331996) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 1004411577950584844) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1099000919389798492) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 3342691) (lf 828755795293700138) (lf 11342520453)) (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 7315431437) (lf 891802892548751396) (lf 7315431437) (lf 7315431437)) (node (lf 70926084186217) (lf 828737105475076104) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 88520417976457) (lf 12215148598) (lf 882806689282687032) (lf 88520417976457)) (node (lf 95119165653132) (lf 123159127523406) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577650899) (lf 1004410480989077554) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 882782497342455820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345582600) (lf 131951059927056) (lf 990899677409542212) (lf 10330428900450345582600)) (node (lf 101717107957927) (lf 107764958093380) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 1004423676336767044) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 828743702544842772) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8117477209723059650596) (lf 2483200005)) (node (lf 2214830105) (lf 1134992876326518812) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 1098955282677751820) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 8117197971152999383048) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3408249) (lf 1098971775352274986) (lf 13624254603)) (node (lf 101716168335525) (lf 9150666019036560490540) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 1098983323445657636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 9002920909869565952008) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 16107044899) (lf 8560280143281303289912) (lf 14161191059)) (node (lf 7583670289) (lf 131956025983066) (lf 7583670289) (lf 7583670289)) (node (lf 1794139) (lf 122607895019576) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 8560199054298754662412) (lf 16712114409) (lf 16712114409))) (node (node (lf 6789122479188201341064) (lf 9298122862643030704144) (lf 945866979670638666) (lf 6789122479188201341064)) (node (lf 66524279136297) (lf 860285394489851912) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564941984) (lf 1004423676470984774) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 882786898073387028) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 765703203366191142) (lf 2617319431)) (node (lf 417827) (lf 102265856147496) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 882786897200971796) (lf 6107553867) (lf 6107553867)) (node (lf 16712081641) (lf 6567779555349635563528) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321394720901) (lf 3408255) (lf 8117459203021131530290) (lf 86321394720901)) (node (lf 1400875) (lf 15033172014) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 122606687223846) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 666609716033650700) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321931657349) (lf 83572547584016) (lf 108858899480636) (lf 86321931657349)) (node (lf 1089973376418857106) (lf 8855446074954330406990) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 105015709368376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 7231862348601457147924) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 8264916047727113371672) (lf 1044950569519480914) (lf 8043618171440365453450)) (node (lf 1531963) (lf 74773166686216) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1044946171204460618) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 8560235087493820203028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 882796793678037030) (lf 22541666230281)) (node (lf 56628540203047) (lf 8265105207707556298792) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529803) (lf 81371108990996) (lf 7315529803) (lf 7315529803)) (node (lf 8389533805) (lf 8560036922513145774088) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956875) (lf 92364614205475) (lf 1098976173398786098) (lf 9731956875)) (node (lf 3020251149) (lf 138550679928886) (lf 3020251149) (lf 3020251149)) (node (lf 51132995624981) (lf 891817740988891178) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 747674511205515276) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 94567664025616) (lf 8117459212916736180292) (lf 14429659287)) (node (lf 7852204069) (lf 8855419057754612645974) (lf 7852204069) (lf 7852204069)) (node (lf 6510321693) (lf 12818677820) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792886373586534460) (lf 765693307761541140) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 981868287690965016) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 1004384090159480844) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 134148203995216) (lf 7852564517) (lf 7852564517)) (node (lf 3195163) (lf 6789203550022498926628) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 8117369123332002562084) (lf 155653)) (node (lf 990878240020267148) (lf 9150548914451132366872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570745373) (lf 860280996711710732) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 115455969452114) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061028098951421956) (lf 3318163) (lf 91266713518118) (lf 9740061028098951421956)) (node (lf 127004935774343) (lf 8855446054063609479208) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628107) (lf 860280998322323492) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 765686710691774472) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 11544059948) (lf 945857082320977976) (lf 927820697673220230)) (node (lf 59926403964941) (lf 12482936890) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 1044940128319766570) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 801717704855011340) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 9297933711458680799248) (lf 909834884116725828) (lf 14429905047)) (node (lf 7852040213) (lf 8855446081551400173658) (lf 7852040213) (lf 7852040213)) (node (lf 8389369885) (lf 891820491177246788) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 7748434233061047418900) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335443) (lf 3244337) (lf 1098968476816998436) (lf 1335443)) (node (lf 1269911) (lf 100066027552796) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 122604942393356) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1099005860212703327) (lf 16040911047) (lf 16040911047))) (node (node (lf 6198790635083801870468) (lf 3342697) (lf 93465736609834) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 138550008840236) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 90166329475108) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 74774038937608) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 87970662170760) (lf 1008908582051905594) (lf 8117477220718175928376) (lf 87970662170760)) (node (lf 11611177100) (lf 14630469716) (lf 11611177100) (lf 11611177100)) (node (lf 135804116164759) (lf 945860937054306354) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259417144) (lf 1098955282677465100) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893321) (lf 8043708236831480463376) (lf 990900775847329862) (lf 10268893321)) (node (lf 135801968418983) (lf 1004379691844468744) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 107759388057668) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 81369229656084) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 1044925280483409956) (lf 11074084997)) (node (lf 6509830161) (lf 8265123215508996046876) (lf 6509830161) (lf 6509830161)) (node (lf 15637995717) (lf 1004393986301149204) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 6124985639985762959368) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3539321) (lf 97861904072754) (lf 13624500363)) (node (lf 128104447402121) (lf 1008906378532012078) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 1004400584578973734) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 1098953083654373384) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 16912769148) (lf 1098979471933669432) (lf 14161436819)) (node (lf 1369155862324903952) (lf 136355548954736) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 104576584825608357357961242) (lf 1004411580903374904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 1044912086343876620) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 9298167898639304491024) (lf 9003056054142271029322) (lf 6107389979)) (node (lf 66524279021593) (lf 74773166522376) (lf 66524279021593) (lf 66524279021593)) (node (lf 843843) (lf 122608834936902) (lf 843843) (lf 843843)) (node (lf 8657969249) (lf 909808493958610964) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 828753596270444582) (lf 11208302727)) (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (node (lf 58829174300683) (lf 909808494965243924) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 8117306057544056471560) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 10939924496) (lf 9002920932959310135346) (lf 702640716170477700)) (node (lf 102815948431499) (lf 1008923970718318638) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 1044957720237375526) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 6272631652368769122316) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 702640712344371216) (lf 120952453726268) (lf 85771907383428)) (node (lf 7852204083) (lf 1008923970718318676) (lf 7852204083) (lf 7852204083)) (node (lf 53332555816989) (lf 107758515421244) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 738671709997269012) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 113259898847256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 1004423672310235144) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 1099000918181838922) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 7231952429390097743908) (lf 1106053)) (node (lf 778273) (lf 8855446045267516456984) (lf 778273) (lf 778273)) (node (lf 516143) (lf 1004403881369075724) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1044956072647655516) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325703) (lf 3473761) (lf 9003056034351061729318) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 837764092583591980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315529797) (lf 1004403882979688484) (lf 7315529797) (lf 7315529797)) (node (lf 16175194347) (lf 801715507710803976) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957193) (lf 1008900885470511148) (lf 1098979471933276216) (lf 1140957193)) (node (lf 4094009357) (lf 131953878499386) (lf 4094009357) (lf 4094009357)) (node (lf 12544308438262509879316) (lf 1099000916034355242) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 828739301277106188) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 8264961079325340647440) (lf 1044942872669454404) (lf 18143619751945)) (node (lf 11363716799950965997588) (lf 9298240000213807661152) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 139103322218653) (lf 909834883244310596) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 828743699323617300) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3424565) (lf 8117450188125295378468) (lf 872488965)) (node (lf 1237135) (lf 123155772080156) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1044940126306500620) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 134155384815724) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3285391) (lf 9002893906963499352106) (lf 2885804043)) (node (lf 31338833158153) (lf 1080958476085788716) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 990896932388569124) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843694) (lf 7748515291257270468616) (lf 17181843694) (lf 17181843694))) (node (node (lf 5570207763) (lf 1597524) (lf 990893079265935416) (lf 5570207763)) (node (lf 3154485265) (lf 16912449620) (lf 3154485265) (lf 3154485265)) (node (lf 2040023) (lf 1004423675128807474) (lf 2040023) (lf 2040023)) (node (lf 136905775554745) (lf 8560172032700990390284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805780629) (lf 963849490866536464) (lf 990900776921169990) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 860277697908342792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695248) (lf 1099000917779185732) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023647) (lf 1098959680723976212) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8560280132286187012132) (lf 13221601413)) (node (lf 10805780625) (lf 7600833269868454576168) (lf 10805780625) (lf 10805780625)) (node (lf 15637995657) (lf 828743699524943892) (lf 15637995657) (lf 15637995657)) (node (lf 15638257833) (lf 7231790284410349322248) (lf 15638257833) (lf 15638257833))) (node (node (lf 1946296333) (lf 3391869) (lf 97863783120946) (lf 1946296333)) (node (lf 128105521160329) (lf 1008908577555300398) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965201) (lf 882810541465698342) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704425491) (lf 123156241842260) (lf 945863679390810172) (lf 5704425491)) (node (lf 102816619585683) (lf 981897974504915022) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 101161445752888) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 9003001976861882023948) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 85772107743256) (lf 120953527566416) (lf 12550643867)) (node (lf 136901614182553) (lf 1004410478170505224) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925349) (lf 111057050402890) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 909808495837659156) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 882796790993616934) (lf 11208417415)) (node (lf 125905424130181) (lf 927833887852838952) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173398212802) (lf 122605479264276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 6272640657369000624136) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 774708756306296856) (lf 97863783284786) (lf 774704907479523460)) (node (lf 1053944578930204834) (lf 1135039055815114798) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1089990970954113218) (lf 1099000915765919782) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 738667310071709708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910023) (lf 6346436645261274316816) (lf 115455969345596) (lf 1677910023)) (node (lf 3422855189) (lf 1117012562409111636) (lf 3422855189) (lf 3422855189)) (node (lf 8389369947) (lf 122609103093820) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 747678907372978196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 136349643374616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998078618) (lf 74774039224328) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 120952655151184) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 747687703466000420) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 828752498637864996) (lf 1597573)) (node (lf 188431) (lf 8264898035527627112476) (lf 188431) (lf 188431)) (node (lf 565315) (lf 882782499154460684) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 120953527591004) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 3162467) (lf 828755793951522858) (lf 92918464454789)) (node (lf 31338833174565) (lf 8855274919476792344620) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529741) (lf 882795693293994020) (lf 7315529741) (lf 7315529741)) (node (lf 16040911055) (lf 828737103596027912) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 1335342) (lf 7748515317645549535288) (lf 5436088337)) (node (lf 59926403915789) (lf 8265105217603160948794) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 122607492366386) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 8560117989505461846028) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598996) (lf 117657408552976) (lf 8560235113882099269700) (lf 10330428900450345598996)) (node (lf 93696104730989123407855654) (lf 105014769737770) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944732) (lf 945863680263340100) (lf 138553297944732) (lf 138553297944732)) (node (lf 974943) (lf 828743700665794580) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 891802891542118436) (lf 1409392645)) (node (lf 1826959) (lf 981870486714220572) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 76973062479884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 6789032397843495747592) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3309941) (lf 93465736773674) (lf 9597722763)) (node (lf 7046897705) (lf 8855419034664868462636) (lf 7046897705) (lf 7046897705)) (node (lf 999912930287337614) (lf 105014367191076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 9002893888271801679880) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 14631329882) (lf 8560235107285029503032) (lf 10134659219)) (node (lf 7583686673) (lf 136353804124246) (lf 7583686673) (lf 7583686673)) (node (lf 1843353) (lf 1098983324385181746) (lf 1843353) (lf 1843353)) (node (lf 141303956283625) (lf 9002902897670079692812) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805780617) (lf 8265105194513416765456) (lf 1044946171204337738) (lf 10805780617)) (node (lf 3825655833) (lf 1004393985495842824) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450596896) (lf 108858027147334) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1827007) (lf 7748515297854340235284) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9003056033251550101540) (lf 1105927)) (node (lf 303139) (lf 11274666024) (lf 303139) (lf 303139)) (node (lf 1908873) (lf 105013293056020) (lf 1908873) (lf 1908873)) (node (lf 16712016101) (lf 666607518889443336) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720907) (lf 3539325) (lf 9002893911361545863218) (lf 86321394720907)) (node (lf 8560118005452542083208) (lf 688174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033618231379) (lf 1004413778718703654) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 1080987066810892384) (lf 1098986069003108412) (lf 5704491029)) (node (lf 837769598262853778) (lf 8855401038958056620110) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 990896933730746424) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 6567779561946705330196) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 8855193843688383250456) (lf 134148204101712) (lf 12550627467)) (node (lf 1116994424628641944) (lf 909832137216704520) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 81371108868116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3408215) (lf 882796791798988838) (lf 1122313)) (node (lf 1026913085091496068) (lf 981877083783987240) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 1044940126843371540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7453232278088559411208) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 13087506460) (lf 9003001997752602951730) (lf 5301723147)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 122606955495466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105316) (lf 7231871351402665394188) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10268893331) (lf 8264898028930557345808) (lf 127550597431356) (lf 10268893331)) (node (lf 4094107669) (lf 1135030259721961556) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057749) (lf 120959097602108) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 765693304540315668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 8043708241229526974488) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 1099000913752653832) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 7248535632) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 765702101975515172) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 90165322678308) (lf 1597575)) (node (lf 1319063) (lf 774704903452196892) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 909832137485139980) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 127556167499880) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001391241) (lf 3178857) (lf 828755797172748330) (lf 92919001391241)) (node (lf 2751782921) (lf 119858310889516) (lf 2751782921) (lf 2751782921)) (node (lf 7315628045) (lf 1004411579561197604) (lf 7315628045) (lf 7315628045)) (node (lf 62129722695761) (lf 9002839845076273135624) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 13087719478) (lf 9002893914660080746552) (lf 720655664502898824)) (node (lf 11611226276) (lf 131955220676686) (lf 11611226276) (lf 11611226276)) (node (lf 14430134423) (lf 891817741525762098) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 909804095509331980) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 84122774184073) (lf 136349106503696) (lf 9003002007648207601732) (lf 84122774184073)) (node (lf 135802102669491) (lf 122608834625599) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 1044942878508122180) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 9002839851673342902292) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8560199067492894195748) (lf 4630683653)) (node (lf 2214830097) (lf 8043744272225569259548) (lf 2214830097) (lf 2214830097)) (node (lf 14430036103) (lf 1099000914021089292) (lf 14430036103) (lf 14430036103)) (node (lf 13282196222757368004648) (lf 8559919828922833928200) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476787339) (lf 3424633) (lf 828760191998033970) (lf 11476787339)) (node (lf 92919941079177) (lf 9298239971626505338924) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223439) (lf 1098968476817285156) (lf 6510223439) (lf 6510223439)) (node (lf 8255332435) (lf 945830694042075144) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 16107462768) (lf 990893080339775544) (lf 12013723795)) (node (lf 7583637521) (lf 138553095848026) (lf 7583637521) (lf 7583637521)) (node (lf 51133398278219) (lf 882810542673657912) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 909804097791148044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 8265123208911926280208) (lf 9002956974950468698186) (lf 1269787)) (node (lf 66524279136281) (lf 1004400582565707784) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 1044943978019749958) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002893894868871446548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 801732000385220646) (lf 4764803079)) (node (lf 1351843) (lf 113260972589096) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 1004410478975811604) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 6789140484234552836104) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95117487743109) (lf 3441023) (lf 9002902918560800620594) (lf 95117487743109)) (node (lf 32438747504683) (lf 16107044910) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 945847187588923430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306045013) (lf 7748299120674179547148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 702645114753925252) (lf 7600743184681767469072) (lf 111056043720764) (lf 702645114753925252)) (node (lf 8929061901273685835922) (lf 9150593980134220103758) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 122607895412792) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 738671708118220820) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 10200924184) (lf 9003056058540317540434) (lf 1286173)) (node (lf 33539064487979) (lf 122604673957896) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 1044957722653294666) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9002956945263654748180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 9002893904764476096550) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 9150548923247225389096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 122605479493652) (lf 5436432397) (lf 5436432397)) (node (lf 68727060930605) (lf 747672312182259720) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956871) (lf 94568939110444) (lf 882806686598266936) (lf 9731956871)) (node (lf 7315234859) (lf 1008906378532257846) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158341) (lf 909832139498405930) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 765688906493804556) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 774698306382430224) (lf 891820485607211076) (lf 12282159251)) (node (lf 7852204053) (lf 9150566962934502342742) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057693) (lf 7248535612) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 6789203541226405904404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720662262378037388) (lf 1008889885857841176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 860277698176778252) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 1004423677276291154) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 801730897652367396) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 8560090981101837107236) (lf 90119)) (node (lf 990879889489035404) (lf 9298122867041077215256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658900734477227884572) (lf 860285394758287372) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443547813) (lf 122609640243282) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3375457) (lf 9002956955159259398182) (lf 84122371432583)) (node (lf 819747502366670982) (lf 9298167911833444024360) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6241738765) (lf 860285396368900132) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 801715504489578504) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 13087637548) (lf 990893079265771576) (lf 1187857)) (node (lf 4094009381) (lf 117660227125306) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045589) (lf 105014769844266) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8560090967907697573900) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 9664053264) (lf 9002920942854914785348) (lf 7896026202252887867526)) (node (lf 11363716799950966112292) (lf 9150593986731289870426) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 139103322218715) (lf 891820484734795844) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754468946140) (lf 8560090972305744085012) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1597587) (lf 3326257) (lf 7453367401470543560740) (lf 1597587)) (node (lf 1269903) (lf 102265050841116) (lf 1269903) (lf 1269903)) (node (lf 5704818693) (lf 1004418175020449804) (lf 5704818693) (lf 5704818693)) (node (lf 16040911015) (lf 1099005867393450088) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3178861) (lf 1098971775351881770) (lf 1138699)) (node (lf 3825541157) (lf 8265069181109560524844) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 122606553006116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 1098953083654209544) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662154376) (lf 1080966176089964602) (lf 909828287046959160) (lf 87970662154376)) (node (lf 3154468903) (lf 15033172052) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 1004418177570586674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 7453367388276404027404) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393367) (lf 8265069165716397735952) (lf 1044943972181082182) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 860268901815189512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 122608700719172) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 990873288056471572) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 90167201890340) (lf 13221568645)) (node (lf 10805813401) (lf 9298140883638609985564) (lf 10805813401) (lf 10805813401)) (node (lf 13356277897) (lf 860280997248581652) (lf 13356277897) (lf 13356277897)) (node (lf 132506789404841) (lf 6567707497755597504520) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 945853783786094642) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 1135007169977434158) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434513) (lf 1004403883113906214) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 9002956938666584981512) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 891820483057057852) (lf 7748434236364146507923)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 909832140437930040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712016057) (lf 76973062357004) (lf 16712016057) (lf 16712016057))) (node (node (lf 85232590957988797898440714) (lf 9150666003643397701648) (lf 1098989367538319434) (lf 85232590957988797898440714)) (node (lf 101717107875993) (lf 122604673794056) (lf 101717107875993) (lf 101717107875993)) (node (lf 843811) (lf 1098987173548294214) (lf 843811) (lf 843811)) (node (lf 17249050873) (lf 7748542319452104507412) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3195219) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 131952670539816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979607051) (lf 1004413777510744084) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742795) (lf 8560027915313891016712) (lf 7315742795) (lf 7315742795))) (node (node (lf 774698310208405636) (lf 9664225296) (lf 945853783786258482) (lf 774698310208405636)) (node (lf 129205167038635) (lf 1008926169741606958) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953375891) (lf 105014501408806) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 738667308729532428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85772108734596) (lf 7895909104260166680592) (lf 127550328799292) (lf 85772108734596)) (node (lf 4094058533) (lf 1080981565829988436) (lf 4094058533) (lf 4094058533)) (node (lf 6241869909) (lf 122608700391484) (lf 6241869909) (lf 6241869909)) (node (lf 9298289549712696230074) (lf 9002749779680795328532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 10201235480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 1044940126038065160) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 115455096930384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1098959680724369428) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 828752496758816804) (lf 1138821)) (node (lf 221207) (lf 92369446043676) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 105012756185100) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 1044956066809110620) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778631) (lf 3490145) (lf 1098969576329019430) (lf 10268778631)) (node (lf 1035927981061849222) (lf 11543101484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436383245) (lf 105014366797860) (lf 5436383245) (lf 5436383245)) (node (lf 16175194343) (lf 9002812823478508863496) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 1080958479508570156) (lf 7305793459875714990136) (lf 44531361882121)) (node (lf 7315365933) (lf 136351925076026) (lf 7315365933) (lf 7315365933)) (node (lf 12544308438262509764628) (lf 860288695843356722) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781943) (lf 7231952416195958210572) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 102264245534736) (lf 107759387934788) (lf 31337759285257)) (node (lf 1499191) (lf 122604673818632) (lf 1499191) (lf 1499191)) (node (lf 138553499295962) (lf 1004413780731969604) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056887) (lf 7231952420594004721684) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 8560172045895129923620) (lf 1409359877)) (node (lf 1564823) (lf 131951865233436) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 1044912086343999500) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 3457393) (lf 909820590465564714) (lf 5033287691)) (node (lf 57728185999397) (lf 1116987273641623596) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717199) (lf 1004423674189283364) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541480) (lf 8117450172732132589576) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570224147) (lf 14362632278) (lf 1044936275599687736) (lf 5570224147)) (node (lf 7583686701) (lf 119861129461846) (lf 7583686701) (lf 7583686701)) (node (lf 1761433) (lf 1044940128856637490) (lf 1761433) (lf 1761433)) (node (lf 16712130793) (lf 882782500026875916) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715094446217) (lf 1008885487811330064) (lf 1098987168515063878) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 738665112055087112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600452128) (lf 909835989198389318) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023615) (lf 7305793440084505690132) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 990882085223497764) (lf 11074183301)) (node (lf 15100813465) (lf 8264916056523206393896) (lf 15100813465) (lf 15100813465)) (node (lf 1908933) (lf 860288693830090772) (lf 1908933) (lf 1908933)) (node (lf 136905372803301) (lf 666607517010395144) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3020038157) (lf 3416479) (lf 1098976173398392882) (lf 3020038157)) (node (lf 828755251310133384) (lf 1080966172666970158) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192721) (lf 882796792805621798) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 1044909887589253128) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946361877) (lf 123158389325908) (lf 990899676335603772) (lf 1946361877)) (node (lf 133603213631667) (lf 1008919572671791182) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 122607895183416) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 1044912086612508684) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 8264843990133075312664) (lf 1098999263142838352) (lf 14698127515)) (node (lf 101717040758936) (lf 891817738707189768) (lf 101717040758936) (lf 101717040758936)) (node (lf 1990885) (lf 122609103142986) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 945837291111841812) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 91264834306086) (lf 13355901063)) (node (lf 774711505958748292) (lf 8265069178910537269288) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981897982089117834) (lf 945860935041040404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 13087473688) (lf 1098976173398556722) (lf 1171471)) (node (lf 1053936882281627786) (lf 102266795671606) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 981902380672499858) (lf 860285396771553322) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138555110105330) (lf 738667311950757900) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3691192343) (lf 92368640737296) (lf 1098993765584617532) (lf 3691192343)) (node (lf 7852154917) (lf 1135026961187029076) (lf 7852154917) (lf 7852154917)) (node (lf 6241869853) (lf 6375997500) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 7748380189865518874644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 138548666662936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 122604674187272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 122610311200848) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 8560036937906308562980) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 9002839860469435924516) (lf 1138823)) (node (lf 778263) (lf 8855193845887406506012) (lf 778263) (lf 778263)) (node (lf 581699) (lf 1004410478438940684) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 122610311331932) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907717) (lf 3195235) (lf 7231952432688632627242) (lf 9731907717)) (node (lf 22542605918217) (lf 113261241024556) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628101) (lf 1004410480049553444) (lf 7315628101) (lf 7315628101)) (node (lf 1080995317913796814) (lf 8117396129536604045320) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 82209907356971112272592904) (lf 1597486) (lf 8117450199120411656248) (lf 82209907356971112272592904)) (node (lf 59927477723149) (lf 13825114190) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248573974) (lf 882810542271004722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 828739304498331660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428896601853558792) (lf 119856431841296) (lf 9002956971651933814852) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 105015306608690) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295900) (lf 1004418178778546244) (lf 138553499295900) (lf 138553499295900)) (node (lf 115457138689183988937637950) (lf 7748461254658811691028) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 891802893421166628) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 1008892084881096732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 122604942622732) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 630578718649188360) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3252619) (lf 9002956957358282653738) (lf 10403029131)) (node (lf 7046766601) (lf 8855446056262632734764) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998050958) (lf 90167202013220) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 909801896888844296) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 15033720928) (lf 945857084065988664) (lf 10403094675)) (node (lf 3020234769) (lf 138552827412566) (lf 3020234769) (lf 3020234769)) (node (lf 2039961) (lf 1099000916571226162) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 909804095912099852) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416458905) (lf 8855401004873196158992) (lf 111057922818122) (lf 12416458905)) (node (lf 8120639543) (lf 860280996443275272) (lf 8120639543) (lf 8120639543)) (node (lf 17248821469) (lf 122608834707526) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 8117450179329202356244) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1098968476817391652) (lf 1006706695)) (node (lf 319523) (lf 1134999473395974184) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 122605479100436) (lf 127556637982856) (lf 127556637982856)) (node (lf 136904835899561) (lf 9002677715489687502856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95117487743115) (lf 3359103) (lf 7453376416366379712562) (lf 95117487743115)) (node (lf 1044936279962468488) (lf 14362001454) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63227757764691) (lf 105014501179430) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 6789068428839538032652) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 83418980732527781374738436) (lf 1117015863829921888) (lf 108857020432444) (lf 83418980732527781374738436)) (node (lf 1089973376620322978) (lf 9150548944137946316878) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 1004423675531460664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 6789140490831622602772) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 6862963498122637312024) (lf 990907373990936658) (lf 14698111115)) (node (lf 1116994424628641944) (lf 1004413776705437704) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1098959680724140052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666164743) (lf 3424599) (lf 7748515307749944885286) (lf 22541666164743)) (node (lf 1026915284114751620) (lf 1008898681950863400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432453) (lf 1044916484390510612) (lf 5436432453) (lf 5436432453)) (node (lf 1126030764498567338) (lf 7748380183268449107976) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301723143) (lf 1008895937198424092) (lf 1044932977333436466) (lf 5301723143)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (node (lf 51132995625029) (lf 882810541734133802) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 747674509326467084) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 8855193839290336739344) (lf 134148204101692) (lf 10268893319)) (node (lf 7852236857) (lf 1135039055815114836) (lf 7852236857) (lf 7852236857)) (node (lf 53332555767837) (lf 122610311200828) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 7231889370199221420052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 8855364980474223640600) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107771) (lf 860268902083624972) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 14966161488) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 765702103854563364) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 990882084149493796) (lf 1204363)) (node (lf 1319055) (lf 8264916049926136627228) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 909804096918732812) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 127550597431391) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268844169) (lf 3211625) (lf 882798990016872490) (lf 10268844169)) (node (lf 7046766631) (lf 123156845821996) (lf 7046766631) (lf 7046766631)) (node (lf 12249052440094292082700) (lf 909832139095752740) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584194665) (lf 882780298319200264) (lf 7584194665) (lf 7584194665))) (node (node (lf 720655664502898824) (lf 1008906383028650038) (lf 891813886658396216) (lf 720655664502898824)) (node (lf 95119165653132) (lf 136353267253326) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577650887) (lf 1004411580500721714) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955258445950943288) (lf 76971183144972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094462613) (lf 138548129792016) (lf 1044942872938086468) (lf 101715094462613)) (node (lf 101717107859607) (lf 111063492976714) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1044942872669577284) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 882786895388966932) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 909817291930681380) (lf 4630814725)) (node (lf 6509830173) (lf 8265105201110486532124) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 860277698713649172) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044840) (lf 630578721870413832) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624270987) (lf 3449251) (lf 828760193340211250) (lf 13624270987)) (node (lf 128104447402149) (lf 9298276000423524368428) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 1099000915631702052) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 990866690986868744) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 16107044931) (lf 9003002001051137835064) (lf 14161207443)) (node (lf 1369119578441187344) (lf 131956428636256) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 67626072694811) (lf 882806688410271800) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114361) (lf 9002920912068589207564) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959660571) (lf 8855419019271705673744) (lf 8560280153176907939914) (lf 3959660571)) (node (lf 3825541145) (lf 860288693024784392) (lf 3825541145) (lf 3825541145)) (node (lf 942181) (lf 1044943972181205062) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 891794095449096212) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 9002812839971183280166) (lf 4765048839)) (node (lf 1368227) (lf 11274977320) (lf 1368227) (lf 1368227)) (node (lf 5302214667) (lf 891817739512496148) (lf 5302214667) (lf 5302214667)) (node (lf 16175145129) (lf 738665109706276872) (lf 16175145129) (lf 16175145129))) (node (node (lf 95118293082253) (lf 1597475) (lf 909824986633027634) (lf 95118293082253)) (node (lf 58827831894059) (lf 16643981358) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 1004418176765280294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131093) (lf 8117234002149041668108) (lf 8121131093) (lf 8121131093))) (node (node (lf 702645114753925252) (lf 8264825971336519286800) (lf 990902974870536252) (lf 702645114753925252)) (node (lf 4094107699) (lf 9298167932724164952142) (lf 4094107699) (lf 4094107699)) (node (lf 53332555817045) (lf 1098983324787834936) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 7748371182666264117268) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 100065759117336) (lf 1044956067077619804) (lf 33537050976269)) (node (lf 33539064422427) (lf 945860934235734024) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925315) (lf 111063493083210) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 990873289130475540) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 891803992932794406) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 9298122875837170237480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 1098983322371915796) (lf 6241738821) (lf 6241738821)) (node (lf 7584194605) (lf 9002758780282980319240) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892722831) (lf 107213926809644) (lf 891813885987225656) (lf 13892722831)) (node (lf 59926403964965) (lf 8265123229802647207990) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 945849386612178986) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 765688907835981836) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 8264916043329066860560) (lf 909834882237677636) (lf 14429642899)) (node (lf 4093943829) (lf 8855446079352376918102) (lf 4093943829) (lf 4093943829)) (node (lf 8389369941) (lf 14966161468) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719069) (lf 801722101559345172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 1080947480969510936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094009373) (lf 738667311078342668) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 1044950575089516626) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 7231925407792333471780) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p36959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e41d544f1884613c27b7d3111ede142483b53118a0213f47b5530f8b9603b28c9c50123254656284850123294c360eb80fb046d4c2e3e1857725ea08fc984c89303ce201641e8804a60f07143a984d50a894c1604f9303849a06ea980c75b07d516d62cd85b4a5ff1a3c34685e6a5fb10440bc83a6a5f7166c3e185b125f31c7497bc88b117b22fc45e52f58b3608fc2bb85b0a5e74bcc4e983bd14b14bce1e283bb13bd4bc606f8204a5df2ca459984d516754bb63118662a533120424d8f3ea3b3182494c519d9fc2467427f91d8a5d71e6c3d1878089e31b4427843b9877227b2974c1cb01b207f2843c7c90f053dce7b9908709fe41f2973cc811c1613fc6d652e59f5a45bc27f915489e3051427852e38f92496c96685e68a87070426a8542a5c3108433a85e687db103c1f652df843608940dd52dd808a019405243b994d20ee457c52db844608c40dd52d980a610aa96bd2cb048e089410052d5827613ca969c5a70b4614e2968c06505194b3e2d285a709d94b3631586270f6d4b2e12381baa5930cd456f52c7884604ec27852c58eb60fb292dc7c924b54b0e21184f0a583184c02e863d257f02043f3c8a30d7722143f3461984be188c14443938c321aec1c985c904fe1f8444d43ef881e0fba95ec40f0eb60fba95dc1cd04054ae633a80c505e14ade3dd86db0eed4ad612480df024509de12e860704ed3c067808efd05fa3c8a780c30f05f23c02907c30d241d4ace2f7863ca55b096405482e29e733ce49568f2b09023d2a956cf39255a11fc79752b18bde10a2957c25d05760eac14752ad890a3ce679e8f39092e3c9a955c111022638d2954c04f02b939f673e829f1d9d4a9e243848323354a9620786c30d8e0faa951c25901660b8a423c885108d4a86304805304e94a7e30386eca53b012c137529b809609da3f8c83b0fe14a6602980eca52f17342e78766a52b05540f352938b361f1426785b28f17037c06c878b00d200a2948c7550f8e1eda3a1c41f0b52169c22047318e621d0c3db41278cfe19ec55c4121824e087c090528f84ba013c13a528d8666261a945c0ff023d4a2694485fb0bee468a944d0310be640ca943d287231e17e48ea52878be617d48c85285828a13d21cbc40b072d1f963f28840a507180c07652818052486c1a883aaa4ff012c076527d817611ba93dc1cf039611ba93cc5a702fe00a40e482369043236441052778b3616cc0f2888924eb233c3ff47558eae1d542f342738cda1a5a076c25d04e503a6074800f01d90a2e12f828aa4e702ec2385271a4e2463c933917ea4e349c424184811e8d49c68db849b1e6d49be338847108da00843ae85e69d6f3aac76184811d6d49b62ff873d0cc549ae3ac858b0f0d49a60e08546a4cf12242408f28a4cb02ec23952638b161e22930ceab1d86126c71c525fa4be463c24c8f46a4bf125c24e8f28a4bb3d0c8e6849b2315223e448888ea4b71a343db52598b4a103c3b287b6a4af1b440a28358840f1b042f387030de10816102821b040d495630d805f0869494e14b925184ce493e03f924d901e1f9646487e4a49721cc46c87f2a4930ac4133524781c607bc0fa8236a48b210c454c8b71151490e3888185075549060d4819d046d48fe2f185cf085548f6367876506b548ee11f82190b62201c46c88868e6b1ca439a87b6a47305c437d923783321c9491ac7f91122230a919c6910d5948c6205816f0dfa0e64392882f11b222e2917c7590aad059e301827082c3059c00881608e8302e4071472f8e5e1d043db522d884248b2358c62305860e7c036828c8d571aac3ce86b0a45b19d40628470a457442c15d9072a453179c34b86c30f6d489e2e0863aa40f04dc09a8236a3d3097415d826e902f489c40b478b83de07d406c8237026a47a23c4c7890f321e2a8f4c25f01ca00a40f781f523d1214e1319206896f16a425b481d82ea08da3f0c7e11039212e44288528faf1f5c4255227918e2272434c41d244d207e463881e8fb71f6c434489f8c2610ca3ecc7d9113d21363ec884ca44f18142155225918e205a911c25d04ed488630a863ca43f04ec0b2521d911a1fbe45887ee82ff05fc0c18028a43706040be802882eb05dc0ba8028a4331d640e78556a42f04e41ac46f58112025401446ef8dea173c3775215a42a2be41d98a68a42b0edc1e08a58a427484c1e183b713bd484e57c83b513d94846185830905ee3c02907c31105f64292906d20d241e0fcc54e855f153d483e585855f1611483654c83f31609482e35186a12281482624b8ebea40f04e43638358a40b08741128202a407072c0e78472a4034804893849b222148062448483223542fe9009203217e0dac899520386ee0d7c8775201a18a440c1b2916aa3ff097c00e85d9051d47f610f8227040547ee1cd83d284cf095413351f584be175c1a7828ea3e747d48fd91f2a3df47bc8fe835f06e6400a8fed0c506c240728fdd1fb204a0d8486751f5a3ea0ddc1af8373201147ee1b2837b1ff947e64a091f791d20cd448b51f3a3e647d68fa836b07023fea8fad01706ce43028f9d00b217a0dbc88651f18d421a8c8ba51efa17e403c1b39102a3db1e843cf91eb80d247a60368236a3cf0aec19251e5809a10aa718c04902c938be7188e2f005a00c476a4e2f9c62390c01b8e2e9c6300bc01a803b1c61) (ReplayFast.packedGroup 6 0xfba9cec40f27394f76021806300514f6e0d98538a7b3018c05253d7a54e4cca9eac22702494f4e21d84b4a76308fc0a893b125e94f460e7858904054f3e07d8122a79b07641f653cb8b9a177437853c985ca4eea9e3cff5062642d29e2c52909d94f0e0a881e4a783181c3785383a70610a29dfc18925814ef643988870b694eee1a68028a4f3036c93c53b98392072c01453b790fe216a9dac1cd25794ece2da93b1a64a066a9d7c79b0f461e1a9d6c7c92757197c35453a98f964e9e3ad8786a74b0afc99653a38e121eda9d0c45b273f1a2c253539d8ebe0fb4365c6cb0f6d4e6e0279222a73318f49cbc7d9101d4e5633982f2a7271d8c1f753918eb2161c3c3538f809e06ea9c6c57d0f7e16ca9c5c7d10b754e260ad815900514d3e3e5934ea70f16d49928198a70b06fc0f49275111216ba9c1c81510914e0611681baa6ff1d4c9bec45b0a8d4dee04a80dd02414de690d83aca6ef1d942ad537581424d829b9c0dd01ae00a29b8c6ff26df05cc28b536d82f20eaa99dc68726754dae02480e4a6d303f409253458cf61ef42c281c10e9a116c3bc93450a8d235640087f70329201640288d4a6cf197c92d5365814204829b1c65f0d554d8607f812481df03bc11b535f869a0e9a9aec2db063d4d6e0bc83aca6b3027c98d535780ca0a2a9aac0ff09721abc9a9c44d02494abe95785b2a6a3188c145534f849616342dd534da61a064a9a5c1cf0ab14d26113811ea68f112c09253459076234a9a1c1d90eca15629a0c23f0b654cfe44785b4a67b011413a533b81e6129a99cc7d5107d4cde0229276a61b49d43fa5307834208da979c4d50a894b8e3ed8844a5631d342a252af8ef24a9e44d8888a51b211c4035281809e49de3018274a4df110422b406380c2018c11b52698fba201a933c6910971497e00b80a4a4bb1d34448525b8d221aba929c04504dd491e0a286d106b548ee006801902c948c612f92e28f1701243c548dd8092491a46dd2af05152366208928091af166c91d439384ae0e4a467c23f24ed233601892528a8716742a145b18f8616c2464c3bd2461231e92f925c917f169498648b78b3a4c1a459c489254d22c601992b0915f1d5c92d442b884210aa1dcd2f30771227e19e928c912316749344885882e227a441c47b24cd20f6210926e85c7096417142e184b20b822d9c59b0b6510be20b842e886b105c21a439988160e6213fc25704fd09f612b827c872b102c1ca4329881a0ca226fc41b09bd10c620b84308867105c21944db8836136a271c41b09c5137620d84dc8a8f16742a344a78b42129a10cc83d043120d641e883490e3224443848039122200a41dc89111051fe644887f8801720ec00548279076209a40ac83b10291fa641d87e88fbb22143ee47ed910a1fb2435c88510d522b645888ae90bb22c442e486f917e21ba416c8bf105921de45f88769137233c466487f919e21fa436c8cf10d9215e46788569057233c415489591b222523efc8d90fbd21f646c887c90e72364439485991b2216241bc8d9106d20be46c882e913322b44594863916e218a41cc8b71071209645b882490c32324430480b918e202a3eac8c70fa9219646388648f2f236c3cb489791ba1e5a44ac8d70f2d172644b85c8901722542e4480991361722403c8990b91086640582188ff7202410c47df900e08620e3c7fb038d002e3ef800a8fbb1f7400547d58faa002a3ffc23f0b3616cc44488cf0ffe06fc0f388cd0e9e1ddc44388d9106e0dc41f1533580a24cba1f1c40907c515162ce85448a2b167c28a45178b3e145a254c5a10951138620d84e0a667166c2d845ad8b3616b22d7c59b0b5d4c062079300a45f169491752dd857a4b72968c25f25a1479620e91e4a5b3107496c52e184c24b82962c40f25894b5621192d4a537097494d529d84ba4a72949c24525254a8e33592a2a4f7108493d527d884249f2942c6d1250949962109264a47b098c91e416784ba059a939c42124e5495620b9254a47f013491f52198b1648628f4c04f23d109d612e827484df0974137427184ba09c225dc5a909750bae13082ea85df098417742ed84c20bb2998c42123c9154e2d28552a65f10742154475884211d2237c42108dd11b6210846ca42f098c90b44b58b5212d2259c5a9096512e62d484b8875310441d443ad88220eb21d7c411075d13b621184ec87e3103c1f843eb881e0faa1f4c40f07d10a3612f828c8513097c144428f84be0a3a178c26105e10d56131835486b3098c1ac44f5884613d2277c42309dd0a1e12f82868a4f169c29343a788220e9a1d5c41107550d76131835c86af098c1ab435b84c60d6a179c26105e5110620f844088e310842384473884211ca279c42309e5156e2d2855a8aaf16942ab45558b4a15522acc5a50ab1480e21092028b77168c2dd5311883e4c4283bc3cb20ed4b3e21192cea573098495c532d8c0e4a3a950c25d2541495e1319256a487104492146b184be1ac2995c05110d14ca62ff86eca6274c4c0925327832a4c9644587f7917e1fda991c03d08514c862ff8663263f175c3764879912221e2418c8bf10614c760348236a63709340925319839a07f298bc1df1c7d4c561438289001a172c13a48b5908e22d27b9c1df1df53dbe7b78f72a62701a4145531180e218b42204429882a10a283bc4110e0e)) (q (ReplayFast.packedGroup 6 0xa241478291002e526413382f505fe31a2a51c40f082252761ab83550bae32b600c828e9953103c2088da919ae345a5fec40f0822347466b8dc6976f103c2088e2319ae34ba442c885176e36725efc0b905e52f562ea860d24e6128c2194bb79c3a12346f8488599522ff44428bc928a20b041b08d3c910b22145f5945105820d846ad488589022f54a5088850cd22edca2882c106c233c2442c48117aa221435f8bde97ab00fc6428bd506165144148949c993f1f6431d4bdf8822327c14882870512514400b85d517be11cc2a4849717c5327e01f8c8506165272442c481007e1054642825b0b9220244268815110a0a445e7c30b04cd2216a468411050e0a24a288055002e17545e78bd508e2128c4424c85a91a10443068613051e01945e74bfd995252342088c93175a326465a945100ca184c148828f0d3e175c31d889d17fa120464f4bfd882a096ca508c850cd22ff44054ca980ea523422b4bfd8d7e32a42088497093632b45fe8549017613cc23980190baa0a3aa4cc61329315286207949f8cea0314179549d84ce52664078daf8fb2349634f863a97b3310ca46840f08222f642e585e90b9a173c30486010c0a0a24147829100aa005c00c806505e60d74a4c8d251b8e388c69a8cbb1c52342c20b861304b600c433482ff04ce20343eb880b086a1afc28892c31c113496207841106ba0bcc6d78d1d190e34bc6778d31082e184c12a80310cd20bfc133880d0fae202c21a86b71a4936be3d982331b5e527470e84b91be211c423d8dd8a93b105c35c825b081e0bcc309949d0fae202c6d988851a0e128c333847119f9527644e863b06de32d434e8ca29b67184c20b949c9b5f1ecc1198db31b8212e4238847b1b5d52763eb880b110a19ac33484a3293711c46ef549997e22eb41b78bbaa7cf4f9c31e54978cd2202aa4ac2bb251d4cfe008932e90674cfc41954938bae0d725eccbd9188552463ed8850a91f49341334d2199620aec6ac4c6985d633ba631c2ed19dd2f66690948d0f6608cc20892d9265e0034007801100560144023804d050e0a3c14885d50bae18343268bd9097211c25ecc40f08220d74a478c63083202ac6348bd91b66328c02e840f08220d7412a94910fae1f5421a812d0256349628892c31a4952463f1880d00fe033c133836d0be234ba690d48d081e1ecc119841109724b64997800d001e0044028804d051e17542eb847106ba523c23e8c6398c6327c1b68d20a91f2fdc603836d17f95236208948b8c5a01c41475489882211b423794878baa005c1475485802e0392a41c60126695206309842ea8ff1524932547d8c0a4792a3dc69f0d0551e60d983d6a8ef104456183bd13b951d636286eaa8e7103c20881450da20d72675c60123c9339e4548682999b2d141de8af6999326741968ade9987103ca354c43999a310c664840f08220e0c1b48ceb1986335e3638356999b1044207940119863334675836b19913336673932b199a123466b5471882206cc39f83d2a8df17fc378546d83f638c2a35c0b905d551a6309805d0869519e30992b2a8cb146496354638276058aa30c60528b5517e207841106ae0d54a2ec5cf002209d2a2bd45707a1516e023932ea8b31b1496a54578f4210443d7874903660f3aa2ac04528a7181c13a54518822513e0328286881310243a7889489d313a4293544d8f9a197435446cb8d9e1b2a3bcc74f0ef1512e3e8944984a216ea9cfc0f9273d511e3cd87ab0d51511637d81710a2d501e12280f3280e16d2a21c1d90eca155a9ffc7bf27fd510607d80fd0051024e0498087005150fe2b0845b097a46ca1ccc6ff02e60e62a1ec1710df61452a1dd02305523a92a1cc5fd08514a9e953877aa86b0ad415390529127224c15b82a92025224e74c82ab1cb920d62da9435106a224aa1bc00d01d550ce05c80ea824f50cc0938ab6a84b0ef4a125435877a05bc37e8398a867049c3408b8ca8631b6497d542f830a149aa16c243033150ae37d8720a84b05bca125181839207f20a1cf391166460424d91c0827f050c09f8236a85315e42bd8561148d509e2bc857b0ae628eaa12c7c3270f090c9c34b5d801a005c07549c396ba270c25e89aa96bb132c2608b5ca847103c0e68236a83f16242dd541b839a0fba9b3c7990d592e2e9a7941f17164d9c25f8b5ca6cf13245c5d34f26ce506c5c548b5916a1b929fdc17327f55086a0091f2a83f4d9c9a7941704924dd29b3c7c926ce4d3c5a084bd163d507617780bd0172048aa0dc4bd16c1505ea0b89c30992271aa0cc1cd2589505e26584cd1715064636386f08217163412592ba821306fc204823d0216078c084810d0ff61fdc0c8410b90021ff43fb87df02160642a06d40d03a60d52a0ac05b04fd503692b940d06ad504e3049334a823053c11d81e691ab23540f6540f86b648f43688556a81b1b3c2ab540b8f4648f41d5540982fa0e9aa03c4a7280b217444654038aea090c9ff540182720d529ffd333254e1dda957c7bf255d4ff621184210aa94fee37f8396a7f300640ae530da61a078a9fbc8d90bcd4fd60e98236a7e71e643ce8559044e12da9f8c7f70ff54fbe0d98160a7db016c30a9268a7d7012407147ff8afa1ffa9f4c2270ab14f9e3ec85c8a7cb01d413c863105ad4f8e0508124a7c31ea43c353df84964e2a3b1c76305ce) (q (ReplayFast.packedGroup 6 0x18641618d3d0822186416182c5177e0afc645803f0522188c14780550bfa117c133834b1025117e17a82f7290e33c21a5c6bb00fe044c6a5428597b2310ca468411110a32c4a5a8bb715760bd41428bd505220aec69e8bbf1a86528c20a861300ba343c12d88a10fae10d4288834b0cca17542ee880b051e1afc00c88e2869752346a18bbf00ba1f5c21a851104b634f4019841508222f9c6a187d70866128c40f825b081e0bcc22f847119e2202c6a380b325460d2c3ea4be7814e005c00f828f0bae1f5409988e3a5863542450c89d1a41117e20782f31a8633c4219866b094611c46a342879096201a142c25f08224c5465894a3050a2eec1af8bc2850b528ca4682851a3a0d7c6b442859576528c135829119622edc5f38287296a08cc1108613050a228408e8c0708be043447148a185ea103c3d987a106321aa46988d1319de1a7c334863b161a22841fb8ce6850b2f9c01994b519622edc1488abb00ba184c1358415050e096c22f831918320a14083807f0fc61fa462f88a50de21c549594c1987621e8420887af0e92484c0c492c10e360d7c6c0428584b600cc148805d0c26528c20a8c190e2a519c960889d0312063c3eb8433086a128c2888c5f0de60a1464280a7003e1f540b192c3026631ba642c7a10f521e1c20891ff04be08bc114802901ca07ec93584ed028d0a1620891ff04be1ea43d987b5002e006414280e52586179c90c94890ced317e30987d70866128c20885d70d661774147880b24e6005c22e8db319f930661d8822f0f521e84110841124261bc437781bb0bae1e1c14781fb2909117e0198c19190a01743098033082a104422f871524261bc40c486b301021f8c3f487d710162294219845d0c76128c34f8c5e88bf01743098033082a1044a3392c1113a06240c787d717ee10cc0b184a30252007c00c87d5051e117c2ea8471183932161d887a108221ebc3a48c3924261c6c9df4c1980ba184c019841118324acc31d87150e36484c0c480810fc61f5c21984a3097e126c2418df918bf104437885d70bba0a3c00b949a9833017401988a30d76524a5f3d4a317ce345a605c02d29252f9e1af8d6297ab097c2089314850f10440068269050d2aee5db94b519625234a438be705220aec5ea8d3d1b0a2f2402e8c0b11461aec55d802b009e02040c78c58957733dc69e87b30f421ebc13b8da90e921c6c6d186a90d3e0bf455d4c0ba91a36143098291296a18ec34f8da297ab2f9c15d8291291a2f5464280331832317c6a18c0b00ba01fc08380e70176351c2408d5a98bf52345ea8be70576321460c80330522521c62f8dc719f537fe2e5929a9b8f1e843d782770e92371c38d8aa305f235a262fc7a10f5e0174a52807f18be09dc3a44c5f8312104462f8dbd95460ef45484c5f865a51dc56f4c19806652345f382bb0522013c0258c0b18be04345fb8c691831317e03f808500ba063c62f4c0b9a86302c02e949297cf1044143800d17cd32166588bbf190a36f413b4dc187ba2a4a6deccb1009e2e9ca518363177532166588bbf045e1e8411084110f5e1d245f894991b8237fc6588c8517ce0a4495988a3108e10a42848ba71b7a488a6ffccb1007a2e9c9cd8dbd8b9e52c41b28bba97cf1044987828897ab1fa44528cb117aa00ac019803d190a2e9c8f48bbf04ee526415a92b297ab1fa44528849291a10a45f38bd505220aec6908bd505760a443f488a5196236f4a338715045e08842088dfe9b7b2f5415d8cb1045e08842088dbd0e2a37fe9118dc1a71e484a6ded48d17aa0a44320869f1b812f9e658948d045e1e8411084110f5e172c3038289051e0a4415d826d00321d246909213037605945f38dff093638a46de8dc09bff306461c8dbd8e36519a690cd5b1a86184c6924be7845e08842089213037607ec5f38e290a06384a5f3c4970d3e386438d864097ab1044143800d01d92ede70e94b51b3a52e46828259291a36f46588be700ba1054208866917aa52dc148828705122edc00b85d50c1a34bc2408dd908e211cc2518433109a172435f84971bfe15247064bd59b3a52346de8cb117ce017413284110fc61f5c24d8481185a37645ea8d7905123484a51835f1a5d52dea468dbd19622f9c02e8033010201fc08394bb185a012c24b84811c1a3764a5b80bb1ab203940c781fb18e952ee658810d17cd52e6a508dd909023872a43c40f08220bb4a4382eaa96b52d46ce85f51c3952de12f841105764c52a5ac5eb0bde368a658c2bd28a122165ec8885196217c42f78c92996336742fe8cb0910b2f644428c42a9671ecc3d086aea963103c208813906b952be0b8942b295b48d40ca54ab866a2b52a54c54909d9529e0068162a94b0174040549997e21c6c5df5493821a01faa2bc5d70de536be2ee86ec8fd704343ea87eb01a5328e006801902c52ff62089456910b2214a518ca317fa32c41b78d2e97fb36bc5fe8cb49b5f528ca46841106de00fc68e8d31294a0a1c1489499179d328e649836f1a2d2ff62468ca2976f103c208828705120064a494885910a2ff45db4c6980ba063c0404c63807a10a46d7884097fb5234207841117fa32a4a518c871a6200fc63485d5294a0a1c148949904ce0bd417f8c62a9330a44a4c54a598d2175401f840f002e01941798bbb19de0ac4a4c82ff04cd31a601f840f0822) (ReplayFast.packedGroup 6 0x1e7ca6f878329d253eaa87c1ff0be2542c40787d905561a7c2448db10c75543609c815caa1700dc2f883090556099aa84c60925b126fe2d385a5137d541e25294d6aa0b2c3419a8ac898c33184a828de31972013ca8194faaa0b31842448ca1009e540c24d8d8eaa0718249975501819208d42d382230b4a373c0918111137d53fe30a805b054a09f24dfc9b1137e13544db54fb8906369a924c5f1249137166e2931119d153de30a861329cb320c9888c9c98c353942434c458b4e16a430a8613188a4c4463049a5894a043c4d24487a9ee121ca7d54fd83664b4aa7dc4931b9d36c62d385a90c2a184c66a93111b6153e62d385a90c2a184c6c4ccd1262236226e5c5a70b5233b49888dcaa9ef375c2448e169b77169c2d486150c2633849888dbaa9eb1b1ca79c13906b553c61cd8852a9df181c0229222a9db16942d4927ca9d722f444b54e9a8fa168c111822b0b4a4caca5b54e78d8e317aa6bc05f0c3610ca713c4ef259e00642eb8742934b169c2d285a9134613544d24e21a5ee1c92708c139009e058a3fdc8770ff537760b882430f7e3686993933298630f1491c41ffa9ae377471081ff090236825b7c0670e8507fe3d3879f0b4616940ff8c3116dd380e3d3879f0b461694618c7830b1d2dbe6188e0303fe389c71094d71bba1e9c3cf85a51c221e0427c853d0eda2dba618c5a50b4e13bc96785cf267d07fea6b8ddd1c421224a3e8c3083c30324111822b0b4a05240f081ff0a7a13ec51a54e58192168c111822b0b4a52daa71c5a70b4a16a4237846d003e177427a54d78b4a16a4a6b927d186153861908a00a9bf168c2d2858ea9bb16942d494db818a19d423a54d98d8e0d6aa6bce21093603dc6d04965821e2592505ca0b141127d62d285a913ea13544f84a0b8986282aa6ad47d0f0503de2d285a908de11b400785cd265d03d607a80f70fa9534e303929aa9a3169c2d294b0a99f0ebc1e954cd80a2058aa65c13902c5280e36386f29403013c13b49f38b46169c2d489f31402130c50154c98f621e7c35754c7a5ee16b2a62d48f0109530e193827ca983169c2d294b4a97f04e495454bd83124b4aa5dc50909fe30f461394b98d8a4b3aa5bc1fd0b2152d609d84eea963108c9424c1b90821f6442487e90c26017431d833b00fd300e60d93111805528e3df877a947728ec2b18a34a9371d940ec83eea93315e439092f72665524e12f825d05a152362cd85750db216c4a44d2f70e41521e1e383aca8ef0adc692534984364d22a39c39b23ea0d62a2fc05f04f9396e72d836f06e2390a72dce47070a396aa17c7590aa5508633a8472a77f17ac67d938fa72e099a9c1c1b7034e08da98ac58f039e165a987c1cf0ab519e633c863aa547184c02e8432a4d30e6c14651ff8eb61e0a8f4c6152829388e309863c9c270e6c1ac4e098cce49a26fcc0c3018a0fba6e3c711285d20e641c881090330b940ea83e8868709f41a18825103136be024816519af007c0754cbb8526099a654c54925a931e600f80e6986712046194c3f987e228463c8d1306da3152643c0a705e531e661f88a118f131fe1b38d1698f30d9c1bf8c4898bf1cfc3784c598e7e1bba61fc8a1190e316461f8369191d31664508c5f191e322c643836b28e232ea61cc5cd1b5d2bb63f280808fc31f8442448a191422bb4207841128020d5c3638cbb187e0e0c6474aed987251cc1428257081e10446b48cd718b20d541ab945f003e1acc2ee82f315da32a463f8e091a16105427f86691b020dd46af82c705922fc463c8e2295db35a4576837d06ee3152576c40f08220d541ab85dd003e0bcca2f8c5919ae35a414287a90f661e846e38c4f188e0b243c18c5518ea1aa43b783270d3e2bb26e3c40f08220d541ab85dd003e0bcc359945f18b230e46e383831ac5371e2848415050a095c1c18d3919e60b1c1648669178635e463cc8b10c2a4a3262cccd71c5235a46d18c791866142462c837d1ab5351e18c8cc298b31054142840f08220d5ca2f85dd05220b1c1648d4717d63874683805b11621854193883f244a09f25fbcbf7050930e661c85f90be6368a61ccca90bea335c7144bf785f23542450c8a10bfa17dc6d148a19ad231644508c3918b235a4450838517ed2286450838506fe335c6c04db3802e039a637c011003e0392450c40f08220d5ca398c6f19ae31fc27e85dd1a8e311c01f828505260bdc4504da9877a2bca61cccd7187136162468d5a99af103c2088cd699530d1c6544d69881e1044a004d51864e2a3a1a0c3270681351e2078bde9a8701fc68e827c98b30d1c2078411280232a41c28c589a430c9c67b4d1d866a18ea67ec61300ba18ec03f84c7086533ee309869d0c7532c63098c42993301fc642c7e70c75310e351863a98330cb456e4bd98c2618ea5eac33513b9117e36292c2850b310c5ec82850696117c5ea84110c320afc60c8cbb10a6317e643835f191d30661b983612946344a603c5dd05e52f5622f834b17aa0de41b094a318912f9e08380e497ab104430c82c5045e088416181bb057e32ec55dc73b2425117e1a584110c320a4416282bf291a117c55d85f906f632645d68c3f0066063c28494a5176f1f942144abb86f6324a22fc4110c320b0c15f845e91c700fc450d38304cd221601984290fca01fa22fc6d5081e1044a10434b8822)))) (q (q (ReplayFast.packedGroup 6 0x1fa426f84e102ae07043fd46b983862f4c03b863d1146211c458869b8886171a319c5a70b525392307c1c317a601dc3078611806217c4a3b830b114a2054924460f8b4e16a46e245c78b4e16a46c4457182720592057c12d025615c46dc86d1015d17160c495188b870e6c1e841c3889635ac3188cd30386052c64e85c306fe14f22e1c36706e602bca788d448ae3169c2d28129025a13d46dc41c38896070a28bc5a70b4a1adc35c8db9250a02ba0e1c517193a334c6e581c30bae18c42b88517193a0e146e545718a7a0dbc1bd80af1a8a0e6c90b451799a6070c2e582bd2679070e5b78cd30386327415e93568387070c05785171a8a2dbca8e41c396de334c03282310f5a0d1c0e183ab051d070e5b78cd301eb0b049ab40778c62183430a861300ee2f4c5b781c304ee14f46bb8571015e03d41b78d4519c2372a2b8c60d0c2a184c03b8bd316de070c28b951f1a89145e5b7951283871854309807717a6183466981c31aee052ca8d8dca83870db41bc80af2a2235120a5c2bd28a903d6318836106c6545203bc6130c2a18c407a8dcb00ee09dc6bb8381015b538c6b540778c26185407a8dcb119a53e40198b930c2216f42e185a30b3216942848371085220fc424884510ca1fc43f48899015e53446dc8077025a137c0ab84e103ba07043fd86350dca1da42b885931b7501de30a861301ea372c1b880af29a236e446694f9006616f42848429107e21942e1814b09c206343098615119a53e407a8dcb070614240a580ad1726062c2cc86110b8600cc2de8429107e21941b880af29a236e426f851710f6086443b88410fb2183c2e285c7038614fc3ea889700ee1c64956869b0c8102be2d385a929f902b601985bd085220fc2e285c700ae1f5405680af1b62537467a40f58c26185407a8ce1188a1cfc46694f900662e4c30885bd0b8617042d185a70b3252e437785391b721da40c484ff025a10a441f8849108621943f887e91152137c270815703821fec14882b10c6635dc303827105ea1a0c95647fb810a020411e805900ae1fec28b40f58c26185411885a70f5a16a43188d451a3e372c07a82770a7a35dc1b0951f26220eb44f8c853198903d630986151a8a01d40a492db031e184c30a8d1f1b960ae446694f900662e4c2de85c50b8e168c2d285a929724b4c6dc871509fe04b421489fd13e227ec41f8849108203d43f887e90fb2055c04086410382159402c87c511ad23363098615088623346a28d1f1b961814a8f837925b235daa8fc6130c6209dc6bb951d86e635aa68fc63106f60df4a8a48cd919a110c30986152a3a372c39f86050de21b1c68f83691ad55476309951b870635aaa8cc5a30b4e1cfc29c48cd8c2618543d887a70f3e18c413b853d1aee530467092ad1c061a9c6dc8dcb0f020e04466551785764a825cec50909fe372ca5c8db89727169c2d48b9d26222e4aa8ac2771aed544e669951185820194934550f83f61642a7ecd1f262233126dcc5a70b52337c9888db8a5a30af496854fb8e8601540404bd38b4e16a45e99311176953de3a48538a9c7169c2d49311199535162d385a91a8a4c446634c038b4e16a460154e1a44a1f8aa4bc29905622ed26cdc381199535de2d385a929ed35c66ab83731aed342605c82ee9a0753046708d5306e635ca670c73f29f931ce639836106e63452639cd3b06ce3442633c7e910a9310e995853d8a7a31f25bbc39b06ad2ba62f882ab188514f60698bfb0b4a16a429e847b18d914f693e8c6684ef2b3429e827718fa51f462e85a50b5249f42408c6684ef380c13b4acd84ee14f4565c1fb0b4616942c8453d81a62fec61b81ff0f621e7c354869f2982309c2d385a525dd121e12c85eb292d09de3d3879f0f0e121c06981ff0f621e9c3cf85a30456169429e8d711b3609dc18c86a907de2ddc639860729ea52545748e1719d235fc6848d33064e0f74565856315992ba611587a707de2ba46968d771a063384575c69f07ba0c9c5674ae98b4616943b98ccb19ea0c9c34f8ae90ac62baa6cdcc2b186e1dcc6084d7184621eb4a7083ad0f3e16942d494fb0e92181c42994e30de6516c2ee846d1ae235746bf835f1a6535c66b887731b3637bc23b8dd69ae335dc24b8d6684ef013c13b8d70a9f72ddc3778c72a9c7538416b8b77265a31caa70cd710dde181c37985d70d8e14dc02787b504621eb40b1801911b535c65bb8c739c5a386c3b98d8296ef2ddc3b687711afd2dde70b876f1aed14f624380d303fe1ec43cf86a916ee14f470b869f168d2dde2d28b3c8a7b2ddc34f8c3729da530429e4b778b4615845c6453d9bc614f4703448798e631f40698bfb0b4a16a493e848518cd034e069848701ee126c24a8d92919b35c46bb876d09f21a745bb40d3890e07fc06985ef01ee369a069c1ff090e31f40698cb929c6381ca6e8d09255a03242d285a908da19942e680f71b4e00e4466883f085213f4a708e2c919b096446682f52735537e1938342a8f7007c0b252ad8b4e16a430a86131b89318600f815c919b106c40f880b255a1afc35b83db1a6653d471647ed80b62332069c48701a603dc3f68e170932369a3f6c49b093a366a069c1ff2a16204445488130fda0c2401b85f10b4616942d4846f0b22163c23680a703ba1da433280d3022251ec6fb4487890e3184a878de30f4e) (q (ReplayFast.packedGroup 6 0x17bca5c86d5014e01dc3188c2701a600d40578429107e212442087d70fd220543ec86b90e2e18f431d87c12a1632ac0a58be100ba529421a943d285621cc45c4717a9721c5c1558caa8e2f052c15b8be08d7318c40698035015a17bc057842910921fa405386b9055e0ae4655814b17c11ae601a8c6917c20de40a58caa89b302b426c86b9007a17bc057842910821f64a5c80a700ee1c5c5f0814b19562ba46f447178bde10a442087d910921fa441f87d7056e33f46f446b98c6209dc29e94c11a0632aa26cc63109b21ae438b853d19c232e46ae83731afd1c5e35c84d90e2e0aac65c4717815a01dc2f7803d015e10a442087d90c7a1c544248815014e32e4133837906da306c6ae8d33029a2fba35cc4d9015a17bc053863104ee02bc01e842910921fa4025869b0c0e052c13a829117de31a46ae469b8c0e1ae226cc0a709b21a6c303804b0d730aec13a469b89b218c4670853d007a17bc057842910821f6439f860f0bde029c03b839b07a20a44692460f8c1e32241bf8d148c1f0db41b48c9089b3136415a85c7814e0adc1558bc10296323226cc5ef00ee18c426c8277015e318a26cc5ef00ee18c42e384d918c614f226cc60f092e1362307c5ef007e10a44248815179d171e31880af09ee14f426c8d71009207ec2b88c7289b301246468caf03f632440b2835f02723222233c1b108cb07ec0b040a78c62029c13b853d190611946cd8cec88cb08c43d68ce1198e0eb41b089f0814f02b431880af014e33442f78465085221243f485c719da119c359869b09b21c54378860719060de466384d7176a525ca5244d9814e33442f780af015a1a6c23385c719da18c4232842910821f643078cdf0b4e1694a3386b916d213645b646b984621eb439f8cc7075a0ecc29b89e08d37171c67680af015a029c668863108ca17bc21488410fb2062496987150e7e519c1df8cc688cf02bc0538cd10c6211942f78429107e119c66a848119d1171e1c18cca88cf02b420b807729ba33042438ce8814f183c66f85c7015e02b40539461176a336c01780f719aa119c2f58ce888cf017420b80770b4e16942d484a512922d2c5a692a309b22154426800b08ce1722053c60f19be02bc056841700ee16a467685ed0d6e336c07b8cd5094a25242288bb5014e4a8c3328286814f00bc056805d0c1e337c35b85ed0b8e02bc20b80770b4a16a44a492a3169a2154426800b0b92029c233847519a9183e2d385a508464a1466294b906e233b22e3c5a70b4a04b40958cdf29623312232c03d007e09dc641414d8582170a057c14d015e11941bf8d67297213fc6b945c5899212fc53744d78b46169c39f81b90a711196057814d08ca0e146d64465815e05340a485a70b4a14249738423250a183a057c14d0c62135c23280af192e142465f40af8292169c2d280af0b8e142497385c519d9171e2d385a519a2365c2e2c2bb09de517496740af829208c42d387ad0b4a171466880af1b2d17160a482310b4e1eb42d2850925ce33b4057c423250a4b3c05783ab0bae4b42232c4d7029a02b4a5c8d971956337c2f7803d0b8a052c6a9814917c24b6c23245c5a972181c15d82750096381c24d94ba89af053405684ff0a02325c6688dad0c0e052c26b82bb09be09d42eb850b801a0a2a26bc4d70bd6369a26fc60718bd135e5e6802f02924b6c6a08465a5a60ae40c78715258105360a685cf259e1814701869a829b516c05685a70b4a4b6426f91e5029a4cfc277414d829a2f8428094e917e905360a48e2f01ee109411a8223029a30046508cab023e2694653414d80ba157420b807704aa17c41588153294a4b043f187e90fae229495184350c761bec3e0838506fe0de40a687210faa230c438850b09ae202c2328d6c89bf171c34d84df09f632ac5f08de9056200c402e85c5010206240c795191aa517163f187d72546129407b8dd289bf1a6c03b8caf17ca37bc2f882b10062137c3f187e90fae229495184bf0c75137e5f2805d09be1714040469b8d36386c2808dfc8d37141c27d8e0a8b8f10742d385a5250a52e42e385070c6732fc307c36d1a6d171e6578e1b06de34b228bc84b1025137e6ab8be5038700bc63440af8f3e168c2d387ad25b653da056c60f0c6602b42f785c700a617a499740ad8c62183c31982770386137c05680af173a171a057c27719a605245e9879f0b46169c3d685a51b6e5324a8b8d4525b6063c29c89f30e9252e46dc84d5141627d2056c60f0c6654242e3841503862f4c45888410fb201dc2d185a7015a14e438a82b7256502b620a81c317a622c442487f109be334c318860f0c6609dc057802f0292062496d81570576145c6e583830159145e318860f0c6609dc30382750096300c0ef80ac89bf18c4307863304ee070c5e985171b72106c26f8dcb0c0e1a6c38b800d00a61d0c2e385d7116221043ec86b90de11c5e30786330c6209dc26f8dcb0c0e1a6c28b8db90836070c5e9802f265e171c458884910821fa43ec86b925a6062413a86f10522175ca7d46b983862f4c03b87150e7e4acc15c8d448d37145c6dc84ff0d35137e28b8db90c62183c31982770a02145c6dc81c317a60adc26f45178b4e169471344df883e145c318860f0c6609dc05781c317a600bc5c9859908361ae438a871725a6062422185c7116220fc42488650fe2) (ReplayFast.packedGroup 6 0x32861379046993f01040734a95849207f2137c7a50f3a1824303878304de1a8c54a8c9d053e0adc65085cb091a3a7c9ab906c993b2ff45284a9584de1a8c3d2879d0c0e1e0c54a8c8315412a563518c5f0c0e18242f4915322ee3eac01e8509193a10a483988410c2a0a7c64f426f952a1a7c1378ca1861e2a82137ca950d3e1e943ce86070f0609bc1888bfd053e41bc601929d1e012ff63408a8884df1a7c528829f056e41bc62f860717fa2f8413780451d4e392c1b88e86952b1e943ce86070f062a548b48ca10672320a650c40114d52a568b48a4b056e18c454a92531cf92a566018bfd17c22a5264ecc5f1f56181c8bb8bfd17c20dc48664c4594a20a7c15b8c451fe12ff62e785cd0f4a300c5fe83ef073605041ac4c8388022d1a634cc69061e0c347774c699dce0c448114c038b9a172c6014c6394d610145074c5f809e09ba622c5cb26ae39a2621c05b107e212442092250fd21f646a14c2198420c3c1868f4698433c7c188916898371e946fc82ef07d5300e145801705dd2ff63d28bef87d60fb406082ee952b2a545f2c69f15412a5687690b507ba2a5434f8dc121d92f862e785cb073649a400c835c97bb2f7418782f921692f768b482fd21411e2e12f878a97a7090c9d94bcf8f4a4d9a46cc5e311b12f063dd948c976f17aca3b4bb5898a501a5cec7bf28051ffe1fb87fe972717bc9914b9181f24e825c7c1c526fd150e2b585428b63166c2d84b818f862322438c18110e12db60189248969b51f47014acd854a47a2537c179290d13a638484e89477092ca0f4a0b84964f42458c23f2719105620a88b093f70b2c99b48a9808a22a24fac149159927ce07f926693e3169490c40a7814e33924f0c21b044e048a449c893054e0ad473349bf8a9211ca4d2d20702c9259602181b102c5252630e861f0f6d0e5e37e839691f70b3c30182d6919b16249ef48c58b66501425448a985964a0a43dc1cf0aad01ae035823690e30a041d648458566224a421c24901fa08da13ec61504f91fee3fd90f9070a3e1a3fdc36f06da3f923f8d32d251e180c5fe47518d960d6a3a1c5a901fe08da38cc25f083e18b43aa47178e2e125c240915e8e2f453c24291488ddb166c2cf8b808d7b1af40aa814f13cd1af64e6815314551ae633a80c50b1611ca343cfd120860e148e746118d26179a2e3c0f3098e1a1c25445c38186153c23942f181720bc229fc5a527e9136611f81e684331f0ca1541e19bca5374686414d8f86090c9de943c81ef0e141b88c88815f053405780f71b4d055e36386ec81ef05340578d93029a02bc2d285a90c6203dc0698c1708f649f46c740f7829a08640578c97015a055c01d830b277d02be10c8157015a1ec43cf85a30b5218c40f0805d0a7e02bc01780f70bd61a9c26c8cfb0d3a228c5a88b710d76131403f44d980ee136207bc53f03c21814a30821902ae52e46fb80af015a08d411191e5023e170c25280f70f621e7c2d186311842374c08789af09861abca8045c380ee168c2d492a3169e26843eb810f099e227460085f10c7514fe3188c4289b3184465344358a6e1bc20f0c631188652e4a308be10c0a4cbc0268ba529d203dc5f281e117ad0866a5c80a7046a168c11185a90c6209dc0a480af04325184a8b92db2992279c21a8be117ba049435189bf16a213145b844358c6209dc0c78d531a9e08d411181250d46044c4df42198c6209dc0578157029a029c10c8d4106ea359a10cc2770d360aec0258c170292088c1158d6703fa077c5084157829a029c0ab821902960adc5e6421985224a820c6ca3b146d055e0a68157031a18c429e8ce10b8d06360a680af031a0aaca3e8c96831b0864158818d28c20dfc6b34219844608ac0a481fd046a325c6488c0128c2077c5d8811f12ca329a0abc2af0572325ca308bb0829b18c426c814d02ae0abc10c8c9118020dd406942198572029c318843504ed055e0a680a70c62086413b8157086b052c1ba8bc68433053426c86310432034c6008373182108661bc818b86ea32420abc033015a17bc0578bb718d1053635c86310316338429e812d015e1cfc0a6829109b2029c2e1803d0bde10a442487f10522183c0a583d90312055c10c82b7178d08660ef8369181106361bf8bc683170534053818b191a052c15b8bc083170aac0a6c4d90bde18c40c5803f029a303406980af0852212440a950a829b062c01f84d90bde029c318873f19c214f40578429109220541b6818d2a1630240a68ba4831b062c01f85ef015a18c4670853d015e10a4424881500ee21043ec863b04ce017419d88848317136405685ef014e18c40c58c0104ee052c057803d174a10a442488410fd21f6438b418b814e18c406980af031632340c6814b1781063603b85ef0c62034c01a842910821f6431e8715029201d496d92d2831702b403b85ef0c62034c01a80af085221043ec863d0c761f0442487e9107e21943eb86b9025a1b542cc87191722135c5d8805d2546529421a88850d0e062c0c68513285603cc45c88c50432225429f86bd09c11c6605680770bde18c40698035015e10a442087d90c7a18ec42487e9107e1ae409686d5014e105c0a582bb0e2e2e3c38c87c10b4e16642d48a6d14e61a1c28994eb28551c6643286bd09c21d4447d880a8e2f01dc31e8715297a529235cc4d9015a))) (q (ReplayFast.packedGroup 6 0x15402b8059081a1a5c14780ff073604840928a9f1a1208e410d82490b360fc450d8a93029e06fc9f88194a403050411b4f11a4023c5c78784811e2144fe3b9876f227d4f460ec81d109e54ef60188b6d00ba493a9ddc7c32767066491a8720a743227491292d0a71b17342e58696a6ff06141d653678f8223224c2cc1913094cfe18582f721494cde68490a4a5b71e943ce8786a5b330644c28aa099cf339c408521d848a16d490e8116a5a3186ca2f4be59a5a2f9272dc2651cb6395c1b68e8e84131c7c0f5c1eb041207b238fc6db0f7a200440188bd11a64adc3bd87930e3d4b3e01d826683371c9c46187f9032f066c1058196a583055498541e7841e079a38fc69f0e3d1ffe5a38b3f145e2c343df87fea55b0edc4c5528586762672924c1d10de948ae15a829b1fdd486641783989833306419d832f130d471e8f4832f238d47a64f583c31689471e672915f87862772853d20b22621a7c8974a7194e212f4542508d878a27aa81dc06d051939ae159829b1cb138be7178e6a9e3b02ec0734eefa0623bbc241903e998f331c818848f1ddd386e82383111dd934b66968e1a9dd72cfc25e8b1c9dd307641f84c21984240fc818847f209d386e70d8a669da301c41454ea79cb20a7c7334e87809a03aa735cff705f63bba730c61529fe205e40b863a9c5f0c4417e8ee49383396c73549a9935212f44e04e27a08e0bf47fa4e078486381a60ccc191335381e37e816f0f86381a70dc32b15b9381e2da888b1c071fdc41888bd1c0532be0178cae9c070e5c0ca83710e4137f634f918e9bd31af40b08dcb9b96374e35186a11fc5372e7ea869f1fa537160a989929b83054c36f838c9b771eec36d87209b73364c5514db18fc22e4a425c81b1096495266dccdb0d4236c266dccdb20a536de29a853307a536c634f90449b4f261404e89d89b3701744424d5384a217342e58d529b2f00bc7304d93876e2a426c7c14f1b134c9c2da4d778dfa1c826b8c6150c750576903815c9aaf08b408e4d53824a03fc34b47e78fce01fa557cab10db62aba46ac23b11a92616547833512f509be15b8e7c84db09bc13689849a3f38842da42f181460b62136c26d0bfe181c810830f05e22a82650c15314390bc613685ff0c0e1a84822426d8f4a1e743c182f104d9320e37e8724984330848168485204d3086240849720750bc61878aa1061e3082136c26d20421804650426d8f4a1e743c186031a3e09b4641830f05fa428c18882f11e41320e3d2879d0f06320a653d2f70b690bc62e68ca705e1347e3018c8306220c3c94e8f20998b07341f64cc1a11a0a747684c839542308633d8aa4930b09bc4c28cc11906331482986591841331630191e306ee4502660c5ff0c0e414a641c26f130a3084641865920a5320e3d2879d0f06173430191e319060c3417c8f4f1a1242e2641c6030b9e2a941c1836b0db63f8c87b8aa30792485a610c26f130a17345f282f9184233046344c21861a180c94e8f4e97cb2f945504bfd911a22b43524be594960ccc5474985a2ea180c811426f8b9a26145f2830f05fa09bc3038c2084df26141378be505fa0c3c2e687a50f3a1e0c61086310f561e743a482fd061e0c4434f8bfd04da320c2e885cd168a300c1e183b71e4a429c4f58af701720bc49b688712775320e17e830f062217347868d092129300e5a386db16892ff634f8bfd056a299a5fec2fd061e1a7c84a8c0320c20a7c5fe49858b9a2614662898504de1e743d287831a3e320c6a2c32f1a8710045704d2d865e0ce452a4d1f8c621eac3ce874922ee442c38d8d03968a33961978ade930b09bc672879d0c621eac3038749130a2a84351913106ee475267dca9307ee2a924c2d17722161c6c551426f8b9a26145f2830f05fa09bc610cc691a123fca137c98504de2f942e687a50c1209b46108cfa99ab3c742408f1a98430c3c1888cd51842123478d4cfb85fa0c3c18885cd1a06123467d4d03a13e0bc478d4c9d998e327267eccfd204e12247744cfd893612047754cc7891a12547744c9da052126c7764883910649c42469148930b17344c28c9d198b181c6629022993b261413786310b9a1e943ce8783193a408c634860b05f23fdc66382f0993b0aec1638cfd19393116622915299fb182414887a519fa320c351833b065e463c7618cb9210933f613686090b9a454c8b4848f19aa3c8a64ec5cd19f60b1c3048291076217343518c8322a648ac7528c9d022642941938cb899f72f741788c20930b26141374ce98172039a656ccad06b126164c28ce59542336e3519046998f1e940268cd4930b0a443d2879d0c12181c15d82c704da1e0c6638aa10d4642144c28cda957f1b8c36f8abe99bf468c8e384831ea5329e2e687a519a926162e685e923aa3b0c8c7805b19aa3d1c090810d194e261266dc5cf23aa0dac1c190ed29e63f5266acd0919a1334e09e835899a30fbca0d81d501d5331e3d2879d0c0e1e0c163860905220ec42f49153245645dc752805b22d21a8c0898abd194f1b8c4424c9d85e24ae4622cf2309064582137c26f188a1a7c64e829f15420c3c17e8feb18063fca64ec7a50f3a32745288783061e1814650d019091a4072622c26f19421a8c6538c44998b31a417c8cc19a123fda65cc033195f016ca7f94e100fd329e137902305f23fdc2e68d0918d1) (q (ReplayFast.packedGroup 6 0x226c2bb84030dc60584a518fad0d3e1cec7d4555d8f8a102c993945f82e214b454d4da18486054c2ba8da0a7c74c949994c1b844a0fc2205c9850d32102c2eb85dd0d2e03fc5f28c1b04a24f8a60dcaa30312547c60d53098cf6517a60dcaa3153e2ac454882430d322f9460d84c92a02222c45e898504921f0420585d70bba1a5c07f85e50bc61ecc54c814d153606143a181cb03921bd40924c1b98362a8c8f0c1892a3d306e5518ab11522286c3e089850816175c34c85dd0d2e03fc3d28a99261255ac1fa8a9b152610dc1a78c1b0969102eaae8aa31b7a2a445588a9f2aee4d3c551955d1b7a2a445588a9f2aee2a9433d80570dfa102c3e086850dd62a6436c857f2ab238ac8f088b9112a16243a68a9caaef2a8caae8dbd15221bf40b78a1b2aee2a9411d87c10f4a1e7454c81512a92542aabbc6fd02de08ec3e08a990db20544a854ab18992381a510c62508ad287650e8ab12612288250ec2431782546c50e55758df62a6aab9c0a105ad55c612f8263075155be3378d08aa37100ca8d41e784764ccc44588890fee49d40f38194aa3715f436d951aaabb1e94aae8aa3153255ac54d556d8b1a1e1aab5c7c10312547c0a986df285652bc4618243047621e454f8a1b287a134c26a8a9d0b1221eaab2c61d0cc5557e33d9144aabb55742948a9eaabb06144c281072aba0a445518a990992557c92183472ac955a605082d8aacf1f1436c85752ab21c8c3c9869f0ee9559612187c50b6a222c45e882d0312547cab1c1530dbe2f4c6c48723071655860b6924eaabf557454c8aa300ae1bc40a986df130a0ec414882430f8a041c3d585b517a63624445816d105a22f4391869f249e0e2c1a383af0576415a927c031249e2db2aaec69917c94c26121814f264e15dc97a820f2611184634a8610930b1a644c2555b8dbe3e72aacc7bb0db21c82aabcf9b0d3e3e62aaac4031435554e0aa80cd1dc505ce45e81730daa50aaaa8c1530dbe542a6c7c16f04860ed46c7554f9382371a90cd21911715536024815eaa971e943ce8782a98b156c54e4caf82de531441a8caf19054f9694d81209383098c21186d10bcd1fee41a942527ca320a369c7fb138105ce37f81730f4a1eac43b88310da54c9e1218151264e4bd20a6c171029a50ac2808d888a8b1d4c0e285448da714549fd84d3068e1b4a393c6c50de11c8e393878f0e45552636a8782912721144494ae395c62b82a96cad50656297a713d52d1c4d550e3df9542aa8f041411b5545847e258aa44c7c30dbe15cca4455438af216b2aa0c09f024154fe36f8aaeaa7b15e4a9dc7c30db616b44458889117a226c3908793256d015ea8e8056aa7302f41775537a80a2e42a9ad2c30ab554ce5528ae1065629aa9dbcb8f276e2e42a98c55b044a149aa96c30b2a5954be1958a6907b2100436d83c322192b8e36d86e315c554b685a82f7208d1dee3dd877b0e4d54ae56d832b14c954a625e88c4a7af4f5c3bc439387260ca299bc0d1266d549e4e9832b13b95496534832b15bd548e68482ef017a0472a90c2ab052639eaa8fc3c313b15226a4485acaa3b1944355551ba7fe1e4ca4c55198f765462989d357262554662bc824329d5484615b829d05523fba412c7bb0db22092402c0d1080a05444024e2fa42238baa8ac6530d552f061218bc10db21e4c5ce5513897a2642a88c58b2695517e3e186db0af21c843c987748ef7517c3bd550ba95a1c82a7bc57b29ed2016340858503d620143bd55018f8616d2a7ec88b10de1432a7dd3270b5d53e62bb824107861f0ca7b810d276153de0a783c30f8652946c44337866e53dc4bd832b130d53de4b78337a9ee0cdc1988a8ea9ef292c1968a54a9e306141d754eba7ae528aa72c09f1025532645e8d76a54f05cc28a505587023c7a458c57d1162100c9534a39829e054c51c4ca1829e3282657ccaf1b111fee15b82a90ff6532482a4e5b80ba51a4633807e9383396c4e054e39e8a1c6c7a454c986e20e1480352d190964b42a62c16f0f825094a1686a30ff2230c64154bd89aa14520ccd24b033152ee2948a9aa94b083c4675497a9362ceaa3bd477056e0aac731548d82de0e5aa43c5590aa6074c9615477a08a0aa4760530d829e4c32a2fc89b117520d61218834a8bb1f142da541f8ace2ce2a03c7c50b591fee3fd8f62a61b08ec98681949067161c2ac439990660e6299bc14f03d509b64f5832f13b9015e2e9826d17ca4b64050805705ee0c2c18385cd266e0482a01c7e717b14fd69038186a7e30f9411b53878dfa0ef43924bfd8f8a2ff42da405780ae2a82412c57f0ef50cfe2bc8ab080af174c136826525b22f94050865905b2015c19f83cd13b10cfe2e98be525b202846a9826d04ca015c54f80a10cb20b6416982790f8a0cfc1d889d915462a442978a9b15320e6436f882f117250aa409c0ff26350cfe1e389d880b300c4a624057a5b22f94050865900ae204c02c833e90271a843518ece867f2f9496c80a11aa62a7a02cc5d317ca4b6413682650142196416982d900b20ec43e2938702de2a4202cc3b10142354c32c85cd0b961e941cd8a9f0d2e1f1407f8121024a342410d824907e2286c549814f07ea47c45e940578ba609b413292d917ca028432c82d907620b4c6a98107052217342f485cb0f4a00c4133881310221aec412807f067e) (ReplayFast.packedGroup 6 0x3d4a6c9c69901620cbc56d8ae1238e0cbc26495431116222445e889b2ace2b52545c4c9151523fe121857711fe054497a9327061a2224107927503c932bea1e84d3245e4bba641c1710df60f0caa84c51897e116c8db4c4d8db22ed23fdc23b0ff5306e60d830f05f2427260dd09505fa442a5f7c2fd1fe52a6e9078f00919f15ec4674a8b8486540444588bd0f8a32ba47fd327041e0544985483582de1bf470141ebaa021bec71040b183d602c43a0c65b0d5504263df8da08163042429a80b08213042455141c784be09741674109953e04249b181ea821307ac54c87410d22071c0848a9112261bf4a4441c7953204243e1868f0d221a3402b87a5151e24144838a970bce244c0e38573291216b437d8887153621645458b911539071e08495330aea54ec0e38cfa8e8302c40f58a9900ae1d04347868d0f4a1eac41a83b11b264db4ab88871120e286c53785e711fe47d496081bf152520d65f78a1b0dbe1f0c41a92f497df1a3c34687a50f5605e41e383ab2ae20d1c50d86df0f86055497a888b120e20b42f388ff07111d063e186df0212292c50d92f50e8220d644594c915211d0636f87c30d1a015c3d2815525ea222c4828907105a22f497f872311fe0aac1c641098782292a058c9d915464784058810903d620d402b944b0b1a1bbca9f936307b21d0241ac0b102124d3c54c953f154a25ec12087bb02a652bca5d4741a2664514246849508f6447478c9331225105ce2eb85dd0d2d042650d8ca102c2547c0b980b103d61a443468bef07a60424a25858708da3e4c54b845b153904265f783d315320cdc65081612a3e3134628823b03d61a4402b87a5151e24144838a97152225ec07c92ff0dbe05bc41a819502123e5436387f31526044c08887df1c923b5c0de809b0e820fc25f7c1612a3e05cc05881eb00ae2fbc650944b0b0e1a34348846d0f4a24144838a97153a4bfc22d88ff1f452fbe65081eb12f61e943468057120a241c97f8691152e16840e38a93021205c4a5d417383d61a3c34680570f4a547c0b08ca10dde54fc7d68f9d19f60f4c0e3955502e507ae0f58aa0976b05bc37e950a8163276455180b1153d24460c883aa81632444058951f03d6015c5508905120e1a4497f8a9715321f0c12186df02a652bc54d8a8b153a157c999888b110e1fdc45e887d032a1c84107879326f92a2e27289f0943b49fc0768045024124460f5951f12222a8454886911c0e244e25e8a9687c31ecc3d287b10f564bfc918826104c60f82488c1eb0f86547c02b87a5154224144838a1b0d1a4bfc0a788ff03cf15ec0f348ff87ea071c54940b181622a7a47ed3632a65235e1d583a903020a2a0e3c34f17dd02c60588dbd03d62a849b181c6906b05846508f9c838f090ca998a990db215d42d8888b117a1c8c31886aa816307ac550868d0162015c3d2883526c602c412481c6906b54fc377951f0f8628740b08ca119f63e741ec80a10cbe048494d8d0905a60e6c1f54831845a04920e3c0b10d1e4c4c02b81c68ff7053ca564541845a048a1f0cc1b075d071e29c868f0d1a1eac0c283af04c627046e3841f268e4bfc21e844b01f60d4401480db024105ce48889130bcd02c6058897a81e7090ca8092f70ff502c655189d901622a7c121833703d62a843488a97098a540444588bd01e636f43fd8a9081e7547c6d389d8816325ec54f87c304860ec42cd8337052207ac02b868515421a4454b80f3098a2ed4a80888b110e1fdc41888bd10b212a49068835081a24144838a9125fe05bc37e942502e60e5c64188d7032a1f7c44a9469025602c41f08541109a071a41ac2432a02222c3e188ff11fa2a2c97f883502e64b4246bca9911ae2a42906c3b11b4f2a7ca038a1b03d62a843488a97098a015c6d381eb15421a443e182430f4a1a14a80888b110e21bc45e885928be33ec54780f115322a5c0a986df029a2ed42548a9b08b210b46e3951109a64834286545f848654044438859111622f441687c3151e2a6454b80f102a61b7c0a68dc109522f4c3918b6d0a2e51a26d3c68d0f4a0734a0d83ed04c20bbc1a78da6a80f07ac550869115322a5c26294f882130fd408447fb8f861fea6d3c02325fd235e0b7932688171eec20541eb91ae07ac29a89d89aef4ccc9ff888b11121e4c45e889b0e3a1a7ca5148d783d6276429b88d7153d26163d2879d2a91235e54c8aa30f8a1b7c2649407118635dc0f589d91546235c4c2824d0d322f946d3805702f206ec9cd82d90c621c742979574a80f223c2b994069aef2a446c98d7691af1a645f283b1078e1c8437e8a90881708fca8d41eb881614cc0f544d98bbe1a5a0f5ca99153e090c34c8be503d613243e285b511161fdc4c2840b00ae054c26c83b12aee064c03a866104920b6494d939b269207f226cca9902a62a7c12184c90f8a16d444587f70816517c0ca41eb94362a7c12187c50312261454c81510aee4bd444588890fee49d4ab5816111ae13640f5820f0192064c03a812091af090c2bb87c525ea222493a81512aba4a5454983b51522241c4828a8f110e2164445886f0816015c3d2835f06ee1434269957711ae2a5c34a86930bce1b9c1a78f8a91af10343e284c301f24e7c46b8459037a0704a625577a8be102a94ac1bf07ea4a52ab5ca9f14362a640a8840b03122a943e292f51112))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0a26ccec10d423b3a1ccc0950242035c27482bf07324a7c18e4399a6c6112426c84e90586097c1c68831024202543d2879d0f563394409801907321e0c962840b8d8e0d621ccc7ab012a048441884e904be0b0c9b1844909b2339415f827901ae037c1c686590f3a1ecc3d887a5129218c451083990815339643883ab069a4dca205c0950242037c909881301fa04941288ce5168a102c59f4ce5a426369c881439989b202549bd87a50f560c741f6866f0d2e3e4c4e085e726ea149c7d1825125a242746729367168213241cc44d988421364780c0ff0969339657a941d099244c2274c0950242037c1c688310892113c32c879d0f661ec43d2894926c628843d594071e0209741648319075a0fbc90984e904e6339485786a12202517e58683f5145d440623d9100a15f446c23b912689d3025407f9375096a094421093730c2213a429c4f01812a1e743d987b10f4a25249b18f011b25235646a820f215d50963e18b3ea83b19ec57d540781fa01ca780c2cf012a048441884490cb21e743d987b10f4a252451087ab0d2603fc25a807308420f4c78083aea7ef1e941f6929ea7ab184c5db53bb80ba4df60189250999b33344f5533780da204a986c23f04862732985c2c3299d4c16880910b090243f2968cb47080628ba94fc66f05e548c612480df0239483e00f835a9aaf08746ab520d8036005c0068281243601ca8f0d4cf05ad471e1b490c0a2532d1c51783fd1619448e8868f8d06e242f2857d30d02e22cca84ec9cd080627ba7fccfc51faa12047d94fa390e223627c9d2131f2621c49fb4f9392860f0c4774f0184c6179c1a89372906308744184eeb93d208ec5164e2787a60aec1d74e2184d6182a701c26104ba0c7a6dec32107da0bca2ecc1390bb12886a72853526c636845104da78d42442a6d0ceeb099212fc58d4a21a6c6539426c8095024203741268a21024a1e743d987b10f4a252434b85e1288208b4337865902e628ec98281390de242fa51dc09505920c72510d4e5049a049407e8a3b2a12288445d4d938d2e3516337831c9a870f1c0bc936d03762be609c8e3087332d145a08b3514622be43e2823f073117662ec944099cb44c48898ae38902448a2ecc5e306b113662ec84d894771ecc3d287b10f3a28ea409c7b30f4a1ec43ce881295171b8c66f4a638cda11c2530cb3f2a7a2d1a51dc2d905a60f1c40949718d8e4a7a47fc7b30f620cae05b80b5046d053626584bd12e1025604a8337029a14d404a8be5012a053402b954124fe02c4126809f0d1a548ca728e272a5623fc19584bd15a522ee22b852f0881025605893631832053429a809490274b341474095829a027412687ab012a204c1e381792ae20eac48b8a3a88172d1c2058a2e9027025456f8095029a027456d881315860edc37e8ad326c62b7426188ba947706ec09c812502420124a2048fd8e9a525a34cc61d0c4e0b5a04ac14d013a204c0a6936301620cbc02b80950d2e19bc2ee9363168a02c402b8b290de21b7c34c831105fa0c2c781929b1ff1025604e861d0c4e025416948bba9122b52412d48913251ff60f780ea829b02c40a6826d029a02c49b19526871b086c9ea43398cda49ca0a6c33917ca0ce445d814d104a092402b87a50f3a1e0c37885d70bba4dd434b414d829a0ce451c80b1071a1a145a291c7145e2ca41ff86df01a2160499b88d510021ff410a87f7105a22f441081971b821c8c03a826505ee18c41698279065122ee19c80b1029a2d1c2008c030dde1a048bb4339867222ec0584339904a23f419c883504921a3434880b1071a0caca0e936314ba54ac25e8bdc8a8724e425e892a867323f434880b1071a0cac41293632a5a283c52e85432a560f0c19c454382a208ec195944b0b0e157453180d10382116c0f287fd10fa150c2948a609237012463080ea812b488c94d8095024123fe25e8a5c91fb23f4058838d0dde4d8ca9748d1aae2246a402c7bb0af24cca1c6c38d029a2b72213c4bd0b5d0e3656f8805104a0e340838a23084e2b6c41ac58d2895109e56a82430d222b4c25e9501111622f443787f70f861a141e18153106a320c36f819715861c8c15b8426871b08ec34880b115a603444688adb289615742c38ad515b205440e0845b03ca1ff443e88910f1a1e4c1e183ff0dbe0e32468c0d10d222b4c11d84bd29ed2016058880511774d8ca924541843a1502402c8fd0d1a2014348882501621e7445d8ad315b6288c1288681147650742368ad908b642bc17c9160917702c457186811a865462402c0b111fa20149b1952c900b1eec36c88049057256c19689dc904b02c460c9363066d079e0a781e6900715dca7d46998162015c6d0438d829e08ec390950b118622ec10788031056078c184838c8cfb05bc37e82430db6381c08993ba86731f0c47f414d81620cbc33e814d0cfe0ce49a78a2286732b540a881dd02c20ffc7d5414d81621a648e380b1065e2b6c56f833b06722b5441280b1065e2b7c56d82430f820cec19c86850cfe1324a2e8bfd111621bc45e814d084f2b5c2b982430dbe054ca7d8bd30a1e143410a842709a6396c6e388c5086e2b4a412ca8b158519f60588ce501620cbc6c98ae10d322b545718825238e19f2412cd45016119f633e87c1065e209446888bd0a5250ac56b4da1a1760bdc17d90572536) (ReplayFast.packedGroup 6 0x38406c84cb2a0203cc44588892a5e22f444d88711f46486c01483ab19ca0d34a4c84cb0b5654cc9848a61266f0fdc586520f81924cda8f0c1bd09d2524c0f391f917aa1fec04a87ab23c2038406c953f100a483c4388fa324360eac6729499863a09ac84e520f83ce1fec0de82430f86262c37e816f01e6554490589b089d31fec0f38bd504860254a56951b0996540444687ef019206f48fc83b107a6526456e80f1022e01d444588bd1112226c90780e101b254b43e187a50f3a1e0c3c386d528fa07cc0fc942b09d22ccc21b8456a9330254a5681bd0ff6079c5ea82432a36132ca80888b117a222444d888d0fde0f4c907833507621e943ce87830f0e1b540fd872329322b52907c4cb01b20ec42d580c90f4a54cc9848add14c203c41fb8117161a01d40e6920f2835546ea5683b103ce2f5412187fb100a266c98e9501111622f43d2879d0f061e1c36a81fb0e46264ca4cc69f02a63f52402c2430f86266c4cf86db100a19ec2bc949911121e4ca7bc89b0ee952b63fd81e717aa03248f09337aa7a132c12194f6a3c3079c06487fb17aa478498ec4c91335478612194f712c535163e1953d2a3654ca47fc8ff25960b5c00c878a94771ecc3d89337263a0a3a274c7a50f3a1e0c3d987b10f560f4c90d8237020a01a403191e109d20b4a468c6ab25911fee0f392c9049f06f435541eb97be0c720f1c1392a9906f651d863103ce1eac32f91f925921fec0f583b707862f54051952f10e229bc13c81bd049e48e20ded2c9012a47e41e18bd50f560edc468952f02f223fca9e80c90d0a1f0c122872515ba132c078852f2a461bec2da888b110e222445e882124ea1c74194837d06ee300c16d81e3037a06fc95e8b0c8e4b0f0c5ea852f2a46133c19a82450f861bec2da888b117a1c7436f8ad483d7197c3fd81e725921c940f58d1f8a6a48e20f5c2450cbe18c426581eb0a5e2cca0f5c7c303d51c9604a81e71476197c96487fb1a3e47e432c86310f563514ab888710e4a038406c824b1f46486c014861107560414a56472597aa090496486310e4935165ea8241259254c4a0e86ef2a661eec36d91452a563512a98cbd504824b24392d53d029e1c94703c5291665364e637954c8e4b1bec0b881950ff2230c39287230f8254c26a2caf70dfa05bcaa88b289a3f197c3188bd52472347c59986590c3a1eac6c984cb1c0e54ba3fdc1e70cbe47e432c8a3b012a1eac3fd92ad2a7e55c44388a6f02f24db412780a313360afc91c88ff1a8a258a9c2c52f1329351630e87ab2ae23514412c23f01920d3c4c784c90af60fd49c247fb83ce197c96487fb0a6a48e4297882491ff03649c492ca8ff723fc0f3865f17aa28ec31887fb17fb14a44ca47fba5921bec0b887fb133523fe0f3865f2472079c32f8bd5259223fc32c8a3b0c3a18c404a86850f56553c4cd82430e3e1bec39288c3111e2ff435085b4aa9f26546c9d37f24860afc6c98693086e553a47fc1e70cbe28ec9648bd511fe48e4318899b13161bf40b787fb8ff650744cf86ef1366557a47fc65f0c621a1447f555d88aa0b3a47fc2431336262c70386a117f9093e3d588712ae229bc0bc936d049e0b1447f81bb009204e49c48164aa930514279553f933a0f0c4ad552faa5e2bda956d2ad133954f6517953b866a288aa99cb47066a2b82a95c3352a5535166a285e6aa5f0cd45614a3b8cbe28ea4d9c6db0dbe26ca985c21b0b7528ee1d8863103ce4b2451d852f0a6a48e43e18825048a54ba5fec4c917f928ee0f391f90cb24c2c51d55318dbe2ca238fc7c1133507b64b189930d7a267c11d858308061c7c0f6552f96661bec39288c3111e132c2da552d927a0cd448a4825932a1bec4cd84c9104954ae33d8ae08ff71f044b187fb0e49548e5998994a473548c4cc4b3395ae0cd45994d1f8f86090c91c86fb0226347aa91d523167d4b264ce92c91689523ea47808097ab27ac5ea895aaa470cd456d551983121af2a85c01300420392985c3d30f3a1ecc3d887a512921eac130866f01724a7c2f3834f27ee089498554fb887601caa42c00d2909079e05081e6a9931e943d59530a98b44cc7ca8383220552ee3dd8b428687017c1a154af829e3e529ebc57d27ad52b63d987b1027a4802a0ec7a50f3a55b278ad1411e2a126c88c524983aa49229aec0c1253d44a69ae8328a2031a848ef4d53945a2c2c1fe8b42944343bc1b390488d334074862836f22d50e6609d815e83cf4d8c51080950f4a0e6434c812126f620c41c680df01ae079c16c949305ae47a4135831907de517c881910b1aa6298c8804d538f56354c43888d907561844013835a9aa7204c21d950908ad079e1d880950242035c06f93630732354c1c688310d3228841e9920f03ce1e943ce87ab07de0c748948e271f271e0c274c6c709d1079e0f394251689079e4f58a2f03ce2cfa34cc39926c6288404a87ab02424dec41880df01ae354ca0e869905b2524c853826b1f26484c34983ab1b4252fca4b83751b95354e1c6883102421ecc1288d530a5204943a191e501fa115ca51c6250881525e8b4869f22cd507604a839902420e3406b8a2107a6483c06f88310f560c7471394bf26cf1af46e5520f86324fdc1cd82d2a15f037c190509d8f4a1e74378878299cb4f24907929e89d31e943ce84df0f05136626c86a30d3e)) (q (ReplayFast.packedGroup 6 0x149c56c8437171e2b4a1c4c24109965404445882d0ed2077417a87a507b607341f6834707122ca41e186df02a60e2c132832487130f0c1209501111622f441687c329561b7c0a9872307120e2c5e9840710722db218dc1c503ce2f54964831b072654cc3dd82410fdd0e4e12087fb25910c6e0f38bd5038a4b2491c831b2a6647a41c9933717822ca21c9c1e7012a16d45ea81c524724b24077831b2a6647a433e88010f4a07341f6834d072608140b1846184d20c921c9c1e7012a16d45ea81c524724b24077831b2a6647a43d281cd07da0d1c36d87c304821574999888b105a0c94132838b02a62ca218dc241099e54cca80888b111222f444d83c32ace52aa0e2c0950b6a03bc0f3877b038a48e4125810b0b1a080c10281c9042b4d740b18269063507160f3899b03ce1e7404a85b501de4b24a9f877b104a263c5ea871f1562200412182f505221e9434287ab09925404443898711ce20840e282050f0a48140a494f507560ebc6c48e2704f2085489441c584861324a80888710fa208444588bd10de15742c588051326265c36f81530a1e52240e287530e46362446a85ef0a8e08540b683dd08c20e4a412cbd50e3e0bd414887a5039a0fb41a384c9100b090ca80888b117a20b4ab189928ef7079c4cd80ef0b6a079c964953f100a48e4505899f104a263c1fb899f132e1b6c33d856d0ef61a8c8b4482581de16d40f38095259254fc40292391416092c5ea88251002267c36d87a5039a506c17283ed03fa19bc1a686ef02c611cc028867b19bd20164028bd4904b267c3d286fd1b7622e44178cc5291916d607781e70f3a4b245ea85b5116223f40b08b292a7a23fc0a780cd104a3b6a47fc3c3247250949d8811329f123f60f38bd50b6a03bca9e814f02c213340668eda9163079c2da92c901de22c4a9986db2a7a05843779553165122c696495332a7a1b6c0b086ef2aa652aa2dac1e71336079c45882910b69235636f87f7105a22f40ca81971b82558439145b597aa54fc27492c90e3e16d44b1814f09d24b2438f86852472264c9d8857725ea4c9c36f8c831116222410a820f132a21bc45e927527861434391802d09a61a8c72d8dc7118a10dc4c848c18cf61de2458c0ef03ce4b245ea880107a622c45ea83bd02c2546476b953d022252ba458c1e72592200427483bd0dfa05bc38f9551132522b621b8526900354bc4c546a587ea0fdc51941ed87ee2c3a0dec04101c9045616c839f05a503be9b180ef03ce347c35280ef03ce07b4964923917aa4d3c0de8115099a20020dec1ed0f3a079c07792390d4a092c2dd81fb269e2f5496481bd0dde26cc4cd86a31b8a3f92446c4c116b5209626683c302260904a9e814f032e1fcc3fa887324ea20942dd8529043632bca9148258aba161c0f281c116751ffe0b9938d0de11a960f386a501de347a352c0ef03ce07b491c941d03ce2f5435280ef24721ffc12092c9100354cc3dd87ef8fde2ca23ffc1e717aa4b24352824101de48e43fdc7c10ff51a960f3953f13364b244cf86db0e3e1a14352869f0dde4752392c37f1fad1a9636d8723118222b433d86a483db079c07781ed0e4a2f54a9e814f0ffe48e412080c90f4a1e743c387830aba161c36a8b29167607049e1880110de143429492ee8fff079c07792c917aa1c9491c87c104821feea5587ef9906381a392c1e701de4b2491c871f17aa13a42dac99319062ff2274c23b12c5082645c8dba83db079c07792c903da48e40648bd5041254cc96883c32a7a053c2c2852911a908261e195332a7a053c2c2820883db079c96480c92a7e2f540f6899a8413100c10444c381720c72194c3b715f5093e3a68b0884170914a8041179f1a42f41b6900a81e7149c29c40ef849e1fec3e181bd0192079c04a87b30f6203cc8fc820b2926130c08b80e101b2091c4128175099601d40468029243a072407741178986132c2618245041603cc3fd87c30b5606f406486850f5616d43928887111a20843f784e9076e28bc56e952f01e229bc08b827900ea0ca445882db2a661ffc9688c030afa23f49ff48b18f564db404a82d904d623fa392c0f3098654f410587fb0f8606f40f380950f56028c16c826b09d20edc392952f0e361a7c9b688b12a6623fe0c8954a89d302540de820b01e6028c16c826b09861fec3d591e109d254bcaa5819126d9130e0de820b03ce03cc8fc80950986028c412c0e1292603640ba87b30f6223fa261c1bd0416524c0f380f323f202543d5898515f24ab49b6899b12c6130c41289910c22028c13582d895f3079c07995450ff61f0c2da888924ea261410581bd012a1e943d592ad12c6028c16c83191326350c2bb929504360fbc4c74985837a082c0f389852416266a4c2c1e71336079c07995450ff61f0c2da81bd04161eac4c2898b12c64db44c9815515f2555a105c0f30ff60ec41e3820b2a5e478637e82450f86132c2da888b117a1c8436f8a61a9562ca2274c2451a89082e0f3931d01e61fec0f38a61078e262c37e83b1041652244d8420b878e262c1d887c30f4a13a446188b9111e20bca2e820b072e33161a38349198a263a274c3c713161bf41d884e894c31fec0f380f32a8a0f1c4c583b10f8616d44c2c6fd111622f4274cdbb0e4226144cf40f38ff606f40f380950f562f548fc824309d2524c8f083c3241e) (q (ReplayFast.packedGroup 6 0x18428f0c4110e0e1eda618c24100f630c28eec0c5284146163ce84b8a2731f4434885bb043e12e263cc01118f144a68f5828ea23b44741c2836f1f0144767ad83711ffd44563658356a17b3f7c7dd847f1f99427636686c90f6d205e30a8816a103188c146507f8d861b043db50678c0e1bca829c74d0ad21dd2825c3ed028e1d943af84eca07305440ca924b0a291c0638187010bcd40ae1e5935a9fdf192432a87548f031f1c3c04fd98d221f2412493549f8f03fc9a989f2810b13ac2ad4083810a00040414f5f9ebe299a530ca6113253e5e31487b69f270edc4004f5f94aa0cd44b74f3d85260a9c8334f3987ee2c12793c6e30ad245ca775c17903753b9636284ec94e329c48d04ed795464a145a24ed18f4a1e643544ec78c8a19443aa4eb981920c82756d34f099226f2327c64f0c861d52753c17907b1194e32386530ea902be05781fe9d331f343574b0380ba1a7c2f582b7280528a65148b0307fa2c8252dca0f14d60ff452d4e7b8f8a1efc5a34805900a2992733c29b056a41c272cc29b056a420a34bc66f0d2d282e2fe8a0a907307ec41c4e518f8652ea274c24109d1389e3e0942490671d644194e1b8eb25442703c71126fd37163168ed09a3f49c468f848d092a11ec7934d779aee37066e0848d092a3c3a6e0cf130936444a6bbd1312236123c78b4d4588f644425fec4550d550bfe5fe82fe9a8719b42364d1f9a3e11f424791849a3f3cbc23b8f3c97fb0c5c18183131dc90bfe5fe8ee705fe3bf25fec31517f93396032893a99af1e943d58527044a155a662c56f0af62daa538d1dd09fe3f92458ca7111623d9a538c4fd0a123d7a2e2c5c514e132e6128928a995f054422d84d51f8d329e3138288980719bc1904803847e05444014bfd860a0c5c7f94bd384c2097418e4b3b864e239a599c17526052c2690895211d4d1a5e313869695f31d1c22b4ab19f1e3e7427e8f9687770eec54848fd956223f47338e590546397247ec8fd055e0a5473d48fd91fa3a62558cab105720a841568fee95632ac47f482a520252ac6158829720cd29be75b8477091a3ae2505c5f50bde414a4d9c477091a40fa4c2c5f10bee17f48cf493f88ee420249dc627051523fe8238481207123f614c8e6e91cf0a9465c48d591aa142427f913891ab44742809114916722cc7268e5109fa395a459c8b30a1213fc76348b39d6a140475648b189fe412a41cc049073120b60088cd6904b40ac7ad85012065208619989dc900b2cfc1998ada8ff71a4c9328f0084e712ac13947ef80ba016c83f477b8da25522391c03b1c991be62fa92888b6b16d4516467d9c360c2c7a383091c3516d658583f9153d151e9868eea89333d1c8b483012169118e009802101d5109e7ec84fd1f6d0e5637e83948727097c12e82d487170284167434381c20c9218dc61b06850866134809905b101e69b1807881df1f0c653821880f301e429a80ee83cf54cc201953c81df079c3ce8079259203bc04a87a524721f0c1c9824506360e2c21382470f061e1c19084cb0daa157420385b302f605e44459523100222f41db8218884f079c9648393063648e4a9e9505037e0fd49608a60871748e412295332a0a0fdc3a7838b14c1101e3d987b10cde0bcc9ae80bd046d0f8e1cb820f07c50c6e03c81e723f202540778e03084e101c192832104d209ac172831b213a1e943ce87830f661ec436383ed0436089c0e889a50052023496f431b812a03bc70181e70f3a01e48fc8427080e0c84172832504d205d4337826b0f4a1e0c8f382c708c60fb411381d1005201cc312831a88c71e743d28f92884f1e943d887ab048e0734a0d81fd07da0b940ad8159271205d42139422880f079c03c839323f2025407787ab080e118c9b6887106420d3c701846119c9118e0f392c92472091440083b71a89101e0f392c924720e4c12283b11a890e4e0f3879d00f248e407780950f661e943d88393080e267c23182470f0e0c9419086b90cde0bcc9ae9509017a4ba411b8179033e4ab4788446383ce4b244c7896307ea06fc9608992880f079c03c898f24724b241fb874f080e232c95b85751325101e4c787c30b361a1420486fb27090e4e0f38079247247e404a80ef1c061ecc3d287b10f560e4c4cf8407048e0734a0d81fd07da0b940ad815902ea4e2411b842780d2040c537817306b1101e96486db24721f0caa289630afa100c6bb899a8727079c3ce807925921f0c8fc809501de380c3d287ab0f061e1c19283210daa1574134826b07265514999888b117a109c203936d10e24f22203d2c9255a101a213c3b1078e101e39086fd10010e4e3d2879d0f065064363909c87171b642ba93fe82873ce40a188b3093a12648c2438997225014213431b8bce1e743d287870d8e4f342c84215a5563c4c0868e94838b116c79b416d8806267a03cd36300f105ae9238dc68217017c13f407981de079c04a87b30f6216d49648bd5038a0c6c03c92390496042c2c6820523fa080c903821480f3090414887ab0f86132ca80888b110e21bc45e887d07860e241c5893f12762ca436f8153291215cc3918d8917a61e4c37c850f0a1a083c0b5816d00f217bc269863b13e2227459d87d508c6151a1c5c3c30482132ca80888710fa222c43787c3066a52ac56486df02a6320c2b98d89166614340b484d313e2) (ReplayFast.packedGroup 6 0x9424685491c0a00945f9848f091a30d4129859703f635f41c18c7a84a715244f885f925c614bc22a8033007a05845d440258a52094a009c013004a057a13dc00f18c1094e2a4825304f6094c5f9806709a215241cb82df0a421084235828685bf4cd42278e010a0231da143c4370a5a13440338bf30b4216742cf8d9f1b2a361c22a86b70a022f2c62d805d0862215442887e90fb6138c0998d1904c61994293822d02fe12e40249565182a0a449ae427b8a42108426880670b42166c238927312962d6c00784cd0856269c6cf8455089219946ab852684a70e5c29084d100ce2fcc297852d0cfe153c2a6854908421e442cf859b086e371c933822d0a4e1c2438692e10bce004c129826312ae23844788919123e10ac1f886dd0dae232467c8d87124a09ec92a82df050d19fe0338471001e10ac939867f18290e5e2a48529072d19fe24a8da48ccb187c38485e6872f14b42d0859b169e13445f9820d042e1e445b9852f086e27f46e38afd270e0ef446188b90ff220bc0ca8371072d148629084690a5217262d0859b1635148629084d11c3e113c6d28bf30a5216742cd8b6b0b22123c2848c3503f631ea290c4d100ce14842e491e5089e125461745c98a5216742cd858f0b22123424a867f099a3ab460a80df15651486338859d0b3614a45c290870b1d13465f985990c62217c34e848d0b9219944278b9b08f612546c68c15017621846ca84d10dda147c29086710cda1edc2db84370b4216642cd8b5b0a5a22bc5a789c30db22d7a290c52101762e6c2cc927324ca12b42a7823703f203a40728e2505ea012c5e5881119291bb66c680bb10c23654431927324ca12ac2cf859b16f62d945bf86ed0d4e1b643e48b8296f7167c2dc85b70b122e7c3538c5b0a022d9a431c5a10b3e166c2ea866d10c611a42208b530b125212431c59d0b3e166c5bc941d16f5218628c8549137e177427644d1891a1a7408385a10b36218c433886109a1218e35b859d0b3e4b042718501025251b462d484f88861722332c5c90886217c2468d990922217a2e4c85f091a1724a01885f0b92019c31bc491092a4cbc0268c288b932fcc42f848d00ce17246c3849517cd172642f869d08f62fcc24685ed00ce16842cd84170c264d4c428884f0fae21343ed8863113a134431b8495020e17245f38d951b1a305405d93cc8b9317b45f38d8d182a1524a3f877b26fe199468c86d704b617225f3d33523ca54245f34bff809a02ec0724b638b3a167c5b14be797f20e145ff4bc5892630d242fc85f00ce2ebea8491e528b632dc5f38c35021e2fb242fcda5091e36945f985ed10be13f497192c10066219c5f6884d26a6112c6e1485f90be11dc6f0485f891611647028e15264e15242ee92d5276231ea305c5290881019e033860917e6182c42f8c9a8ddb16842cf859b16a61bb43488e9890bf1a742d0859b08a22f145d7811310be13425e2c69d061620441c08bc4902316842cd811310222db264dc609196e0e046be4be78b3e11442218bed1b8600c41588e5a90bf217c3eb93530886326a305c0670c02182c6178601092a387a305c0670c1218046598e1f17e6182c2488e0f03f60e1463b460b80ce013430486011966387c2e68bf30b4216742cf859b0d42182c072810709a2217c432838518ee124423d8e0f1bb651fc9398e0129ca1adc271812902bd182e05d847b1bb5019e2e68bf30b42166c03393c31b4a125423d8c151b1a02eca3f927324ca36542a78cbd10ce21843058d9f0c0632546d586a109a1182e5f980672786369424a8c150b9a11ec6c6947f1b2a02ec93992650a9e32f46e4886710c216842cd86310d3a182c268804b17cd4f366e492c101ca14049e64dab820e02ec6e48dab01c950762db86a6a80712446cc53ff85ea03a29e6c04918b54f0e0338d991c5712446d245178a2e4d4a033c0671c554c1e2468e149c5712342458e1480cf123c7158bf30ba617442e685e90b324c1c9e184fd25c64b040158033007a219c4269353091a11dc63d8dc317462fb46f081fb00ce02ec9398029026a38929e1c55d0b9a123423b9326a60f123461a4b9f809216640728c6f017602d405b815f173e4c1a9d8c50926fd4e162a484771bb538ae7158bf2a6ff16742cf859b16c614a45b540678b42167c02a806726fd4b8e27e92e2a6ff10c46e14e2b9c56140c27e848d091e11dc9bf4e2b8bd2123c245848d08ee38ac9bf92e388524b8c960537f8b9a4c9e70a8c351bc251fc70252c18b3a167c35b84da9c5700fc7158603196d38ae2468e1e9c4b010493284ad0176153c11b811b01c937260fd8c5b070635926d5c049070a316a65ec6b71736174c2e8859d0b3e138c094812d18b601240fd802901ca057c0bb81ad0e8530ee05d802897e72fcc9608daa97e7113c2288bf31c4a110c9938dc910aa38ac02e87e9265e54240268cbd18760ac49aec10f255538ae2f48609197a38ac1589284a6ab02d405d84b6a6a716842cf9480a66f4b8c2ce859f025a1372993c59f08a2110c5f994691b914c3609d8028a613017421852d1902a2db2408c4d110c62042960c48d1c5532ee2fe8cbaa55700b403f5251806203ac07282f5020e4942938c80d24e14a1642a87d7102a49c644e8b6d0cfe2f6290ec0530c12488a908c76f0be61a0a907d33d0b964d5a8f5c6e70dd2)))) (q (q (ReplayFast.packedGroup 6 0x1f6c42784cd0cf611ac2a489b50d2a03fc3fc4047801219fc17f87150dd61b14361855d0b3a166c2cf801316f216642cb9315261e0b7c998932f008e19944da84cd16fe1a44353907f088a08cc25c42df8b3a166c2cf801316f2002436286c3261e11ac360867f170625444a982ff0e2a166442782df0d2212bc5bf84cd0cf626d434a87f98492207429c467f8b3a166c2cf801316f200242cc87590ff2162c42887db11d612dc259823301fe19fc83f92c3002231bc9978d1e91d7167c2cd859d16f21f6c2c58a3f00121d644a889530c221b142ad815503a62044a36932b1a3d21462cf859b002616745bc80090ff2162c51f88510bfe0554408816124b62dfc26694e5136921462ce859b0b3e004c5bc800905fe1c543fc854f0b1628fc3ac885110224cac0c883ed162a0fd46b2848d1af921462ce859b0b3e004c5bc87f90b16055451f4811801231ec24a848d17f251f462d47f98b3a166c2cf8b790eb21e1a393cbc51c2915460ec876507d9148e70284ff1b490bfe2cf82ff0b36004c59842ff802614cc2cf8b34824f1d642c387b7044216ea009c013024e14a42ce859b0a5a2e1a093c59b0f22085c106859d0f2a002409380130a5210dc17f80ff137a14bc00486d50f2a167410682170f22166c504852315fe0ef408993b28a471c543938dc685ff1b5430285ff08ae14bc03a8a0907864eca03ec5ff0d4d004e294812705fe12c428d82ff024e12c429184b308d2108438687050e2208cc2cc800920fe03fc2cd852f0aa21bac2f389f111d623c447b80132a1601f22a8c0090daa1e5410682170f22166c30285ff0d4e115ca0b80750aa213344c6885112bd154658088511419148e3d185230cfd12c6119822d0b321edc21b85270aa212ca17fc7ab024e08b4258852700121b1421184af01fe14a4348859b0fb61fe2093c52d024e14a44088009086e12d425c82ff0ba6179437842ff8842002417f85210d8a152430888e18c0a094a17fc46b084214bc112851d02fe27c40b082ff0d2a123424a8d6518b63054025837f19290bfe00481610b36181422793312a121bc436392c5253e0c8c470849505fe2fe465089da91c300243028baf1c3d049e2948811001214b421b84b524ce12e443181270c0a4cc499586eb0d8a335c290854f0b2e232610e81fc824f11ac210859b04a615242cb852102fe1a542468127092a038460a48638ba61794375485f92ea1334542485588d610840bf802909ce1482428c3bd2765213e5cd848d17451a567028da509fe123c63d804918690b7e2cc87b70a9a0b7a21fc695087e12e2408c59d0b3614a4296843724ce12e45738b85066601e454047db801218143ed8de108ee36923edc47b091a3632384c1d3005119fe11384ad0ab51996124928a80fb05440668bf8801316742cd807d00122ce2268c4b3096a1eac033c22d0a4d002600484d117e619fc0338709096612d43d284e5844e156a033c67f0012199425980090cfe1994780842300fa019c2cd86910fb613943fcc61112aa133447547db8b3e166c3ed8b7e8ccb19942688bf30892110c6cf8503270a383a3edc59f0b363c0426689b48ddb12cc25a87a527d11b5e0ec93768cff01f42e4466580fa002403386650b4216742cd8b4f129a2dac4a784370862532427286108ccb01f42cf859b16c901f6294859d0b3e01f4597447d8f9619fa03ec00900fa11f43328d8d09163752332c47708f2366223ec00909a2019c23e407d8a6a14a400484d100ce2fcc03e86650dae11f68f2844f185e11f46ed46d78012363423d8da480fb2fcc03e80090b3e1bb422186d68ddb12cc7808691135a13345b346d789a22fcc2248709270a367a33fc587261620ca332c48b09fa123c23b85091baa307c63288391ba110c625984b70a3210fc11382130ab510bea6484b284271d743b085e680130024109844f04a7094c16fd3071b31094e2458e2a842713440338e0f0916124c6cf9331185d01ee33d8e14804b03fc25c4009804a13440338bf30dae152438482df00fa00244f9865b0cbe084c2cf859b16ca26b45b48a730a6a01ec4fc42138a920b7c32f865b0e1201f44f9859f0b36084c57289b5066229ea109c55d0b3e14d42c385890cfe084c36c8a7f140e01ee03d83c50cc9084e109820d042e167c5218a0514fa054406681e500f64d3203ec5a10b3e166c5a985330b0e2d2c5ab86d916b100265f9806709a21b5c2a482df089e00241298d9480132fcc26886d70a921c2403382df08aa113c2a680250b3a16642cf86b7086210bc42a88510fd21f6c96084e309fa1404002800902522e6c5e58c5b022601f403f81890dda19244a485b70a711bb614884551796198c3768747199e0a8469f46ed8cc60a2c29b94a68863361c3768bd0885f16842cf842f086216f4000805d25c62f2a16fc7090b42167c6df8e0105be11446cf85f909fa4b8c96080010ff10b7e70087091b7e16842cf845717d20b7c02e92c10ff3524421847098886112c2248be91b3e3804376c0330dbb17e497146d7804a2fcc2ce859f0b362de45b185330dbe2df233fc9bb0db226e2012cbf3004a16742cd85290a5a2dac36f8b868ccb1e5410682170f2248da290c7ab0956149a1cbc3bd24862bfa012c5290049094e2468e04804b1344012848d04a6387a143cb95172e2c4c1ee8b9884a7) (q (ReplayFast.packedGroup 6 0xb8250bc2c728a9283624a8ef48f2b1e547a78795141a3d12504c48d141112be2578bd4941b1e542468f2c941311ec8c14a078e0e0eba502cad506662ca24fecad50662264a4fccf6306d2401a4edc4c11635227e44f8add0662266a4eac0ff01f611c24dec9b91fd20a7c80949bb8f921aba4dcc2ab1e7926d614f9064935f036413d44c389860c924d6c3191a11263619383dd151925d607f8691096d159611f85650b65202e0bc903a8e130c1c63446798e2253c22a6c709206510fe2a4877a8197032c24d849521a100b6016843e84ab19c42a68472819725d420b80cb092a122424e90e91f06437c99a932b290617a42e7860921de43ac65490030c26439c12a83150d6e114474482b116da49c4407880b0fb219e24bac49508864362065c495091212744ba8011003e4cbc2e680cb09a626d24bac9af131a1254244849d12ea032e4c69509006a12544d684432006439c86c8255062a2db420d812d00ba253440680cb0fa925d6a8492c30a3226e48748975089e43824dcc5eb258614444dc8975137640124dcc5eb200226e486b49bba1b626e6158928528d126be4c695090bba173c997800f135d26d687490df137e439a4d7c495091226b480190df062a2db42388443101a128c86c87d7254526b622790ea931b12542288e8892eb1524279496786de0e041c28f7e92af255c4b2c36d06fe433a4abcfad06ce3e2a4aad1730a12453a4a9c707205507a60df83fd03d125460b59242929f17342ee86f2929b0ac49de433d867a267a4a5c6a5144d24be9958598924b1524a2c491f9a8e30fa48cc5a7274523de2c0929491e350641f6875f0de523ae124820091c3017414e861b00fe5384a0a48c180864c32287d3330a1e21b4444485587b20eb2428c7bd1181213e2e5945684130fdc10448379f3613fc88d481d91aa2ac23e7c7cf1ea63cc42468f4890231dec6e347f9827225923edc49309223cba3e7c7cf091e126c8ea47cfa34612548c847958f2a123c24d91d08f2b467c24a918c8f231eac67283ac8e4f4fd411b4521891a1482384c265223a43541b68fbc8d8317d42f785f923c51a56247849b208d19fe2ea85cd0cc5174e2ed85d30cc51996208817d240218de38383aa8c534ee40fe45c9a5fe1aa22ccc285081e10443148cf70b3218dc4508d170cfe19945e4829d0b92358c1ee8ac114a60e441648d3c8cff18dc4508d170c52166467b8da3081e1ecc3d08d9d0d521a7c56783dd1ac5199633285c98b9218a418e46658cca18dc4508d170c52166467b840f0596358c1ee8a528ccb0a14149829f0cc918de3148eb90b9118a66d1840f293e362c31b86288ccb324c4fd8d9c8c6f172406483191142358c63f8c928c53122460945c9881e368c2e492b91986304c2448d8a8b93368c67b859905fa2a3a2cccd210509148621288c7091e122c7a544e1a40e010c4d2816303e24902268cdef09a253b461584951c2d13466eb8e1708f637ba258c25901521f52257c3b5100110fe0868b0288631324553442f8f7e53aa1f1c12d0a021adc2704397872e3e2c27e8f84872f142427f90f085ff17c41588b6d272e388a143c9d5029e285a104c3b706921bf43a78209105e20dc1f14253839e092c2c48200842f21fc43a420d82a6090c0ca41278492037c1014009824e00242d0859f0a522c62093c0090b91011e0eb87088027010461d40098012004c39b8127008e1f2437585ff0d55011e00480130e6e0a1c023877f0fa501f603e8538808f094c009804727e6002430293310c6e1c9a023c42f00260bfc106859d0b36167c5bc83b10f3a1e6c21b852f008e28243bd8396841b0bfc009879d00121b543ca859d041a085c3c8859f0b3610bc5bc84370a5e12e450480ff2766044c4de442f85fe004c3e5866485ff004c17f859d0b3e166c5bc87cf16f90bfe2948013001216742cd8737170d049e009879d0f360024362812700fa16742cf8b2e824f004c3cc879d00121b140938557044e18a2143c013001205ee3e787cb0ddd049e00980090efe049c0bd87370fa505ee3e686ee824f16dc009407d886e011e03384b88027002402381270d8a004c21b84d0802701f4009859d0b362dac2358009024e1b142f285e3008e01f400986d5041a1e442cd82870f661a4425584af0a422dc46e3821d030605ec0bf84cd15fa27f44d7852d012e2dcc08f83bd24f22ed40a78a36850f1b0436385990b3641fc92c94a1050d049e023807d0026166c09382ff129a10bc308843108d2179c38684b1087d10be2cd807d002600244a68127008e18142ff925b16e21f6c26689af01fe10dc22b84b90116025c42a42ff8846108420f842e824f01f4009859d0b362daa03ec529008f004c2cf8b22802700242ce859f0026011c17f934f0cfe28f42c3944912ce1334520869100fa049a33fc04705fe4d3c0aa853502c22042314c4b90886094a093c2ff008e004c004859d0b32167c5978931125e161c23e812708d216ec36085e7043e18a425c42ff85fe1996004807b8e2a1bba023c2ff0e2a004c004859d0b3e166c5bc867f008e01ec51f82df11c21baa16fc6c30d8a21ea03dc59f0b362e0c2cc8583174201ec348907f00fa1baa03dc59f0b362e0c03d8b7e808f004c2cf859b0cfe2e0c4a889530b3a2de417f87150012166402386050bfe496c5bf8597262a) (ReplayFast.packedGroup 6 0x502c2a9445b8dfe116a289c31905b1138e38383ac899f1efc99944a18dfa0edcaac447d99be4a648c384891e61117638b916122a611fc8b8441f9e52107c7a0445b89aa4a9a211c4bd003910867eb84fd1f65107e27e8f48883b090c6c444138bde2e4c309928c87bf01e42594389a64a16c20f4c9e1152907763e886ac838b53dc444415f8e0e0ea2098c1cd07d104be2cf859d09c5049e2fe82668217186c08540278e92008e3d18782803b15849db4015825e005420f8778802b005449c801d128e10842118543004624d436b89f116b6248c47a855d125a08fc2d7888924ea23da011c0150a8624ac49c812f003a251c48b80230bbe158422d8b91276e216c42c892310fe221c09888f5276a07341778127004e24b2098c8910f1a1592013c41d084245fc21191b10a76005400e89470ba213f426a8591237224c4a0c852d03210056097801d128e009c00a841f0842108c4b389350a6a14a44968f01269e23bc0af8931125632bc47a412fa3f2128447481c51272133c12281dd0aba04bc48b8aff02620e2449a41c5803a251c42881c51255077657e812f91d2008c00a80e5125a108400e89471c3624d40ee8917025e163449c8245099e12842b38388825f2c0c2098938803b245c210842303d223d400e861708fa04bc1ef930f0f4a24b436c867b12862504a2688f90a26117419888e88a2700741ef8681120e04c621084230dae04c21efc01d083e144c1ef892b13e6178a1efc9350c2e0f7c48b4513926a185c23e885d12721efc48b88e9048a16cc44388590a262e44495451391d2245c19a851288fb217449c81e911ea15742b1847c8c2f217449c841f0842133c4748f010a85133e26784c512821286428892a825f217449c81e911ea245c250885d12721efc3de87690842108c09788e9048a16cc444889b0eee163c36b83f71245178e33d8940825f117400e885d0ed2008c2ef84210846163c34086d7025e241a1efd53707bd144e428894089432c0457e893508ba23a419a84131281117600e81e911ea037c3408906803b178c4a0885d003a21442a1401d90ba24e42f1894103d223d400e8b01126a104e2108851287e24aa00ec85d0ed2007429d858e87bf2174aa189388263008c2ef812f85e60c8200ec1e911ea24d4496842108464c3c3d2885d12721ef448b88df083e12cc495801d025e091412188e92a8223ba097c0f90d1615e43df859b081a104c20e84230b6629f4443888910b2225444d84a70c2e1dd422e86b50dc2201c435812f2312120c7a0412f8a26138c09781310fbd007648b81e911ea1084211930f0f4a107c259892b01f224b43d486d71246008c2ef82f3039e169442e89390af21efc2cd87bd081a007406481f903f6220406f88e914f609140b485b3255e221c44487df10ae0f7c25090b309fe3de2440c0230bbe0bcc5ee89068bc71da444085e30ba21074210892d0de62a2a440d1f7122e07a447a80df065e241a42ec1e911ea2d2c49a885d128219ec440841f08423c048fc488192821084628892a90bb07a447a892d169624d43b485e30ba2108421188511256116c29485331262250c37584d50db246f23dec42108461d3c59741e9883e1ef444081e90ef321744f9894083d324e411f87bf0b0a245c21084231256150c2d988871112216493a889b17224e7c49a86d7124607a4244877891031ef449c823f0f7e16140ee87690046107400a8421084623a407284cb028616cc2c988890dae49d45ab892290bb245c20f842111011ef648b841f0842108c3de83fd12461b5c42e892b10a22504440c3351e0223a242ec9350b0a07743b4891708b64974440885d1722130425f88e912821654a2547bd83ba1da4011841d002a10843de89410fa2347c072944b0d561ab401180150842107468f80e50b2a1e9421084230ab611541c64851883e108458947bd922e107c210833511d21ef4780892a8f7b245c34487bd0b0a108421185a1268a24d436b892310a2232c204891d1669259e2c38b5a92af259c4ab4b6587420a325b1d1cd23162d7e24091b296b71084211942e96b33d340868ecc838b23a426081c496af03340f4491d883e108c37e86fb123a371c4984b5389fe475a23ecb01126907164748023002a10849a7847d11ea039449a80cd03892d2e2c48b00966b14cc4a1477987fa1de2597c9230e9a1b5c49a4b198f9a1d243d5944c962b089410e820096271a442594b03a7be23d2580c1cf27f92bfe4748907065a245a57ec41d0842050a321c5cb0bae190c2e44af78d9a13b2573c24728452b9667e8eee959f44cc824837322d52b067d59023070a45da559cab30702255a559cab31ece0dac7aa4ab386d20e0c8044ab19f32446427f9134954f42742794a8d9c3a126c6164a358ac215ec2b98a34937b126c2418dde937326e491589bc950b15e42b98a788a9b44742a64a59876a296253fc16f077a50b253ec0f90d1654a253dc32b2a8d238e2fe88e294e70e8c9f849d1947205544e84a53a772092411b812301aa486a521ca43206211dc81f4a43891a11ec81341998dfe05c40cc936e94832bdc1da89ea9417476c24691c8930b261450590310bd640ba51fc6e70dd2179a51eca3d0d4637f251ed18d0d42467a513c251024527be4f783f713c50b862018b1084fb47c4a4b400785fa0c9c334827d000e))) (q (ReplayFast.packedGroup 6 0x2ea45fa8b970542274a5d4c37d06ee315a5d0c2230462244434089fb076206ec3d68b9f04f20eb45d04ba387621eb41188b9f04f20eb448886810c0627ec1118167273606ec5d0c66124252e7e4888681173e0df41bb8c571732332a5cfc9110d0233b45cc8b9f19011a06488827706fa0dd434080af1b051a06488827706fa1a045cfc3751b051a06488827706c60dd4303827907622e6c68a86070f5a08c41d6825d0f621e9c11586c720ce0d641ab801107de488c13a82e712ba0b5c225868097371bc43638d1496f71cec0c84911973e2e841d882310f5a02bc2ff873b16f624445cd4ba197420ec40c54ba187621eb41188279075a2e6c5cfcb9f197e0ddc6484b9f86f60dcc6c14b9b8762214c6398c8906be32425cbcd61172e32025ccc603057e4a3a5cbc18f17e92e565ca803d00662eaa5cacc5d005e2f320c5c18b172a314c1b98c56972b0de41bf8d3a831732340c58c409727169c2d4862108812e461da8af48927124c6c183671a6d2e1e51f89f4970b1d1ca3c449386de0e0468a40f78b4a169c07b94b1092631c25bfcb7f1b592e0e6d68e2d16ff12046f24b7d898a2c5a5bdc23104461cec969845503752de60d98b738e8e0f62319cc410366323220ec1710839124e7058385195503de07b8c8118820dbc62540f781ee18ca23cc49308f102b602d805d015912760068db288f311e424884851b9d11e66f184791bed124e2d285a924fa124c248849d1849124e61b84931bed2dae1ad83ae96d3249c3564b678f921ab25adc58728911bfe37f92a696af01049ec4953832204e4429895302c528fe3018a3e969718249cd4b358bfe1cf40ab4b33a4ae1b5a480cea7075d23b6131825f12024bf44764b2f8cf20f4a379c73d28dd1956118823500e513ae3ae84eb10f501be2ff86f280d701bc03546498caa19242f34b138f8a4d020ecc1d90eca510c27883ec9607031433a82ee960324f43c34aff848e4b7c0fe4afd84f24b3431180ae8f7b1ef48124a8b820600a253ec0d501b605d2537c0e101b205fa529c2ab0be200c402e81130fce32c251fc2c9251d28ee3ac87828ffb02dc3fe4a078f9a197416c94d312ce1aa22b1c74d0ac6225444384ce92cf1eac3ce874890970aec5f082748f1b05643c6464180a2518a31fc84b021516f632085bd0c7d1f563128f9688b7321c3ea4217842e116a00ac01514a5257600a8a3e8c87005432148c1802a2302009c0150025084e00a82128b9300542e44047802a011a314c0150c51251e00a93b88ca700543294945802a3fba327c0150c9d1c0600a8700928700549bc4941802a47aa49ec0151d8d24e600a8b32926f00549e44935802a4922499c0152419184600a861087c300541f04093802a024a498c015288124b600a9388925700549ee4929802a4dca493c01525fd1e2e00a878a924700549484207802a081a3aac0150ea9248600a9228923b005490d4175802a05d20bfc01502fd1bd600a86f48053005401445e7802a179a48bc26304be281a41ac23f1069243e01f8cba908b01d4422462781724fda2f2c5e50c4d0fee2f283fa824f00fc093490d857a483a042c1d3010900260048c6a921700246c8490980122f6a483c0091be524160048dec9207002466c48f98012348a47bc0091a9923d60048ca491e7002461148e5801237d246cc0091b9922060048de690d700246fd485b801236d241ac7bf27ad1fee2128a6e8fbf1fec01246278e163e8a2ecc2630bb1108e158924e87f71c2c46c42fb8b02331216ec6271475008608194fa803b24544798881003a0fec17d80210bc20cb447288f5126e3f6423889291c36108c499401d803a216c1fd87df1209007643588f707f60bec00e934f120e24dc7ec84bd125100765e98905003a0cbc48a401d91ee0fec131826105f64c0401085e1269e20d416e8fd908e2386c00e892085bb245412e8261124e0b749e3401d922a24dc494801d126520d65e988f707f6098c13082fb2602245401085e11206243c41a8fd9121a24242388e1b003a23e225bc0ff096d241e49e84c9126d23e65e9890a91ef239448a8bd3065a241247ac2fb269e0fea479c26304c20bec980892091df06e4052485b922a239419a893c88c71f2c9c843fb97a60fec48282f905ee23ba1fdc25d04c20c74482826304c20bec980892104c2097447983f91fe60bd4231885a85f7245444082fb05ba0fec13088f521490bee17d892091eb098412e888107f6245416e830b1fe50bee17d826304c20fa40e6888105ea118a17dc3fb05f622021fdc94511020bd41318261080a0fec09888f291df245412e825f04c23fcc1938fea91d300246b748df8cbe0b4a448c449004922065e9890487f724144a283fb1241085e10b88b690d7098499f825d04c221765f7902285f70974130885b1dce0bec7f9485b85ee0c2477e4851a2e6407c1b790c88fbf037c70147bd86e23ff23c6c015049a056c9c4944101aa047a043c015049a1e34043809326e64f3a3c6c01502424c6c07e93728ef300549a480db27711dde00a809d16651c5e1f683e90ce63422381c72b0e6e1eda370c1fb0db302ec9b546b585fa537a340c7030c5d185e10f82270401178e1528f6e8b0715ac2c185771711177e11f823d1331174644f8f5e8b67156c2aa87590b2d159626684bf12b9154e2fc84288a87) (q (ReplayFast.packedGroup 6 0x2c01a818b0256168c2d3837f1ae61cfc29c8b9b0312181405580f71acd02b60ff8077015e0a94056800b006a062c09585a30b4e3224655845b005e1cfc29c8191031218140408c9701ef1fa427f88490829029e03b800b031604ac39e85ff014e064464440a780ee17fc0c5873d02562e6c0c8837f19c2312a03bc00b00ee32fc6c1837f025634dc6408139031611e426881b328da4b4c61e874701a501de005818b0b46169c03b8c91070a315c053874727b502ae018805b052e0202053c00b19220e1462b818b08f213440698c1103f64fba03bc00b08f213441c08383188201dc0698c0103f61a0203bc00b07020e0c0c586550b46169c31987470a7100d626994b9298203da005c12b001600d4a5c94d11a6d00d6005818b025611e426880351a6e349c50b8607177a029c0ff80af00ee53a468d40a98d3e517a03bc2a500ee062c5c3812b189600bc12b40a7831604ac16492a104ea346c0258c09093634ca01ac00b03161e9c11585a50b5202ac1f780350592180c9508275001e0044025835b29b2177461e8dad08ea120c6f240358f4e08ac05583ef0016078406480350642487201ac277006a088c0ff818b170e029c7058d0d17ea36b4973841b025a096405480ad26721052111c18b058e285c9508dad093638b20f0c00b031616a40f082c7142e4a8499e8c3d0b9a38b49398b7e83c31e9c11580ab07de002c0f0921d044651f4190422388f213445a68c3c83c307fc03b818b170e029c7058c3d1a1a2fd46d692e70836012c20a884b1c5a20fc6769225090e0a94a0a86b3071e0d5a053c18b0d8e181c05340ab8462002c0c58b87044608ac20981fd070e07fc13b80770156285c05781e1052208d45d28c27005e2b2c60b82578bde13fc6218414846b08d40c58223142e104c08e94dd04ae2f5c23c84d1090653a45e6425784ee077c086896283c31ec411a879f04461aa408e85d08157104ca6e82db0316078461e80ab17ea0b1c9508b828157077c01a80ab1c1604b420d818b015a124c15d8ced04ae0c343f54493a542120c6d6438788265374005818b05924a8423e818b0d8e1bca118c00b03162e1c6b98c571b06106c09686c70de608c42098c1129ba35b4055818b170e315c0058d83142e2f1c017812b0caa09941c38829105e1ec411a879f0b4e088c0ff80af00ee02b415282570fba206ca0a93fb0d520474a9142318016360c30386c703161e9c11583ef014f53641ab801104ea0f240c8400b83162e1c2d385a5092652c411882770706029c608841319ea0964005441380960c6491185cd1359002e2d285a703162e1c24994b1046209dc1c180a7182235cc09686b7083607fc2f68077096220242098bc7005e02b400580b329da35b2209c5a50b4e062c5c38493296208c413b83831ae6140435b841b03fe0b1c950933d1ace172c2098b6f1ad5029e2d285a703162e1c24994b1046209dc1c18d73025a1adc20d81ff0bda01dc01a80a719ea096405484b1100e1f740568bc7058e4a846b3849b1afd12c63348d7e814f16942d3818b170e124ca58823104ee00d41c18d73025a1adc20d81ff0bda01dca6e8d6d015612c46b392a12a2e0b1c0538d7f178e095c02d8e08896316942d3818b170e124ca58823104ee0e0ca6e84831ad9124e0958d150706312a118c60303160b2413a800d1726012c4fd8b8725422e5411883831ae62f1c6b38c111ad6106c09685010bf20174214883f1afe12c467a94dd091235b2118c60303160b2413a804b170e4a8462e8bfb093631f20c5c12b0caa1e9c118822b0f5a34440c58d611a760e041c18c8d18a609dc301939b17320eb43079400831719540958d1104621eb424980af04f20eb4429818b0caa04ac68886c70f5a08c424980af04f20eb41ac801106ae181c91187a70456183e1f794dd063235246ae84891819124e2ff865502562dec688412b82560da41b3865506d6183c2498c8d04ee113c6a08d5d091a353a307cc81197e1ed44fa449388b633842278c7d18ba1234636445b88f213442d185a504ee14f4069950f180104ae1a3825b0caa1e9c115849302560dc469d860f07da360ca5c8a171ae62f1c35f802f15fa07fc0578a17178e016c1528077297235cc20d873f25a6137c0c485dd1afe02043f1848708b633d257ec47909a2181c0a485a3044608ac2d282c904ea012ca5b4acb88f253a42684abb97aa054c5304493868e124a488c00d27f11ed66b08a3f197d1a0632a863302c1124e32a8d3b18ae1a042498c91147e09da340cc570caa338469d46558caa244434086030f6a1e9c3cf8abb15fa0afc28582749577195411189110d0227ec5658231076206ec3d683ad15752b2e11183b10caa2444340860313f611e43d382350462169c11587ad0b4a013c9d283ad12a60fb45cb835f177a2b2c08e8c09021a264c4c5898f132e085c4ca4acb88f22b2c2684b97809e180c9d2847909a2254c1d887ad04620eb499689fb0b4616946658d150722543c5e38223046a04746088801021a1974956465592221a045cf827917462e5c5d0836506ee0ec402787ad04620eb44fd825d0f4e08ac32a8d1497430ec44888681172e013c5d187ad04622e7c13c83ad13f609743d3822b1b060d7c69b8655827250041f782e50052112432a4b97876208c45cf89110d0227ec11181bb1742) (ReplayFast.packedGroup 6 0x12c17a845700e20ba460d8b95017603ac124937504d92e6e28c8b978b661642136c45700e218b41364b958142115c03f82bb00960bd403882e9183618b4355929b00ae12dc136c8bb262209b429683c31a052e4e13c8285031624742684b878f8e1e0a5c1c21f04012dfe3d187990e912dbe0fc81f303152d5e4b18405133d2d3628c931086770bdc19d88e6909744341c28f8c86a70d4c2f3430b909645aa044c1750ca901fe044807f05ea0c2c17c830f1fee2c0c81f904708ee113c8184aa789ae179a529c449096525d619b84a58cbe4b62044caa700fe31a404482f50d562bc41c6830b05f20c3c7fb8d0901720bac2ea8717094a0b4c69644a5996a0e6c268828f049250da185c07f05ea408c80e82fd1fe611ec185444598320284696430b9606406a17bc05b0c2a0adc01985ef05ed0c262e5828e860f4b0c36b42f79cc218ec19687e680ff0c2c183808905ea0c2422a84a505220b0c32f8c19020e0bdc58191611d4a45a4839803100b601fc3f187d72a0e456c2228aca894b0c2422a830b060e0bd419b8d2d05ee2c0c8b0897522d250ec2528a5c85ef0c2c17b830721490c2618582f7060e022417a8309154e26b41698af1071a4294752916922ea02e452982eb22b61c5c57ec39b29152bc617a8a7e95cf016c30a8c98954f0bd44d680a114ff1aac96c49ad8d5634b2184c30906160c1c79149a58ebe0fb2384c1a5036a062a044c9a501121c2481182f51606406c23d901c934b269417a8709160602244d6830b14fe2a9c16c9161061645a42278acb88ee454a553c089135a1c244d2830b05ea2c0c696897514ba45843559169094b1294224915a94ff0c2c17a8b03014234b4225897514ba45848ad84a522d126964fa89a514fd29ee1be9024934b27d44d282f50e1229ec4fa809b01220b441748c6894f727d453d8a7f934a0b6253dc9f5134a27d4048809b0e120bd41688a7b05d3342405c85d505d20baa53dc3090616022479149a58cbe306242ec3c319911c26384808910b924d65e783ee8e13022499f45a98cc255a2044c30705f20c3c0448ff684ef095c14741238656039a044c2f5061e0c1c3848cb52ade3424339812305ea1c2405c82eb1a1219cc2ea956f134a0c1c1878b030b5209dc04482cf126a012453d4935861e0c1c81f870905ea0ba407e828100e201b425d9037126a116c0754935849a411c2528b1f15e20ef44f242e9803a00a414781d1069a1c5a044c0b905d6342400e8041013a022449a82e90e2d09de17a87090172327c13b42e985d2484a13bc2f50e1202e41758d090baa0c3c1838cb5134a00741678e6904ee29fc415818f1eca4fac02481ef0e2e1fac17484d094ff29fc0718175039a4b2c3f5892c94ff00340248eeb051d09de17a870901720c3c1838cb5043a087c13b8a7b86ea3d922d4d44d183251341878307196a1c244d285a9003a0b6408d8119013a1bd466d85a51481048e4d28307061e29ec4fa8d2d02461f342d486a894f70a6c15994351fe204ac73449f585ea0cda091c9a5024634b45b38c62934b2694183830f2029048e90a89f5024527864a3818a82470074a9284110492048c06d80d5123a0e9c4f08125011600524f0c119126204e477583c32a4d048e124801d0a8204844f08123074e022c04b81fd01f629ce09c802893eb092469693130c461aaa4d6c9a5054e0a6c15982b51fd6397c0959020934b402c185910a85d30d34174802892930edc57a492b82fe149a491c0470aad13d600c84f492431e6c3d586ac91bb175417948afa886527a425c3851f49201e23a83588ab3084c2ac41a986622b5a0cec049033a06a4195880701ca07bc0314843890e2d72414c17d028d047e498811e9037087c9c04809882205e40c541d7803e075c91e855a8f7b46642288ec889cb255c3de8f5888d311a43b084e50975201e00e832b009224b407247eb80da01a40c547dd844e49ec901869309711b460a286d11c251f5618c94d28f6f17b49104431897e10c23dac5f926451ec615b861518851eb62848fab09fa140c8b6883922e11e9e00f81628f3f124c3c5c1ef03151d466c0836f1a25109e21387511fba140c7da475189ee13e47de4427884e3f8239acdc529160f2492147318f864e1c91a8a7e8e5f03040c5406b88e211bc33885568017002c035472780164f62381c00b16ad1bce00587d48d97002c38146b3801644520aec00b02b91a060058a7a8ccb002c553465580162b9a319c00b14e5005600580148c1f002c39345a980161cba2d3c00b2705138600584e08b4b002c33245a380161d42195c00b065514f6005909c89af002c83f44d1801644a2258c00b23c1124e00589a4890f002c42144798016252223ac00b0d95116e0059422827f002c09f4387801624aa16dc00b2739018e005806284ef002c46e4259801622ba12bc00b259908de005878a846b002c39842318016248a115c00b0e69088e005892083ff002c90341e180161eda0c5c00b046d04b6198899482570194162935081ef203c3ec8bd881a7173c33140af86324a72056c7d9176d02ae35b8486814f175c37840778c0609d40069350806b36c4085400b831601dc26b80770016062c095847909a200d45e38bb1177a0dfc3638bab027251b45d286f301a500d60538077015e07fc0c580ad006a338429e403580ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1974a4987c92966511c3218b1904b2257218dc327063523b675f818f1fa11c3638681e0906b1f3432140938d56197c04983fd80ae292a1ddc5370d56197c5b986aa81635554552409587fa20d2049c291012a093461e86ab0162310414a83bb0c46024c77588ed0ffa4d22476c24d18010eee61e80b1052202543558c41052a1d040c4805718a60eec1c788ed049a55049ac8be710622f5c195804914e60e9a629cc431cba0a747f440b18d56025414880b118a3188c12693128127097c35580950522420400680170032024a5bcc7c90f0d02c602b80b118a202540bc824d187a0e3435585350522059c9b0805712421ab41d787c90a5e113c5bc84f118a62c0c49a891319f641bc80e82971d41314e5e78c3d071a025429a855b0b1e23ac42a4c518e820a441e84c4b8d8a051a620cbd32506355c6204c4385260aa41538e6e9883013c9814c3d813e0252061c0c308dd30063f5828a970319442f34aab81aa036c01448558b2e308415486af98023adc3fd847b1d51025649086ab0c8a2ff44188121012a10441c6884305221abc14588549227244c54f4731867e2aaa04ac6af012a077435586310d5e015c4ec8a9115462a7c5c0829d0e6130ee02b80b08d5f1f3402b865b01621aba61bc4d728dd30d66e28456985f45a478f849b229530b66168c2f20420ab47514c2f855e0ae472f4c2da212402c1588e908a031424280914c975b123424a8f1a852b0a1461682a1052a2eb21ddc3bb154530b61428bbf052e322a0ddc1bb14fa355a144c2790512095e1428256985719e46e28dc6867f15cc19f4c29808e1552063c225018e24723bcc01d0ef20802613c411123a00a40c58141075d30960b7810898473a5c89d82b12021307e22b88bb01fa4d1a60dcc15183315ec2b98a10982f115c37988ba982b2a042b78a1493db135c37543c1877e0f044f64c13803a25743c14a478f921a9c3d294d48abf157c5234c118baa1102606c47b1e752b9e1528ae69813172c98f493fa10a24fc83d4c018ff63aca519c48d08f64522182ca3306092fee7bd909106e242ea519c31706063bfa182cf1f060a4282076c46d08de173400780ec87ff0ffc2008a3297f332140414bd182362f424b4c24112d12fd65fa836506fa3e0a5facfd706c643ba5f9c8a907552fbe454936c97cf115440d4be191520eba5eec221045e06ea5e4cbc9059d2f6e23c926c97af022c9b44bd38c0649fa049c09312624c6a5e8c11903fe1bd24e5c15302aa272a37cc5f90bfa1be482b4bcd8c064e6a5e5c1a117792f2631184d08ffb01243fe4bc7831e3f525e2c7a30cee22a23b2c7651dd12ef619580ea830f005c0c34bb58db62d0208ec221046604725d8ca3913a227fa5d7c5cb09a12eae12b84d0975322a40f044b18f8e12c25d2c1ff070d2e8e5928561164d2e8628284269723109c284919c92332e444f4470d92321c342f3494992922d025cfc56916710cbe57a832f16812d5e2af857516792bc6121895a95371f443574a07809633a24d6c13f258523ee76c8ee309fa3b72454c70f0e16179a42ec17503151ce62648738905719c40f04739899626a2396c72d0e7207820c3c01f030d142e0a98196880b0dbc78243f98e661d140f0432f877a27a2188c22104660492187c0bd02090bde51783f9161909c612381fc84db06840d6818a80ff538c789405780ae01fc136860305ea09c2136c9ad00af01fc17a805704da0c4430188a912ea4e6c17e426d85ee09b403f82f52536180c18788fa86230bdc13682d7061f0284578430da132425c23b909a85f3381c29c42f780fe0bd416482c7243a0bdc17a807f243a0b1c164929b0b9a342417c42fda6922a5217bc26d061a281c285885d062245d417b915285f309b417c882b080a0cbc17b90a305fa45d217cc2f9061e416c85c8e8505ee42aa02bc2f500ae25d417a805700fe1116454860327c9101675282fd1d010cbe84f82fd22a5015e03f801d05ea487402b832f058e4ffc54d844516061012197c05705ea01fc90e826d01d20cba503cea5062238da4fad22d1a3d217679082f71e350cee5ab8f1e80af0bd403f921d04da02849b18057065f2a6c5818ba1061b0c3c1868e3f1e9e3bec79782f786760cbc17b405785ea01fc025929b0b9a342407580b500ae2f749aa812504a23682415d05905fa41ca285cef3062241ca175c0b90e2e0baa136c07f05ea142c13642ed803a1f2449e878284db09b417a833713ea2174136807f05ea0aec15e8a9b140e4b64581921d02860bb457f882b17462e7c5d242ed84f20a149cd81f103ee172c2e680570fd60a3c17695390d5218cc3cc83ec974b3eac0c78ea497470c3c1868ee1031e38fa5abc111021a3a824fac26d16ae27d25b2c62b16c92d5e17a885d15362c0c03f82bb243a09b400e92d9080b2d5c2028ba096af1f243548057012a249c3738966880b2d5c1968ae1080a288a503cba3061e0c3478b485d84da0bd419b807f009609b417a82bb057a4a6c2e585cd0b9e015c6848c1b25b2281c35480e718f21e6c3cc8017016e0fbc147835b26da2174415426d80fe0bd4136850b8c060afc311850b01d92e8e786831122152e866228b9f862233525cacdff09a10ba628e8b9684db01fc17a82e9014209b409042e9a3b228746e285cb26ae115a136c07f2a121aac03f82bb0142) (ReplayFast.packedGroup 6 0x326c06f8929144e321c05790a706360ccca2f840303a24af45a34c87937231960498bf5a14e299a513c70f289d27ae25194d68e1f27ac513808b012e035c08c811b082201041ec801d1252247451c83a70e1e0eaa5f2c8110a71289e1ec8a2693d70f645b98a269043274c41089ea955312f45544b7381262f9252cc17f0896149a51cc13d18c90bde17b8aa0944f025c02080a500ca31a464385d089f707fc0b1442796e6109c28384fa93ff1ebc3d08748877f0efc52c49df8be24e64133467180ae0aac471466d905611ca1d9c3bf0766277a04bc451012d08d63368671046a19fa34ad0290d2a3bb247dc3852355150651c89fe812f23ec99e8607008a49dc51383c10762259c2258bfd0ba200942a085cf0b9a494c04b8cc513aa11c448692b5003e138c0b0835917e9289e47d933d0c0e17349298097198a2ff46bb88c70ba2275451392b507b21d1451dca3b0b2d245e4e8842188423f3a47dcbfd196d1e463e38748812f114448b88fb122e112c6598541012e2ff465a8025100a1e44664c4c91481245e04b8d7691f714cc1e0409788a233141e7841107b21ccc3a2882b0e7e2ff422585330a5a332465985410116025c4ea8025122e005467293ef075e13c44028a050992274447d848f092a3eea664c3d90a6632d65fe8da082e705cc26b482b8cda20aa531ca63196925de2a484ee90bf217c26584c912ed33162288d1e99870ad41539044997f0dac1c09002832f065c12193e2997b17c49c743c18782274c1e18a68896312c41e74c6b98d6403a65dc4b50966087c11684068cdf19cc337872c812b0254594867b16592ea62088ba8996f0c945f24cb5907a0782199c333145d316e2b98c5a99672ff42e849f593ea0c821f2c58b04090d761f28c0706b91c3e3879356995f14e4921843f1b8d32ae0628320968b299c8468b44994332841904a05940a297a650cca1293d32968ee8551293d32862a894da81a7175c0694095965a2c9c51580951609327e11081fc99372ff45f2433d867a2d1a511c61109710c6e87f91092206418484a8c410d460c6a199ca0f0666288a64cc4e70a71325e33c8538992b22a44a14c9399260dfc1b38f869927432c1b68fa8990f511c4a14b6b82f22daa626c7bb189918a600e862887ff08ec643434180ae0d02058c3ff0161142e1e1850a868b015c1a24a078632281a234c69308d105f60be935e96b71f2c5ad4c918f864bd2646c03f2871131e263933a921f015c48740858eba021212bc27904ad31361de8c4c91e307344784c8983a2412a643c171207118ce2088632990b0a94730493784c624da640c093066d05360a68a6496eb2dd42bf8a4898ff509c5ba8a3698e70f144ce4c7186fe0e047ce4c69801e497a571c1050315245648a848d15c52456893847722610d4e0e883528c3b2454634458da93652c2186c9fd14bd07768b5914b0a123e92095d1131f2a14248994093812604ac3e88251289607742c686ab16ce113c91989210c3a2ff40928121071a20c407e85330a6a4d8ca8e816107b24c4c1d683b9061a24a44938c7118971b1c6254c7183ba27065e7908683bb1aac09582512896024c32f86450ca23f1c22a812502420e3407d80df01ba16540ee8bcf0d1a298c2ad89c10c4e318e93b831c98bb06fca084c5198c62d0a60ac38106d64012352c9e9077e2992095c6ab0cb63054352817902564d8c355892118a20eba60ac6a50126317406e80d7025624849b183d917412fce72887bf16912e861d59571123921566388a6490132fcc12f83a682571d0409544fb89f62e848cb412ba6c61aac095809304c6021c00886a524ee007c0a0954102f2093409c88090232113c208874301be05141a88bcf0ca251bc4938b670b2e155c0358855182904ae352812b0d56024c13180dd26c61914328827518e60d3c2f38c7d85ce0c7263bce950552403a48ac9150916124488d4c738d4a31cc355844912a214e2095cc730d4a150409089210d5604ac1d64c73a6c60f6260ac59314be30545b94c7193d20f145a04c6da01e238c8894c6b855644ba631c4031459306e59684031455296e2258120928755c44a14a2987862caa341d2450d0524568989113092e44b2352d3630d490fc617283f08d4b28a40498c5d0d562454227861901ba035c06f87c924661a94322951d08aa11245b38bcf10621a345318275280e314c18685e7005202142c88c1b18d10c36130830c922b2454514c741242927ce2409124922b245435586190126317406e80d701be1a94227893514b62f3c00e80930c8a547422a8449071a20c4a038353005124d68859103091a43f21a9c01d06a60fba48ac09318ba1aac63183190c32037c352845508920e34630891513e624d451449159d2a0a74832430d8bc22454939830c98d344f488b848d2259318e35586190d4a318a632c1410315318e22a8c5298c33a4414e9060861b0c34193906520d212348314c5d97fa048262dd18b1fa214248e74c15a852305262bc01d12611ad602d86150d6928a66a984bd14513106830829f221126d64da912e987b1d1c1e84b758b0216145ba4b198f1228ee51d85908d4b4d8c58c435385ce0d4c1f642e18d4a0b825f3c01d0c9e1cf48434b9181820bca58ccb1907a12dce8ce8b912326109a58cc5370e820f5a525c2a920991976a8f8aa28c87)) (q (ReplayFast.packedGroup 6 0x365626882d2911b22347d2916b06e243125acc57516b1364614f82b71cfd363615b82ab1cc9362e7a1810d1d7d36263e187208f6310441e741e78f6210520b6c1e702d92e4623b901a8407080c95d8b909b0f14cc1ec4d8382c604dc1014d7f806600f47214d7d81b203840144d7387365272522c0492a9a543409b83e8946b05cc37842fb946a291417d4d6f85a60f1ca454d6d9eea3e7c7d48e4b16763da2515cb0507ea28aa454c8a9120135ae25a84b3020624ea6b3c10d1de1359696394b50bae1562571d48b08ad0e7e3f5839f15c5358e0d98e109ac306cca65488d911a3e0c1c190ee911b0da41b58fd68e731ce44464d5d878e0f245664c1b98360b841f584269a9f140c7cf4b2f9f5a14148aa4acd965e14e23f0c7e11599353614783c90515352661c8be107a5323e113821f03f92e3616983c909a126a63d38163123a04e41d7494b86d23d72170c2e11295269e7d988e31eb9223644689a7097e26a2545c4ab08ad27164e284cd171904060808a8a920324041e847518ea2323a45ac5530bf222d234cca210d3135160fb81f10315350645984fd159a3dba69fc37f07023ef23d3c00f0f4d34f680c90c306de4552367c6cf283534ee8a588e3203934de2b9941e9a6724741d7453d8a3214f257bc75915ed34b600c9268943316042bf8a188d9b3ce459642fb946a0bea1f5d49b0ef60fac1f486cd27a125564aa8fa6948b159c2c08a44997f073c2aa4b9f973e2d0a64bcc9707ad2926524856914891ace3ad86b2982b1deca4d924690a31ebc428403980723bb2510ccbf14411ebe60a905106ce43d2386c7a30f561ebc386472589fe4102185c30b0e4a41241c18f5c9a4f120c24d91c29a47502c9874d2184f20a140fc81f30fd6345a58fc92d259527968af8ade878b2c7c1e289e49a3707d40914d1783f207cc3404a71855a0ae482644fd94e246547ed84fd1f710be6109855a829b0be429b814c99cb3b448434aff9a2e2bfa667c32916912bce57983b71655320602d861519c9318688984fd2255287e4bf80cd143d15f64cf857d12c505360a686aa984f31bc718437d984e0df41b28f7e984f3eb41b190ce85b70b6c6678c26817b02f413646d98eaa1e0a0a6c65f02990cee0868ec4842b0cec08881131c6d053617c814d0db248520a6c2f9029a346c64086d924ee4a04007801125be2f7457f8215012625bc5e78921042a024c630816d04b2421c2058dbc9a3733140a6c2f9059e1b6490a814d1aed1b66490935a829b053404986d89a3322a49ad414d85f20b3c68c801d1a2e245430e85350c8a1944224814c9a330b3c6404d1781c2036468ac17525951cbe05e872e984f0b6c6134d11877a2bba17cc6ab0cb6197c1e082f898e731cc4b742f99aee197c66282cf07820be43e886ad24661a3493989149a1b527c19042f985f21aaa681d13f228a1dc489e41c58f7e0714267476787ce1d9a17cc65b05f133f6415926499ef452c8ae848122d10ff612284ce85f30ff467b82d705f133de32f83fd05f30be41dc4cf58cbe32021fec3fd0d5533b62f58ce1864e3212629cce117b1298e0fd936a87fb35dc32f83fc82db05b44b143fd87fa191432884491242007430e8915017614e40a68a6f0a4e26fc2a4868d16ce163a0a6c0bb1242024c072859700961f240a6923314c50ff66bb865f17a6314c1fe4ce998761ab2512ca25139a0ef45184ce7817e11ca063c22d018d33664f483c3168127ce1b583831ef90a5614a8cd9092e27ca317c7a30c5d0a5688d913d08fe449a0a6c09304660a546a592670299257e11e895e92b3091411f8958906f20dc89b4ce5a57e18ea670d2d11149337e07080d91285336688b84852221335e19580e499ab043c78c453d8a7a13b2639cc7312b5333e17385e699971f0c97c820a998f0a9c1598e62998b012c93b46838bea1a0c21446d98db235dc0fd861c8db3245436c8d76877f288c23843b387660efa65bcce704cd245648a911b1a8a444a3b3c6730ecd149629289ac996b238c87e4cb3803a29f264dc4b902064d42621cc53188639aa643c4790bcd309e9c985e68e2707843798712980f235c30c4bc583fe55325bed12f1d2a0ac48074b4f8702440a5a3c7eb26a1212e425900a956728e41ad45838c2212ca2afc5830aea157a51bc48f22a5289e1b690c293b743ac1b6904493a7301c19149a196160fdc5a148c9a18a0db47d248c7a08213fc7ae472587021c92185c30b20391f6e46385218a421f6a446c4cd111922c645884cb2a2522c64ed89988fb71f6c8cd84951e55209645888248d2b12fc26689a08b4b264c5be8b2685f70bec51b453f897e2d3a10bcaf516722cc410b8b0a89cb13941c0836721a91396819836b1ffd0fe655984e48637324c81041d1998e1a5204bc2251191025694b938d07f1022e22a8cb3012e024c00e808b012a2dcc49480d708960c6c2998119023601040e885a50a7e51544ff896714720094387cda1217d14fe4dc8c87077f0efc4e941d18e66309c1e740958636025c0208065014a14cc08c811b04be1c3c4948451012a1694a274095812e010403280a502360464a28825f1252037c39f944f147204fc0ff8093073e20a429f81d10b22109c3c480948e1f025c020806516e60292201c7ab17890c6e659808b012e024c083870f07aa0f0402b844b003a) (q (ReplayFast.packedGroup 6 0x9340908bd726b24dd414885370312041c22b88bb0876522c2ea85d70c1a029c18c89d5028215363fd80830fd222942a6848d09022edc8da454d884a24fc6758b3b17f50c260d988c9013e0e3412693750a6a0c2422782c90cb219342a6801d063a48b42ac82fb08ba3edc1bf902c8a9b0c2432c82c9089e0f1c0d988c9049a4dd429b85350b22007418e8087245a021459986f10a990c261e388c9013e09345eb937b0aa25424184932e8aa30f1c0d988c9013e09340908bd726b24dd429b8535020e115c45d843b291617542eb80a7063227542a8878918362ada2a8c591166615446fec093020e28f4a2f8ab6936b39644da4dfb89ce16ca6d7cfd323a646342848a0499d743dc7f1837123c50c2618482d29193027c4644bcb9f2a444c27f912a902320449214bc997920b62464c53716e6048412688c9024a36bc40d4b9580922f2a464c121172a33ac064824d012606cc1648c3f024a03fc29a865900ae10c46fd946f0dde06442ee817313aa1dfc4648c209bf703fc0498c1f88620c2a5cac121183e0b6416b804b049a09e41428bbd02f208945ca4c1f824209346fd921d2536172c9ba8c1e9bf70b4c12681a7024209e4142832b078e10ec74381208df31be49444df784be01c40144c238b964cba398c5cb11750cfe19f873094e329c461140a78b96029a6fac759290d37ce3868526947343dc51c8f069bdf1b046f791a10be6467a6f7c5eb1bdd2ade55b91529bdf17b48d14ded86d63a2a6f3ced307063952649cc93188b31147dd4db59d9e0a748454d278f424f82649cc9307063ee47bb8e4d0d6a3daa649d07d23423ad435a90ac988b0e0c8d14ab7a2a23a7c83686b5213d289e513901886df3b14731836f1d112aa67fa83271fd918ae1d383ab0c564c4a4fcd43522820aac80a431b992627e418d40c38a9e030a51ccd270912460a441c883188910c62188aa9156d03060c58a390181252e4649003129640726d1d04f1fbe0db48794499893209044cc4bad845a051c080495f8476257a5c7c93d1da1139634c88510916139254ec65f07b10e7e00e891d073e0eba4f4c04b04e9126655c89e8860b0c1424c4a37975a28da549ca93152e2e3c54e462f8f0618bc36c4a37946e3c8a0efcf471faa077c8b44d419b460adc14f8e789a7b125c2408fc89547015c551412381d207e409144e589ca34f240bcf6f09fa205c6a04b3d8af22cf2578ceed1e920e1476d4ab9848a2bc2403cdb5100d0cfe19f857f1571379602b8a989a3703a40248d1a9bc701ac2aa4de1835e022a663c0b50209178e45985e309f9330e07b826698ef331c63b4c6b998631aa6efc33115bd375e02481629bab44b488984f7225536b629b86ee9b171a8c6664c7f88aa05320f3c5ef03cd2cf62b08b3c98132ea41e8435d9d460a7483842f9981251d417c418d86ba06324c4c12d13112dd663f942716e904460888d8a9a6f056411b4c41a6a20532609c16328c6375a5bec9af14c5223639c888c94e743a48b2836720850ae65be82b91d820abc73142b985720ab48224a7194e23b241578e64938f10e4511484382c2306a17fd1a51d7e410c17f91ca8d6b0a7435a449d908612720f3c03303cd001e14f8006906b0a8c6ea457ba90a36b21aec57b138d0306060835c87e70fcc67d410382064f4a2edc5db1069098e1318a72973714a45cd42e9844a0ba22b1c59d0ac5005620880148d6b1a7c35a477984921de25c9c25f17251e7e024879e9747399c6204a498f8e304a2afcd37174506360c6855f1491376e32685e69acb35942e792c69623212ca8691f295c7212c90b91f288772b8c1694401887636fa1f9c3f308022c42088c113022238ea6ebc1350a4d25f622482d892b304e490b86cf06a91f9657182d6818f031c1d544cb819a25f20e1c4cb263900be01781c30a121f942a94357848625620a0c35906ae050495e4981878e3baa4bfc97f0992132c4c0497f92fe133455b4dd58e361eda46bc5d70e16235a6b5cc6d18c331848994c71866a263a11bc279050a08da53dc2792aba0b42425c84b1ad631c453d8f5898e30ddc1ba8f669097212c638901707063d5a6e8c44905ad1c363cd870c969f3364265953e959f2d3c567837706f6407247ecc3511f9373e50c8c7e969f2b3c5a7900e996b32d48054dcd848a55126cfc44f08a20b626b5c37906e60dec7d64b8980f212e21bec37d22452d861ac835306ad2d5696483c317a9271e2c28b888f3b12cc25a879d1b3d085e10b8b2690270f2440982d2936f37146b549ab935613342608b609357271c25f89aa9347268c26684c116a9268e4db84bf1345372622882d29acb52d40e78d6486770cec7a44dc38aea143a454c8a907a135760088d4f9c26175c93449c98a0e353a0b5c3d31aba05ac29c49c5938a132426589c89b7f040425c4dbd9f3e0e148aa4db5881e0d526d9c04705f1138627081fc9b63040400984b49b5b00746378012951306e404540a18142295e04f808a92f31f2ca24433d867a295c544833512f136aea99899e9b07360c1024da39d920a7484445fba032455474f906d0bf6044c3f64b9191c62e426cfc21f0b7526c625f8b168d2b1a544d884c116a12e262b78b8896672ccc1ab4cbba93e32ea5c1c4b90fba2e0a6cec6fb291136660c88acc919323241bf83671f051b4e584839b0da5) (ReplayFast.packedGroup 6 0x3c9c55e42fd813a0776023816b81be0582058c1dd029e0c4204ec16b0e8e048404e80b102d60b240498c3b11220bf204ec16b0162035c00e80dd008e0f4c48e82c9063a0b0c2249407013902c60b582510ba62f5c3268659003a0b242f480b101b62aac997804700ae37941e983f9157e0d340a28cfb25c902c60b586590c9a17a412888310ba60b245de804d016117a600e87cb0db102c6058830b1582123429e45d38c9a196416182c90522011c1e980dd071a09445eb85e901be0c745ef8673034e0b842ca922d05ea174a2f4c31d003a31f449b89a50bcd174e023844f19ee17ec5198b910f5a45da2d9c057153d165612893608ab31f1caa586b3170d12f69758781299d05ae09084bd01b609240b5859502ee172c2ac459582d60b4c2adc39b07f114f66de9018897b156c29e816b16ba20b425e83c90e8a204c4034345904e0d122adc16b05a614f41cd937b0aa21566997843a8aa3172c2e78cac8a8317340f5453d82d60fe227ac079004909ce3128272897b05ac169804723f60fe221ec17f087a501a243c6a322010bbe07e80ff182227520eec057143505ae090804b05760e34177878911d605ac90e92230b9a07720b5c38d11d61e2402383192a12210c0b542ef9062048402582bb090e14f490e92230bd217340ee80d516de0bbc4ea84bd020e379427a831119261fec1f5815300663dbc27e8dcb15cd12f66f28107097a0c420eec0b11a12077229ec0df06321654a84949b05c205ae0238093020e09f46b689d102d5121e29e848683bb011c04981071bca07748f889d11ad914f615d954b071a048412e8291008e037c1358319257a54242a887cb0b0e18bc29e853307a60e3c2a0809328be041c6fe8a2b09b2372c7b784fd0a1213fc59d90b68aa320c4023809314761e6c3e383d3071e0ebc60a854126ce517a2a0c0931bfa09f43608817165113d608380571bca0c4467d84bd82a635b2243c09300ae0c446f281531b962a8223ac51d13590e4e23a876703c10c4602b804713b107660ec888684ff13d4220424d8c2a09fa0b5c0470126150204fc82b13a9027656683d3126e05aa043c7e70c79021639d81ba808f011c0d883110109011e0428047045209c406f8b73010a08cc126809d024902160428093010e14dc24385d2810f021c04f80472a82035406d824d14fa2c7c1c98938890f021c04f80472a82035406d824d003a29f458f8777072703f43cf4087810e011c08f9540810f06cc29b8535010a027c023954101be093404982c9071a4dd447582fd010e36b217ec057183d06ee069946e810b027c0424177871a3652042c047049a02140ad8159024232cc62b879e810b0bf402380df010a2dca08fc0df16e50216023824d010a0e4c0dd815b02b21e3408f8177090e037c3fe41bb808e09340dd4085878e011c1268121071a2f5c9ba80db01be12f4a848085265d12f645d8dff08750bf617e804689272d4425e8b7083b321f454941d38eb6069e3e5878280df01bc3be822a8207007496288dd0db1021ea37877f02e502165d782d2808f027c18894e5008e2324aa0808701ba027c00e80d712724caca84844f010a14bc29a81030f12069c5388c2d05f6509c0ec8d52834f024c2e28ace82072324aa0804701ba4cbc2e69273010e027c00e80d7127214bc2e792c70a6a16441c685b2808f539404388c92a82037404f801d01ae24e40ba8085034e011c29b8535049a024c90f8571092618ac2e292151baa297a023c01d0a6a2324126954101ae03742c8817503a61d0c2a78103008d153647f90288927027c12685710c5623f430c8c4283a723240428087003a55040d385350b22165c3ac80dd013e035c49c852f0a6e0934049946d092648ec90f81d30ab6153433f89d4834f037404f80d712720934a728bd7034d15362a6801d08ae22ec98885cb0baa029c68c8ae28a9b175c06988ba834f4a3c9408730810f021c0d381b3010a14bc29b809f11925424aa080dd265e17342a640878126021429b80870cfe232429781a70366027caa08cc50a9b0e3406e80d7003a09340c580fd12620c741798c89126e0f42043c09f071a027c22b88c90a6a14dc2978085010e007404981a7036609340c58743001622eca5185cb0baa175c4ea9541125215343e989ed1b42281462d88048a9b1e246fa81911dca051a043c09f071a2324aa080dd0a6a16442cb8759034e093445f8093010a14bc29b818b010e19fc4ea855b09e24b141798c62810f069c126818b01fa1d0c29a85910b2e1d6445f81b3010a14bc04f84571176305c98885d50c1a1dfc4ea855b09e24b1417981890126041c6d092871b5e3adc15b8bf90a9a28f2042c085010e0506a848d9e810f027c464824d26ea2f5c04280870cb24d649bd881b0ae2487c1c685370a6a024c0a08dad28de28d42ee877f13aa155417d845d1b420c26874835f2259050629a80930e1d021e3f288bb05060b5a042c24d11922f5c9ac9375013e0c242128085010e48b44ea831d0baa0b2445d4087884a232404f829105ea062408380870366232404f824d02422f5c9ba853705920c6445d80a70f12306c22e4087884a1fec6108083249a049a042c3090366232404f838d049a4dd429785370a6a16442cb801d010e05041648659063a48b42d9808509e21bc41fc4141884a0f1c0d988c9013e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c3ab9263004e080c0e592651229072e3c4802704060c8435c8f10830b1e9c97440978e7242fa013c0f3012e484c3e38027012e484c37386e9030a17543ab8b610f8e1e1c1d986431482080c07981cb06421ae4441835f14721a7c8718f090906434a0c2c09724260ecc32181850397037c2574185812e484c1d986430686072c3d381848687025c90983210766190c1799419039a214c0c2ca95095d057e22582d6812f1044101934f012e0f0429c9243030a1c44438815f0b162f9421b80c713e9057e04b83c1269e14e470382830e2221c4921801d0f124f2c36385e70c0e057c9da8343126d057e3c4801d012e0f049a785391c0e0a0c92186c72796179c30382d119b2080c4a894f508c210dc9789273169e15cc5b1409781e600743e387070e921ba437380970eb61d5c3be875506460a0c0af87a729e64cb45d080e10fc90c8e3838cdf240a138a0afc20517be27a418e409781e61f1c38387490dce1ba49358411040600743c381e1124e18446a1815f0d2e4ed404b863729b2006419080c781be345a04bc3a3012e038406c8ba0812f00740638323009e025a0afc70719be138c0af809712a6013c572837311050c2615e832485a328a44f3420384060b74302839e840754241929263073e173493295092a9603cc52382030f1207ec06f934f04471ce41854203888612ca079c2030f12088c06f954b01e60b449a7830905920c7435c83e514a61ce21f2c2030f12088c0fd80f306120b2418543098612080c3c4822303f6007407080d902ea1154965430981e6080c3c4822303f60f940119263269e13cc00e830907f113ce07982030f12088c0fd80df07ca008c16882bf0592337c90994c515762e2caad8a6086131dec18443e5803a1f1c32586570db1088e101878906421ae42278d1e8407088c1f29205040a4ebc07983210cc213cc15f82c9075a214ca0c93cb040513ce111832488c34f2c3f243e581e6088c190858b23ba118443482231a3d0b7e69983d284470b7c0798661269e14e40798223275e00743308a6f0bfe1bc436284490a4d0c26224853914de149a16fc5ff01e6088c693866105a24d3c37893cb05be1b1ca0c80d901c2037c5ef831d0592157c051801d02ea091c96b8b1f0f3e01a4010873906124592111c0f30cc24f2c0fd80c928fa088c61f831d01e607cc32685ff003a179c29e86c70c4d088e07981fb03e61dfc06c80e101be193433085ff05a200749a782bf05920b2c37893cb040e183436286c707ca088c5d68b6f14de05d429c43e597ba484c55d8c4e84532e0c93940238f36008a079c0f301be0b442e840f381e6180c19240f3864a11549408097191e0b440798247259619548c087470cc64bb4069861f16d60f42079d28105a2007493b8011045203cc31086630eaa2e1a114c3e50452327a1f2c2d103761ca4102877d0efe00740f0847918062572079c0f30f8e00744a2878281e7025c1f282d1269e198c069861f09e603ca29ec77f0efa135c643439f81c24cba168c01d127a421c168947d05bb542419242d1803a24f484386510cbe196c1cf93cb0f92007416882dd18110e7e1cf801d127a421c32886450cbe196c29e85e70d8e49dc662933d001a025c3199351115118ce404828d029914f63468b66873f1f2400e893d0f0e421c32f81fb073d0a262089471051205321cfd32d06490d2e69f853c85bb0b44049801d0f561ecc96d954b0d221a34347895d07a20f640bc8247064a07cc07080d916de345c1cf810500161b1ca37845685a300741a587b325b61a4434782d1064a024c0fc81f301c20364600814d0e06041442e42d1803a552c346868f12ba4b6c3488093063a0c9426182f303f207cca0c86c728de0b6416881050c660b721a5c7c9275626ec32889bb0f92007432287550fce2ea41a547e78f9200744dd86450db21cec9e5434b8f92007436c895d186e48541a58c7e8fcb0814191820384060bcc12387a68f5b17dc65b40a7814e181c553478d8f121e1c05386070ea91e0685e8d3d1f6e12147d8477787a624cc1ec4767820209b2398c5cf0b9634b4709441ba4ae510ca0640ab883602aa0e0c1c125e51c5e61d944d25b11c3e0fd8bc48e0b0b0c5b246c18312022a106c16f076a0832108c6fb0e9a1354a1e887510ee21fc44b821125611ace02393650ce7022c090463d808e022c092438984860e240ca462ba0ea283483d462581263682306d57107521b1c2f345fb88220ee22edc9bd186630722ecc7051255174e8c7917f090a462a21dc49716bd0d766c28d4a85d702849b0426f8d521a342ed8ed1149109861608de082ef00c4a4740bd82b605641308029128e02f2082c0610209027e1378db4813b0d7415b829f1ce102561758747013a174c04a878903f6048204ac12105d61ccc3a2809d0ba607bc0fd80df0092092400e81770792024c4188125093a1d0c49885d9013e04ec38b8c290876025491141778242027417585d300a2037c5a582490792308c0bb45d3813a0bf6023816085d70bac090427783c20e8413b42eb8ba620c41c682c3013a0074024804705fa246c24e824901aa07ec1318aab0e860bac09d806b0cb20f4c201c403075d174e00e809d0092011c17e891b0ffa092406a81fb1062049424e87431262098c09d87171bc61e24049805719f61e2413e8aad156a) (q (ReplayFast.packedGroup 6 0x1bbc8338dd717421cdc27584af0cda0a5204bcc2703de174400e81bb009205640d881b304da08dc08082d701e614d46d6809686871db4171c4af0c6e2d52144c79b0f461eac1a1422f83f60b8a0ddc1bb051208bc1ee83f30f52103c0d38dab14c20b843718d8087e70bf41eec221045e1e840fd85ba845f08bc0fd81bb0f4228ea117c1bb07e60f7411780c9114221421f9c7a103761ea43c2828907e612f42d98b4301be161451644bd8f4206ec3d487850af215cc59643f3a47215e46d543dd819208bc450828903761ea43d0878507ba48e46d585791c3234a41b58d7487bb351c064822f114206ec1428279020e011c1f984bd07ba0ec44ff95730bf50f762cc828507ba34bc6878cef16761fc41638bba87bb16643d487a10f0a195c1ee87710ee638a232bc28519e635e469c8b3b0fe20b1c5e143dd87ba0dac68543dd850a103c1ee44bd87e6351c064822f114206ec14287a9081e1e8451f8785097a357c69c8cf11a1e1dc41eec32707ba2b4225ecd47050a104432b8391097a0c9c6858cf30ee22bea32bc65706ee344a25ec411158e15e456243f3819208bc4508599051206ec69483f3147e35541af8d7487e70a146a38d01064e011c08384111c1a239c5f1808b058e37ac6aa89ff1b1508be11782890ba208bc11982210c7908be3a88411045e06cc1e9422f8ea20f346b481bb050a09e411787a902c207ec25e878d01be48741f9478d8f6608cc1448751079a05846b48443097208843d081fb0b7606eca8487390d311d46228828504f2113c16b43f3881e0fcc3a842898f661e84354865f050a09e42088455089e2e140a641bb8f661e8435681bb14021f5413081bb0512280412e87a10e761bbc3c680f305c731bca364289837628043ea8289142e07740d8841110a60a1420782e30f62343c6ac8d5b15d633c23d8c411095d0b8e20884af1a710a260dd932d050a09e4a3882d681030a142078411100202041938d0719de341434f8349161902062088801050a02041a48bbb1a6234bc2f5869f190902062078ac880072274451881f0d760b8c00180808377201440685d1037620143d487a126560a220ddc1b11012204440287b1037635646458285177e0a4c4974811882220141d9480d900a011c0b583a29013201404541bb900a1ea43d08455089e1cec14481ba900b51c453d82848ffb4d0c9ca934a8edb340c88691070eda442a1d7cd33075e03746ab43e987d21d8c1a785e7050634623f3c04f0c0e532c29b81908ac315842b68a868fcb011c04a83d88f7321542648b448f6b025416c472981420b645b9464b8142374231dd4d9109518ce51b8c2e873b1e6c1ce8806888f1f1c58c4433808e06b40d08cd688473e4c96442998a121ed2130c047215e0582082c2c10115032e02b82a926f90006065900904c2417c877865721f20a6430a80011d1e00c43064001a1f6032c8048633006e3c2c01d8f8b007e43540008423003a098482f865721f2185414c85f121de34d434e863b113a1f5c22390dd2a0e10cc87284a301762ffc08287dd03ea2e92319c26120be195c87c86150196402414c860d21dd108e05084228c1b015c65e8ae88847032c804810704c2417c32b90f91d1e016c02b8422872f015c089937c85271854487880f0fb2203491285fd0526015ca7f8d1d0fd9098632b90f90c9643ec06590090cae43e41558057072e43743478e8f21de4efc01d8f8b04c247ca1cbc3970c1a43bc08984471d1d0e5e1cb90d48c1b18cc30684511d1d183606590090cae43e402b894d0c191a5e02e92aa8caf115474786570196402415480570bfa112487790dd02264eea349c1ad17291a3e2f882b118a503de2f880f7259d1a362f882b100ba05da331c7070f21195e22790d48197032c319c63321a9032e30480cb2182433c1ba93351f15192e34f90fa8c870afc03b40cb89e63a3c87d80cb147e43e42f5863321aa4a84a8b921d0522417c34f861500b632145db83271146424c35d831918163c2a319d0fb072f123487740cb89e63a3c87d80cb0096188487c85eb072e4354a8b921d20be0c6434f8ce1212518861649276872f032c7c584f31d1e43ec69a83970126011c04a929d01be0adc34f8286872f43ec2fa80cb09e63a3c1cb82bb20be1a7c6428a07064e424a1cbc9e90b9a0adc24b848121ea4394a3f839714bd032e87d80cb1e15187e2a491dc8c1b110c86e44f3858e2a22270c2c11511120e023809314811186163809487cb19a433390b087472dcc19b435d9b2233020f4d34f03f61e2439f869b29ea2b320c2c2bb07b1009e101802703d206146e0434383c21b2c9e58206830b061401382030c3a24542c5877d24ca49f49e586930d960d742cc41e9804e07a41018d7683d3037c101802701e6187435581fb15763e6a0e5c9f108e506161d180df03d20e8c06f9263269e03cc01187910a7209240c2834303961e843c483e508c2495ca3192d52832120a230c0df0a72296c29343e5845a0f9491843a3a69e03cc01187910a72072c3e487b90f12009c10183a308c112ce4f991c71f39120e02789d288c3157422b807517aa48e455d819687cb0074112821d045a29bc27043a3886e1ce456794c51c2242fa1a1d34f01e6008c3c8853903961f2493180272486204421b844b06861ce45678e1129890d0e06f81208397) (ReplayFast.packedGroup 6 0x47431887b30f42176c06481bb0f6e228461f839109e61aa404085db019206ec61f86350f661e8408e863107221aa42798285053e16642078411020e011c06f83d30e2a021c5f580a9178518d63d987a1023a18c42ed80c9037630fc1c886a909e62284142829f0b32104496c94d3020e011c1e98715010e2eec5d3837117e10e4631a85db019206ec45087b7023a18c43d987a108221aa440086e5050a34e41c88d128c6b176c06481bb11421edc08e8093008e1b942088d391af61a7c52045db881e18d4a4f85db0b3118d62cc8635180a126c6834635850a0c9c02b8321151d04762cc811d151a047434b80c90376228463a83691a5d047608e8599081e18d468685da8fdf0fd44c746358d2e03240dd87b7114230fc31a81bb0dcb1b94623836919dd1a5e6bc8697019206ec4508c55187e344c31a83631a711a5e2cc8c0f093635ea08ec7ef1af2047406481bb114230fc68986350d2e34e23f7c285081e1fbc06481bb28d6228461f805710c234144c68d2e90c318d45fb8cef0d2e33c23f7c599151a047608e89748f6f03240dd891e8dcb0a1419386e5189e0da468746e5850a10441ba8ac30722312234bc057050a10441c88a908c6b0b2431a44238846011c9094673a426011c956408780b600cc2f78615010d18d62088c3c8bdb1b14a3240ab9156226445385ed0d6e02ac31a86e48bf31df43bf825687cf188c60343e1820212d2022c04511dd0c5e4f4832082cf025c02380df297d01de027825d03661cfc144832280570b249508cc502ce166403b802b0c42004451f860322a60f9c3db83e1062d0f9e6229152862f0da4869416793f6059c51f8ea51bce059c4fd80770c060c5a1f0c39d29b22cd410283e0862f0c5c75243e187ce2de419943178e7a06441b48e8c82cf180c3a3816703221124310800d00220b240b38d4f0fde01dc66292a1062e45dc791887520e61424086829d11090c5e1648cc525421f3c1c1807682cf188400682c926a2059c3a382c9010a248448041678592331403b83170c4200349a88166862f3c241b88f5282cf11243f782c9198a059c03b92a10642043418b85f90a120dc4442829d20b901de1648a3f198a3b84950867280570b246628a3f13f60f8472a8ee1021a28fc1f082c913f63954310802b00ee3dc422487471f8223841c783d08ce73eec2478fd488170a74a6b8c670d2d0f864fd82c9198a0f84310800d0ce6102c459829d26a22182459c15512e521867b990728f6f0b24662832102cd102e08681131e8d0f8698b8ea4873b0e743638b35081653643bf877d03c20f845ed44198a32218218bcca508f90c0e18183171e050a9615287b68167106405993ec912f012c18c943291235424459461b80ba186c14e94c29107012c93e80bb0b2a0392430c977003e218243fc1130675140628092e490eb17cc2fc915290bb2b845358331133d21568dc91d509123d22052c0a101491dc63b88fde90a727ac9164843858e022a409d2a9297e04d431b48118eaa1e1a2fdc5fb1022120423d918d1086204c2fb8265102211eca3e804d1be2474c22884431d82469c02e83851fa607ec219827b28ee4942428c0e5098603a2421c81108f612148e54813902211ec24088132319209e3038a028ef7162c3bd4813902211eca849044902346d450485fb092246fc40988111f95205e12993c4902707ec0268dd908660582408ca090bf651f48e29509070a40f22fdc5fb092a30322fdc5fb1e891e7e0dd8bd08f1706ec3cf469383761a4a2b5c5ef17b107062b581c08877123421d44018376346a00dc01b0801149610e8524899f15d4267439d8f560e721f8c3c9011507560ea83f089332ae424c45ab847e257a187c069061d038e02480e303ea06ec3c545478b56151c0238dcc901b055c6a44809971a0b62402c29111f91fc640982d88f7f01046d842db803a0b6a174c52905d1158e3df85628803003420046d996ae2e7a323c01d0db1149611685248a7f1aaca8a86470bcd133e12184ce8927124c264853e8f6312342458477238108f632c8dda847708ec11e895a8f53011c04a83ce84ff146413f4283a3ea179c1418358823b028408e478d85a60f623c2c27b04c519ce023867280ef0b2403b47739fae3f9c3b9848d1f791dce227877308a2395a3b9c77302263f5a3b9cfe50ee63b8c026805708863f0c4a695031ecd1dce7f384951fad1d7e01f85f100ae0aac661475180823c7232bc3610001019ea64930f09761e8c03345fb891246d2275c279050a5214034806d16dd12f6227814c88eb1b1423a4403812e2f3453f43e983f61e2204bc3e9012d06760dd8049033a0b5c69b843287e752149a843e98d56180c32f89e886470f4c1ec82bb1351025e04b832300923582191c097027217441358319003a06ec0248323034206b4195843303de25641f485e506b50f760dd819c864704e418c92a9004e07ec4ac8237064625c45aa83dc87d30fbc1f4875f242d0f763c4876d1b550a569d792db046107a6517953b12c5025e11781bb0092309c0fa809709f6542418c81310ba209ac024829505760b2416381e907b90d0e299834287bb2f5402481631b560ec411681f503de00740dd80190d02298422b84ad086e100ca918db702e20d0e0849238852b08b42e880492a120364135801d0376009c6d583430512))) (q (ReplayFast.packedGroup 6 0xc54479412f8d7e04cc09741ab8a361dfc336419f81ca067c0d5832a827f21ac09f890b2a1210fa09fc86b027e10fe21f88f489f3152493e84190fbd10fe1c088e8827f13e418a88f311ca21ac2818909006604fc36e8880827f04fc2ce859b090223642a48883167104fe0fd800906e223e421f813e8a0721ac2818507001104fe24088d88237120446c80bb0af6046408d8a57027e1bd2283c38311d1140e18a88f30142100a27cc8e5120a13e424b890a89f321ac27c80092a120e1447a44f9920a13e4435844f120e140c28b88808a07167c960886708a22134484844328d2216a27cc86b09f2140c28388811216002428bd3350b9e4b1c2978640862b239424d890b089e1144a848907121223d422183150a2e216a18ac31516d924de532833115b524ce2f5809d1a4916862d0859f261124be02b82a904cd24ae34f875e818f07e40f98063018d13b627692c30b1231ba127c74f049d22fe1d98637078118ae45f862a818301b414080c0923f113c6bb491d9d363a5424a8e34872f01741cb490f80ae244a47fc5fb23a123f600b80bc8133007404c808d053d23be9a786ee8fdf1fbc4b143af8892113c1d78c7e91cf18c404e48e18052139c49148dd87ea317246dc54725f5232634e868e917f22fc247849b210922fe77d848d1ded1ea611380c30b8617745114727844a0694393408181021ea21cec081073901de040807688eb020423a428981020a2227dc08109f51ed604087b48fcb02043f2429581020a52219c08108651c3e040870e818f020406340a78102029a230c08108c114f6040853c812b020404a45598102156213bc08104ed02f604080bc9167020451a439381020e4a037c08100dd22ae0408bc88247020409148a781023002060c081018122860408cd6913302046a248098102202243ac08119f921860408c36905702045b745258102149240fc081168d1c4e04087128fd70204559466d810219b211ac081046919be040866e8f6f02044154173810205ca3d9c081177909b6040826c8e13020438447a181022eaa396c0810e591e7e04087ea893b020424e400b8102002a393c0810e4d1c0e04087028de7020437946cb81021b2a0aec08102b91a0604086808ccb0204332460f8102183a2d3c0810b4d168e04085a28657020419544d78102135a3a1c0810e8511e60408478827f020409f438781020e1a031c08100c5096604082588ecf020446d4231810208c2115c081045507fe04081fe83c302040f0418b8102062a397d2772542003462046e582aa1aa636f87728d2f0fd41a2466b81021cbc179463d801e51ea055c081048e0cac05542ffa25a473c17f871b239518e61b4836b0ee518d6040815902b607c43b345e3a71e18e22edc79f14ad0d7633082d8853f020412389e084df2f9c137429b80220d345d041678a6a022a057c52f09e10276148809d011606e404e845102ce0a7c1ae829b20f202bc24d8ef886bb059c0578f14853f450414d908a815f02744dc81670522022c0238403015e0a6c7cc8ba328aa0e0c8a140af82ce41e4057908a82cf0a4404e808b0372027414f82b520d2114483180af891a26d2055c2470c51027e1488a88813b02bc04e80ab093639f204ec0ab16120a4404e80af02ce0a7c04f8e330a12012ca29835c82cf02bc055809d16120a4471e804b28a60d7426885091ca502be2ed80ab96120a4405582b7053a4a8483c40ab96120a44055829f254239ca055cb0905224a84758409d96120a442ed809d0156027c71e8e53265a0d7462f81671bd9027e04e8b0905220a7c7198e4518be025c057809f0126011c06f869f148a517a055c5db00ae2c2414885e3053e38cc02580af13d2027ca298e6d0b9a1a7c240849706ba19a49088e751a821dbc05580bb137e39da2f1c5db16120a4471e804b28a60e0c1ae45db856e0a74845848d2105166636284de8ad706cca3144f385761cc413a41bba29606ec3f384f2844324dc1408220837702040dd44f3a1a20d7c889448599ee153468f837f09e6463c8bf8fb3090a13a48c544f388fe13a47e284811fa913a609c946c88ff10ec8db847f2399134604080490806011c054816302c207d40ff43af8d22326a1a2c3cf1f3e0ebc7d28fab0d3e17ac1e78f9f09a2392c15b811308863e846588345114913461e784511f3d124e6b88411913a001e40f9225000d103e15f92ec879f3eac2468fa4875f113c7d44303a74215aa180c30321760c047a9439186e60d7c1ba8f54850b02842ca423b881a2b52119c17b0b75088617382e5192905ae26181bd064903ee07d804b01520974498822d044e312c26f40fb8102012c31080a904ba24c407e811901fe089c04a929d04ea4a8406f85cb0b9a275407d84570c1611046fd8b9b05f62d8a07dc081012a087c98980fd01fe024c22b860b0882171428c85e3092502a607d80a9008e05ac50040fb810206ec040825d009624c409c811901f6087c023809518be09d42e59313079e1f9438383ae8377181c03b40a9808e05ac040821f04ba012c498813901fa046407f8227243a4a6c5e680a90b961344921926e81672cac6d489e68153046494e929b0c06020423082d6810f19ac05940818152020414282790376021c6e441bb8f6608cc3d082210c7a1ab42e8411d847613a44e640a9aa120202043c44f0103) (q (ReplayFast.packedGroup 6 0x250406340558046018c26f806500aa008c3bf86e700f2135a032c0630046181c02a877d0efe03cc054945313d2003c19080f500ca1bc40c884d728324a7a07ac77f003a175c2e485d080c7018c04bc0a901e601ce35585d080c70c7401180550efa1dfc2ae83b101e61b54054934f00c6019403c89bb03c248e496486f71b12389c461888f038616b2032c66f1491018e261801d064a038402a81f303f203cc03282d300c600a418e80230efa172c2ea85d705e650641a68cd30322031c4a0872c80cb015419281f903e6008c3be877f01e602a42fc84eb051603d413b880900f101560118073012e0c9418e805500ca47eca0c819c80cb080c0398023012e0c74137824280ab0c94070831d01e6080c4c2826f25b626ec17a80a9003a4d3c0c482471a6e05d430b8201053e073c02a806500e2477425d8c210e7251dc0bb8eb6812f181c15d949513d20812039c20304de03cc96d89bb0762008c36a80a9003a4d3c2e88097079a0f1c96488011c4e1bf408c8a1704d205d40d1829f00e610b439088c310f24dc42979522834747f4130861682330b4c0d181af0c2e046204bc20304de03cc96d89bb0762008c054934f0ba248e45ea8097063a0b4c12180752592389c5308abb0ae6065a04bc20304de03cc96d89bb004602a400e860703960c8404b82df0f8e0a549358abb0baa11cc3c042df815200740118203275e09bc07992db1376174413493c10d8e1b9c16f41cb8152080c07992db1376174413481cb04df036465581428397080c18c8143040a19d4a3181ca84871f1c33793a705e506769e58bde82330264169410380460c9419087e728320bcc47e8320804704641218103004e03cc054801d004606741374023848603cc67280a914c2040c011879125921b7c3c4820306421ae423e428d84c62e82137c0a315fd040e3c4828d02060fe43bd805705d602a49a7826f12fe0c2a137c28d04de040c05482032592298436f88250ee60dfc97242eb8f92046400e8ce50ca61e0a146c28d02320b24672428d851a080c90e428d8152298408c82bb058e0b2422b828d1bde09bc081829105d614bc28c83d309fa22447b7838f0c2a016c1269225113a35c45db8a3d1b9614248ea42eba69e02a41d8826f051a4b2491c8d9d2a450a36054934f04ff070c91c426f8e8e09bc101827e84df04641e487c7020602a400e934f04fe3884137954b170e15643238757051a0aec317843911190a368ff81eb83d60c9213fc11901521c5a081c02307d2046400e8243040603cc710832506421e2402781f10366358c3d383230f8e040a121c119015212940548ce525b107660ad829e828f1e7c1464119823202a419b4119815203cc67285d081fb05e414f40db812a2dca054c6b301b602a443480df16e602a41a0811923ca542430087b481530d0408c80fd044e036c06f82eb003a24c45b984851c36090c2e585cf0cb2115c13f81470f6a02a40ec4147887e037c5b986590b9e0d049a785b3276a0464116822701b60c5400e893108ca181c1ee814716ee0b62242c0d508de162c6f1813b0ef1090e06f8341269e16cc21f93b5023203f418a801d1c36090c232877918764d3c023877f0efa078433b87010e1a14e2232d4f503f628046f2857314e5090e06f8b730682046407e831501aa036c04a81d904c642fa0ecc43f01be0d049a785b30622090c02b93b5044e0bac18a88eb0aba07642d7443f8682036c18a80df05d654e4a35922d0b9a506491191e509090f7608c82d301f60b5a1a0c24901420492175c24905d50c5612482eb269e1acc06f890e84c302a4201413f93922cba099c8d7194e0532097c7c5294a200a03bcf450d3e3d1a004c5ff09ae179a002c0090892001442d4009800a216c03b800911ea23dc1b988e880130024221890a801304bc03b88f5120e04cc004843f11021464278836d11f104ce483807711ea04cc09f81b30bda19c4232888109ee241203bc12f00ea098403b88f711d20dd4004426180ee04cc09f840314024cb42898260825f2424002844b10b501de09f81330096285ca29869b05221f5403b8be9062a2ecc5dc8bed10461a7c1a04077825e01dc099813f0faa012c34d859907ba338c21f8cdc87bb241c21f83dd19fd10fe27f933708290f762f7842503ce338434f8522825f04cc09f87d500961a6c4838903025e33e46d2869f19d901de09f860700ee002218ac133027e012c34d87d517662ee40038bec830704ec0248047073200740f781f5155624c40c1818a846f011c1ee41ab9072011c531411b809204ec9b5823701cd001609780050266242c440811b0b9a239424088d9092e51fc482411b800a2204097890b03560074099843f120a2394240811b062a236221fc49711c90c5609f86c5026624942a494a928fe205c2c7851b0efe1eda0d5c13f000a2204362812f121610b409984570e7651d4472848111b2125c05d89050a9206aca544005825e0014485412f827e51f40994005800a13dc27f8315087e04ba18ac31509b613742d087d70c2622745db8c7a89bb04cc47c84e91209136e09980090092136c0fd857111f1136e09f8e0f1a5617fc5bd43159212002409980410362532c47c4005800a20fc3eb8314800b16742cf843f09ba136c00285bf085110fe433884d062b4d4c18a85a112110c5622a89068267) (ReplayFast.packedGroup 6 0x2540b082490046213c377873d101112c61d18043009e0b6432f92d90086012409040398c8a2e0201bc039007e00dc7944039807240a224fc87b1222248a230c66727cd10ce0b0841b8046253a20ad35112761a9a204c70712850fc63e08aa087c3015c55243cba53a534c23043998bae173c1458be087272afc557436385ea0bfe5818e2e85f7184c4ef428f87960fc208bc345022e0de41b18ffc850f013c2b5426f82761b141374239889e51da114c1b302c2008c62c422582ca058c0118dac84471f8420a411181424b72067c33f022225ea066c0cd019e286a0c6c161031908462a385df145907f6377843883f31e6c3d187ab2836168a0f9c37706ea1dca0c3cb7f0ec21d7432440b19252355a036c06d030e0b1415f86b102f2087411288aa80db1ac448f822d043a0894311806d0022007c5c9406d80da1ac412f80b11afa55340c6c6bd087d02c66eb81870cbe01b4358825f087e4b6455580b0830f01b49a8417fa4f6092c129927d03f9047e01f8d7e807700f401d8d96822b484c1e9843e80cf01342288120809b114422786ab00ce113c026950905b101362e89509008e024c033804d10d2113c3da8893022a008c219811f087e429c143411f8782198c1d94115889e013443487b50746019c2278893009a21a43da8115008e024c221811f0b8a00944b387b917e9047e06f82f500ce113c449804d10d21ed408a844309d2165c17f4115889e013443495090f6a019c29980470782224c6324073809a21a4011950904a220c43d991e503a61502033c06700e614cc02688690fc9040e02383d880e701344348067012a040c039811f0b2d01ce033804d00e621a404a80470eb2552c2584103809a21a43c4810300e601344348067012a4a84023844f0192110c2128831071a04541cc817f16ea363452587bc82ff024c6e7817f0b8a1a1a0bfcdcf01261bb43a184590472299473d93331112215c24f84c914cd04562ab85550f4a02ec012806a820701344348067012a047a039c04d10d2019c04a80471b0e01344348067012a4a8422784430206008c21980810b220bec039410380ce01344348095023e110c03387df009a21a404a809323ca113c2e58103022a1714950859308661a1a08ac5cb009a21a403380952542113c04e93130e62092420441038422063404e8249262501ce3ef809501261a1c36985c480cf5424026811501ce0394081844f00e6019c1148869088647942e585cd0b9e05fc18e8617162a061c29c865517bd061e18e801d0a7e008c39987450792088c1fc801908361fc41c9417f83de07d40d988090a71045605c831d089e29fa081c04d089e01cc1698869088614b429786ab07a60e84609835880cf08a4039801d009a113c221950923ca48fc16985cb0b9a13ac0c3811501ca039c014817f004607e40f9831d0b1e1a042738067051e040c652411585a613ac2618123022a0a3a0c3c3e1003e02dc05d80b525862e5c41585a7030d0f8616984eb01ca298c0fc8d4d051e260429c422980e60074026844f2a120b4c299822923ca48fc2dc84eb0a5214d42e584ed09b607ec0f983e100520a3c283c39b10510f861958187822a061a1acca6125922aec3544229aa12136c29a8073003a01342278443049614a42dd91e52a121e642e685cf05a608a40f792c723da21ec932879d0d0208b408a860e8453185c1008777128d08462b08211150501ce227807284470074961822924ca0f84111422990f632fc3d2822886ab0d5436783588a071a646b08ace88670134219816089ef293425f8a5089d32a14543857f14ed137e1bf83810ee512c625883d889bb0dec32b434186822c3a26dc04d10a112ee2b289f709822582252c3450ede1dc2242c2ab0be2178a23ec05713b1119676d8fb309363f5221fcf9508ca3e3c2278465087e3e3a232c48d1f3510fe21f84511c9110fe02b8f991f2a1a8c2218f910d1e54247ab431388ca10fca848f5706263e32232c43f2a123d5c227845108863e647248f9511923e4221fcf8f091a3e5221cc6e30ee510269f783f887bb14cc54f412f82a215dc09743419a22278a19bc66b06410c8e35583158cb6197c1e042f182e252f2175c77d0efe078216fc93713310a562788e0724ad09de2fc884e84df013c833825780460592109c557245e213c1094243a65217fc3e48b688433025416740699a6e01a2108c5791501072e59e89a0835f394c72686711c85067e024819f1b25069624b848d2085068e1bf9154833b00c439140e388fe174a034c1a1035a0cac00e869301c601a449640c180d203020bbcddf14d1052e02394e70bfe1ba430380a1023347ec3c64103803e0d3417940f587920b3a063c257051502ae823913106f23f52054c01d124d025e6e2809c80ab2e3c5bc402380aa008c1d14005800a0842046c00508110196002879680c7001444a405580aa4eb4054802325b1015661d802381e60154013802305e2025a011c055004e008c00e8063265a515457f406380aa009c07982190406008c054801d00c61f1c3bf826f034605d404c8aff2796100c081406380aa009c1238203004602a400e926b00c6052c57f84030fce0c848ee81430efa07c43d0810320ee4f2a031c055004e03cc10c80230c0e091c00e82d7011a251c0d881a5015618a4100802905121df462581e10de2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c3a98b410dde082495b8af511a620ec45b85451662134c6e3844325c902360118b42810322bc8ee406583da2d22031c1fb0006018c03293df077614e2034d3df15f214e2032c06303f6000c02480650a7201a4201804d269e31646b084e480d3018c0018539003a07ec0fa80d50bb608cc3f24065803a1cfc03280df01aa176c06d406580c61cfc29983b100060fa40a49523247236ac5ea8a610ae63772031c229003a01246b08063030603542ed809518560202031c5290a5a018c1d880570046000c0a4840102d20cfc23e85b307122a8a031c0df0806000c02485290a5a358418e806500c61c441e940658046037c20181f503de007406c81fb000604ec08d83870cf2329431383d70ffa237c3e9866480c714b406f840303ea07bc00e8a6f03160364001804914b222b4293830f089219e416983d4805b4d8c9504021a8564bdc2d84003805a000c18e8020805b00b4a4f80630006008429a806501b22f7c3fe80230b9a17744a7839f29e611740e587ae80cb0084001832480c7000c010815928da0c92001c02d0042000c0ad8247008e09d420185cd03420cda016c1b30042011c016832108060c72016c021039a000c0ac8247008e0074172892d070e1e7c2e884bd0d5500861d18003836614dc29a80230042076403481b10dde05640ad8047003a14bc0018b43165a267c59b86df005a0ca414080fd02022c84262833a805b091406080ee8007008429786db005a0c0429a8023004239440d0800303b209e40ac815b003a2b6c59886fb00ca0a0407e8947125a02f408080bf16361a2c03188cb20a62ce4691940b2a6a13c42ee85cf17dd018e56d840d00c602343a68b0b16721d948fa830680cb1bec4a48af524325562016c0210db6011c29a802303b209e4001852f1ca2043c2ba802d132a1bec032898b255a48642504065808e261c206815902b6007414080fd128e24b405e8101017e264434580cf0eea226c03240cf8e961d343a78997019e263a016c5350046076400180210a5e043c2ba86db1ca21bbc0ac815b0292007412283fd085e071444587930e9621bc45e87210a1a0d7c2698001005a0d540fc941b01fa24b412780bf03ad043e29a8023004239440ec806903621bbc0ac815b008e0074087823b15aa2c8c4c98af30df6091414080fd128e24b405e8101017e169458b820b0d16221c0318563011a1d2c5928b05019f54d48fa87648183335474e40218042011c468402d848e030405e400383e2000c0ec80cf0362008c377802100d20a7c01683018a6a2c9a14fc1d900d207c400180cf0362008c377829f021f011c4c98b2b048a1b6c2978e9d1e322c8c08780ee853f01a4010802d8dc6448474e9143005a3c620f8c0230042011c3558daa8007076401186ef02b614d400e81f1050201a449680fd017e000c5968b4306022d2436f829e8603000c0118b49008e008c0ec81f1003a05640ad828101fa000c29a8bf3165a24b405f817902921b7c4cf852f048a126c287855d0db235942a14003808e00740ec81f1050224b40ad80fd017e06c405e8069019e008c37781490a6a000c1808bf3063e0cb424d83931b862caa1c9c24513390cb63718b2a863f1b6c00e8281125a056c07e80bf00d2125442a43018a6a2ed40238999004606c406781d903e201a414080bd003a24b40ad80fd017e000c377810d09123aea001c6ef0a6a000c5da829f9e7e11ec7a440038dde00841488535008e06245f9800313261b8c79a8f511c82184c2f5869f17f1000e3778149048a0a7c56a80030db62caa001c3e51e6a3d4472085eb00ba3c0c19a8bd91e4a0c0436683db00050a7e37185751e7e120428741f183b206c401186ef0a6a011c9568af31292333c1c98069065a36e4123829f03e21e7c05e8320853f1b8c5ac40cf8a5e07640d0815902b6007403880cf262107660d8802105ad033e08081d880431984051865f0c6214d4023852f004600846d58a6124724b24a9186e30aea39ec37d871d0e72531a010c023089206840ac815b0a6a091c023801d020212e431a80210f16116c203864300ae0c7c067402182b2056c00e810100420a7a291c6ab0cbe2f4a068c5cf01a101a602380688a370874393447f8f6211fa022c2c7008912ce0f984b287e3172c1f8451994ae1c0a276c031125d067601f819c8537007c14d440f8c06103a00dc0190035139e36485248507097c14140058ad20012053c25d014d10f6006843c85f3218c17c44b19ade0b62242c2ab0c1911d62ff853c80df01bca3743f18bae271a0d4c1a9131108b61168474872f0aa41cb41f986aa07e443840d18bba1b1c5f740cd819a260c068896a8783112489c420f808e0f020f2c88b11121fdc93a8195041e07921eec91102de1e121e7c455097906f6050857a816f02840de80b901d2099418e40b594ae06f463480b5016e1c221dbc37906e60f3a1c9cac3076e2b7a0b7c04f02dd066e33a8d1e832f18542424109809e04240b7c0490649042602780430092052425884e7036608a49f780230336065c23e83a307920ec402b8a9115322a940b7810907b9065e01183b11876015c08c839325b211f46f28aa3000225ec55287bb15362a7c5e08575032e0d9c6b3419b87620e8c02b86310cbe1d1c76b847d07260fc40cd887f12f5139e25883a3009e010c02480472692) (ReplayFast.packedGroup 6 0x2143ed864d003a112439d85ff00d6034c2f392650d8a48bc1138b8881a7113c3ed808d12ea03cc05d80e5009619d418e406b811a25d4079844f0fb648b404680bb01ca012c18e897480d3023400e8449089e14d40bd806b01a6050c3ce8069269e1f2c63780e32a9a1e0458084bb0d2a05441994069889e01ac069814302f614d4294808d003a1154224873b0bfe04cc0ac86eb02ae30e41eb80692716521410e839881a701ac0bd8535011a1154227873b010a347c37785b7269e521420a80d280d705ec29a801d08aa1124227873b0bfe01ac2dc80850f52191445380d387b20532035c17b0a52023400e8449089e1cec2ff87db0176060c9a787cb18de16ec22f821b043e01ac93380d2830705ec39d815918720f04939417b8892113c39d85ff02f61f6c0c181c5039651d43758c390d8649942ab821b044e46142dd41cb82f6193400e85ff0f9620420e2d27d24e6118c61c4183811a25d4046817b0e76113c071853508aa1abc0c18113063a0b24a9f861c8307197c046817b08921e7439d844f01c626ac29489a30df614d425d87b108aa1abc3ed85ff0daa18c418c8c2101c2044c38f871d118621e4a2283970bee0d9c0c890d282f716dc39d807910c102ce3ef927c811b023404984550e7617fc2ca817b1165023622a8121041e112439d84f5041e193402384490e7617fc059808d279649cc0e6802305d200746f986c50bcd02ce2ff873b089e112422a820f0c9a072c04980471b42071405980e3245a20f4939927d0bc2060c11e918b13ce011c2c085731872008c4e7423d88aa090c11e8fd1092e3f52121d2091d8508f622780e301760a44023810708aa020c3f187e9244a212411e8379034a0afc0258539087a238211ec4492352473485a8505191a411c15f861b210902ce05980e3107a49cc93e85e1030623b40df8497178e3b0a0dfceab031e3eca0c1c0470a7201240c1849e8167011c05986af039a063c0118ff90b2200744888049107236ca059c0c9008e024c916927324fa030c6578c390b16333419780b3257a28943e28151068206fc46741c5838a24520e5c1cb041f024c042413388aa113c39d85ff02b21bac0ab87d10266135a0ffc48d1d2907ae02b86a11541006e12f862300361d54843825f0c46006c3aa8b8725d9006e00d86030b9a07aa00dc60304be17342e7823d26a20c94311875b1492552c300801b24e607fc023820f07b224520ffc60304be17342e7823d26a20c942758788835b05840d681fe80db188c32f880b062a01b2115c01d0c9e08aa02ac055029905760678120808703fc12880470e1e05740218cb8847705845d8843e842f000c965420b9e92101477641fd8ed207f20fdc5ab06ae25a20fcc32519e907c604285ff29ce05320f6d257248e381c2c640d381a619fc1df41db8dc61d3c1fb8b9c83b31a7c149908483af06842fd41cf821235820e6d31505f2163a0e5c449059a198432f8121012a072c78081cd02f61ffc43041cd8cc20b0c1668095008e19646cc41cb80f200940e2d3cb24e506de8f484c919b1023639d853880731334a9f40118022015432f8a9d07a206cc6d6855b153a06dc224865f07a205e449080110126023448040118cbe18843218cc5001e004467a83210cb6007432f892107b20f4448081c100720b9c5b541c18bba0d3c17940c780c64daa02ac05519ea024c01180c7064a197c1f9405599ea031c1928023012631bc00e805505da19445f3865f12420e7448041b191b60b7a063c2ed0c4200343e4801d0cbe17fc39e8921179e090c12c80c70d8e22a20d0c69f0317015c5504105820a415c050818b0222423c22884550896468c8f191d5235e0274351848f06063d4c1938a072175062e22a818b228a028c05091e30a6a475435582b510bd062e047810520ae05a60508044820b05a48a281b9020905a61328057054e114437c91a3024e203c3ec845523c6112c8ea8cb1235d041622891a3007e022c08282cd211e478c30a848523a9056e05087e4829f011c0498821029e0cca0acc73b264104ee02380931761002e00c81db001503460688434821f04e4a66800302c90406279800d1ab903f6259837c81c333dc5198acb22c1035606a802301c103be00182470401038606a80e109d203bc07e857f119a0cf207ec0d509d203bc4668a0481df03bc53c8567150503be2bf856d14e903860498a6b0afe281206dc59514d9035606a8a191422161453c40d59832299406a856f0b02118c53a40d59422159c5098c1908c62852060c1c10f260bc205fc3b1064602f60018afe811b197c00e83a3064a0c740468cbb0cd617741ad87eb0032331a046c34f18fa00e2044c5350182299405185350182299429b8b41017a011c4cc8003048e00744c08af50dfa022405c8057153e038418c8d1500460ec45a18dbb117220bc56d86ef066a0fe459f834711be09e41ca4089811a022411393b50a6a000c12382012936163a046c53501822994001824713022bd429b8b41161608240464089800614bc1238535018229944c080bd003a035407080d9011234542d381cf017d035629a85b2819f013422b40c1852214d402382de817f157c10b40bd8046000c13881cf040a15741239181263214d45938b430dc6268459c8b0b000602f42988217166213bc83b84d529b245ba05ecb271686)) (q (ReplayFast.packedGroup 6 0x31646d686ef051205843d38c130a662e844788aef13de2c1c58583b5083906fe3b4805122d2043c876835f06d644c462c91d483771aac19281a0815b203c2e080ac8363367c1d141938d3e17ac2494173852203b495081728307060c15982b51d81060e74a82b7225d05ce076823901da114c0b8c09f18d503b60768449018f1aac0c190292296031c1b99112818f060c8a59029018e0dfc7d940c7830605c4261832502e6031a0c1d14b02e2060c1358193222606c47d9838306d24644a7390d08363064c88981bb23220dac6b190d083270ddc1ba919103763eca0c1c1730ba103b60c980ed231a1aac51e8a67056e0aac4738eab121a40a2076c19302e61744076874703260f640768009232206cc7d98183070a40a2076c455029a064c9a88017001a444c0b9801d02e203b430181bf064903b60a6819326a2005c006892107ce1864311911302e600740b880ed0bce06c40dfc0bf01c906c60cd832081db064c0b881c101d9064e9b181730326028c5ea8a61157600147d9419388ae064c1649113001246441bb914a832740a422b914b00120e048c841838012464451f8fb30706452a0b9c19302e640a408380a11d5606c40c182d8836302840b8812101be064c0238093012a002451e93ef17623eca0cac62d0c15060e0ca8182832705cc814804701163aac154809314ce28f40b99029032606562fb918e832705cc814804701163aac0838183819601740c1417382e605c4050812101ba3aac0498193222618848c68a3d056e299a0c9c0930566299c6628a3c82e705c405081212296037c1c68831008e024c135817305760afc8898a3d090647a4a2f82810c6e1c1c3b1829b050505ce0b880a102420c6485488311d56463c023810720ea1ad4193918d0592444c4f289dd09c60ed4561417182e60e8c02b865f1542463c33d817100460f820b8c17107460b1416191130cbe4b6418880470d66246c0df4183889245e20b8c3a302e6197c0b892d902f70284004821882e705cc8c7417182f605c48c7417ba0ea015c6a890a882e305cc0b88603253505ce8c686ab034105c65818d1e82df131ca029292807300e48f4414180ae2a5a002c18925b205bc0b081632996008c09a8dab000a0504a91817106860ec431b84ae828300140c48161004636ac96c816f02e61e9ca65801d0bb214ac39a92390cf220042578c24800b06240b080231b564b243dd8141093209044c3899b03061a242c48997000a14a4a914141831205840118dab25921eec96c816f2996054c6268c831002548c921867900c60614192411d82a606240bd8dab004607a408e814125922d5436f819502b24ea40c94195804607a40a98696832748e4713857719223f7c287849b03c905060bd8dab004607a40a985d103261cfc0a085811f6e3f7c2468fd0832705ec3c48daa82f71da40a986e30ee607f40c4857f1fbe064c91c849902f639ec0ed850f09a60564212849b0e561cdca21878110ea3b7a0c9c1530325060e0118dab02a6064c125818925b205bca6581830806018c11991f28307062496c816f0496360a089c113247214a40c1411389a62aec5308bd502f6044c6d5418389e2548c2698a6117aa0654011818303d21bdc27383ff07620b8a0cad2d902e62aec5308dab032714cc0fe418394c217440118af70f9607a40f080790b02044c91c8023023a4b640b984d3157629845ea852b2a4613c40b88183032a0ec42578637043a08b407e41838ba21fcc3fa887310da1bfc28688010daa0f2407e4113804604740f484d3157629845ea85770306324499985af25921e3c3e2899b022614b4a9181710a2a492c0c9418394c2008c0f4857725b205cc2698abb17aa222c444886f24ea143446e86d502b20d643ad8b8682f715d437194fd099d05ce0b7946282b32b246388b0c82af054c21c40f3803a0eac60a8221248d03b618b831c8187136c192408d939a0f0c5184085878a2972037c941046101ae16483d880d31dfc377403b80763d6a02aca0f0662258a004c73b08920074034806b00aa01bc04685970b221df43bf854908d211e4004869100f20212046c73b00461bba037c44900aa01ac034801d0e7617fc0e68583096a1b141138023172d0156034806f00aa01ac2ff873b039a1dfc459405580d601a42ff873b039a1df43bf8479011a113c68f84550cbe008ca42828b00a901be035806900de030c0ab81590b1e49f407980ed06c6244a0abc06b00de021403485970efe33a403580690b2e1cec04680c3138601bc042922d0daa18c4190855d24e6096437b81b0818701ac03780850c8a48b4061808d00d21154227873b02ae05640b98321290a331c145814d03e2169c64b417380d601a42cb877f19d202120acc06b00de48b439d858b187249cc19083a282af01ac0378085245a02340348455089e1cec36a86310b1e1644236927d08de03cc12c9261060a005c07686f703a2055c15682971aee1c14315415794d2293c665896c8267008c2c8406f80d604cc93983390bba01ba099c06b0266008c916801d0642055c61d847482af01ac04683210efe197c2ae80690e761b5431887b70dee16cc46d8ed6826701a432f873b0bfe1bac3e9817280d71cec03586ee81a70c5430e406b803a01ac49e8b7880d701a40468449089e1cec042806b01c60f7c39c406b889e) (q (ReplayFast.packedGroup 6 0x402094c117010e3d2451f810f1db5045e0438f1302273d241bb8f1e810f09740288e390066062421280090c0e3d142f781131e26063c76d804f140209bc0b194cb1e82328c3d3816108660a240948f0500462e8412d86bf20ce213c37786c306a614b422b86cb088212aca4582f31e6e3bdc0438efe822701440048f450bde38e401982291db6054c21488410fb23d1415b80770b79014602880091e8a045c0898eec822f5424794410f87063c7a028cf2900a25424776405184ca3ca408b8af100a2043a08bc2650415044e318826500bf06ec7a34045822e0e4421f837f06d23fea003c4570a66028429b808b26c609fc003853708ae022c9b180a125b1001e29b845702260444050808b012201149b18291018e017c003817b15763f4a0bdc4030f29001e045811101360a4405087150d3e16f444e849b02f6001c2018320800f060c0038abb1ef1060e0888abb1ed905ee18c8d1f1e2603142048a4080bf1c548d491d1033244c4842889d00be4894126838f095d044e29b845701164d8c1488057018e1c5408981ab030646a48e8817b208d060e22b808b0522028402b849703961a7c2de8b29114a2054093854d193a06945be831d0306187c39241cb81160a4482291cb11fe1e544718b7d03060c7427f861f141506ae29b845701164d8c08982910142015c06387151542336c093880f0fb2066424d81a103ae1d447a24199a352519c8e841839fa63d747df817b807e0bea089c4570a6e0284299852d018e1c5496c811302f6060c0c2c48d1366122c0e8904f0dc23d920c1c53708ae028455d417b88ae022c14880a100ae1234093848b101e1f640c1914106f205ea0c1c6a30b7905ee3ca8fe316fa477a089c07507620a3c39f880109322aec5ea8a612a46044c00281991ba620943af84fc818f14dc22b808b26c6031c2998457014209fa09dc9db1fa503ce16b83cb05a502ce3a38010815714041a2408d9c0e13c4a0492c2810705ec1694059808e0bd405086b301be035c02c8ec3071a020c73183191d423a0c334808d1d7a019c07686af048609541f782e10ed202ac76280b302c2393a059cec3007a13fc341800909b102ae023836b1d1252fc1c18e4e811b028402c86b30106398c046950901d9023605087fb09f2090a041c0830d66016406b80dd011a02ac43480ec81570164050808304ca1fec121861f063902360508ec5009a03b412183850356393a041c0a100b21acc06f80830119025e02680ec811b3b141328047070a393c0f1836e8107028402c8ebd0d660164050804d001203b4760867109fe077472740598d66037c023816101e6025c04686b300ce035c17a808300b20024076809308921d1c33f80ab0552411c2a689bf034902ae943810701aa02ac059947f0a9a4eec47d40b3820e410c9dd91a481573fe44df8fd080b3020c0798097011a1acc03380ed01420bd463b80d500124a1c02c8449038a23b40c78ff90a9202ca041c097011a028403382f5027631dc00480ed015617d40838d6b00b2063c22480828277025c3a3810301e70614050809701860a44046806701da041c17a80f3250e11240e28059031e020e7ae93bb1f7d0166083808300b21fa47ae904910920a62079c009012f023403380a1012e1ed416c82290275025e03380ed012e023466d898505ea041c3f680f3014230d2079c1d9210502363598097011a037c0238de8811b1acc18c80a11062019c07680d701be037402386030c4203cc13a82bf0cc2060c04692130bca0e9c1ee81ed05a2055437884208307011c0839131213641942fa832700b622144e58161062503ce35980dd052249da04bc6b301ba028404980f314ce025c63b92770305025e0c2809301e6299c03380ed0d660284154809728ee3d742a69047046a00240d29265209251fc29d8299208220fc43283e2812f03740508621012e115a079c0f3030b077435940f380ce03cc09dc6b30142030c22b80d701ba04ec169831d1bee030c16980950e7e0e3402383d30232141c03c8ca5096e2d3209dc01d012a1cfc418804704d6061407d880d024a052c1288acc81e71acc050838d1062019c06b80df01ba011c04981c701e6002422b82d905ae37dc316826b1896179c3b1945f17620d12079c0a11062019c35980df01ba011c049813b0cc208ec5948a41122e1c1c71080f282771acc06f8047012647a409d843e838b03b4083911f0256366a0dfc0471621064e1708344831b011c013818c8187002404a403181da00c40c982030186504c076419384060bf2018c0ed02e600b4018805104ae2d2c09c8a20806306fca418031038a064c881916722d21aac13e81a1064247a40238402832745a48b384510d5609f40d08a670a260854090899a806345a4a41916708a23a84018916922ce17ac2288ea10c124874a4a827d20de064c02d8d712142228c18c86bb1e3e085495541c5a906459c8b484511d4200c6018901c815b17ac91387ac806300c42f5805704fa13b405687ac837f113ca84901d08a23a8438a805722ce45a401889df0b8209f43d6402d81da05cc0df8443089e1da40288517021e07148b3915722c643142f584170c261afc12d802d0c0a1bbc215871508c24572016c0510a0645ac01686e304fa2ca20e2c0510ed21dac1fb81c52826140a0e2c051021e110c00e81490c0a) (ReplayFast.packedGroup 6 0x111413a841301be19342f4808509e20fac1d382e1242624d2042c0a10b2a00240338533002a011c049808502fa064c1708bb1015626c2042c015008e024c08a9213176223544d84043804a012c12880a10a52192c13a85cb0b2a2f5c2204025804a028416c844f0086015c29980a68087009405086b326f60b6400480df037d0096012825101420e346e2881f01420572012c025016200540508093059e165402b84f6804b14cc0508121008e02c4064838b004a0ee405080d70b2a01340658914804b024c5338015008e020c3cd87ab0e161c1ca24808d097e1acc06f80d7004a0a140424025802a024c53386b3009a24540658043004a112404f40cb8126299c00a84710cfe482a041d571010503260498b290162005405084bf059e036a058c0a11885020e05083a9075a060409e80b080ef1f342e4405f83d229840ac81550d2d0176027805b8ae2000ca654045808a3a7c750848d1d4901167528ea1009a011202cc36d0689011624a8e36806f270400486aa80630284067402d83d6446a00ac02d002a00dc05080770186336c00a805901420f2c090402d808a17dc359802d04ca005401b80590142024c083803100b613640d080cb00ba469c57e813a80b7099402c80a101060e8a022c6b300623f541bf91688063005403182fc805b016400a80a101860e8a00ac077002a00c4330805700b60164069401580b20e8c05081210096032412e805f005a016c01b80590142011c1c6883101e6127402b8457291601140c78dcb04c2005406994bf0c6d032602d80590192015c33080d28193180c02c8a1c80bf0164188402d889e00b2018c0590e5100b6016805b006e016405084d91b96063c188402d884a0164016805f00620f8202fc059140206c202dc0a10242016c89885f30bd644cc004912e80b7035403b829101423a5401b805b214e09840048449089e071202dc0c901aa01dc14880a11d2a00dc02c810701de44bc15f812520ca015c124825100b6286c18885b3025e221402f40ef806e18c485340d5a01e03542f885fd00be44ba06ac0a11d2a403c03b8291020e015c9be805d223e1124853803681a7011c32e40a7808e1974050825101262a84359861d122a04942ca89d5028249f48538de50bba12fc5ad85492652318204fc8370d3a2ac203fd4d312cd01de02c83a2808b0284750804500b2111473183a301860dcc74a404589b200de0498059031500d601a8451008900d68ba8ea300ee40842fb803722ce0e5c01a4077aa1201168ba8037a2ce12348a8403588864562019c63b008900ae35580090d5600cc1858035006e1aac049807701da00ac117843b017601fa015c093005608bc8e6407f8092024c072800300c6034a03bc44f0d5500ae03f855d0d5600d49b18093003a03540b9842508fe125c05d8077208e00ac025861d01ca02fc19180ef089a1f7203bd36301aa05cc24b855d00ed01fe01a8037806e0c9203bc6ab26c6473406a82a908aa3b0a02fc44f01d9014611b81f503de146201bc0330d5500d667a86aa8067196c00884550cbe1cba017c0331e9200bc04f40339e8e00cc22a8f4502c60144017892b1dd900ce02b80091e8a38e40178eed006a1a34799802f0892017a017c07f005e00d402884250d56347c22b812104e600cc29b8bd4806700dc03f8e39005e3d1401a8051084a0a4401985ef00ee320477b82bb1e261f6c089806980d2021e9e580a680ff112c028802f084a001c01b80a3058e3c4c017936300ee47a201bc02f1e8a021c15a82b7013a3c4c2708e38805f00bc51f8edb0012043c7a4402f80fe0afc311935700123d2401b8edb1e26014471c82b3005d01fe03f80091e9101fe77b807f08aa38e203fc0511e2600dc76d82a1005f00bc09440379e26014421280091e9200dc20f8b9906ca0a5478240379732014478984551c7200cc01a8ef70542016c576845500a200247a48e390066154a01ac117006e00d41148f491ac63c141b58f1e806f00dc1e18f12806b3b6c01a8051084a1f6a01ac11700a2040403f80350216166427f8f40806b040403f80091e8a045c3038291006e1c540c480511e260ef40c78e3902223bdc2258f33006a18fc27f85111e823b9429c94750a961524419407f822e00dc0288f490a12042c789807f031e0b2c71c410b80a20b1c16482bb1c723d140f38ef68203045c01b8715031201443608e39031e3c4c1ea838f02f63d2428481911e0a040477b82231e8a11247998299107e489414e810a83230dc47a4417b822e00dc38a860703223c7c1b48f0482531124799409f9e3e0e0477640878d5601dc5334037810e04a40048037142e027c39f817b14d100de09480091e8a021c0c480511e2600dc0888ef70c2a0a8c959889d244a112c79983b50215060e0078017014900de02b8129010e3c4c776805100123d1415785ef084a00dc133880f0fb2519c0b14129810e115404381890252210c045817b80a2109401b8eed1e8a0b0433e8ef700ee065a094cf4500a23d2404381891e2604a477681111dee20d41b288a31e0a211c14c87f91db5058e2258f3282530dec7a44087810e045e776805f001241547a4405f80be3d12043c0511c7200cc21280871e92045c7a381291e8a058c76d82871e82107c35b88b50ede3c7a0b1c05105320dc44208f050fb20a9477b81018576)))) (q (q (ReplayFast.packedGroup 6 0x37c36586e70dd202a4065401d815208ac00e40df80461d6c29b8161035100863e18020805700ac069406380c6065206ec00304e103260828ed2817f06240cf407980f20042039c631126501b6086840a80ab14dc00880490046002429a83c70592197c32c864d0fa601540e4807700f20b6a02ac5350fa6000c03c880707f101261d1936301c900de11f85b2805313540144031827e255200dc6c316fd005e041804b0639004606986ab0022050400b8331066a299c05280c914b9005e03980df002e037c0a383a300362ff405f80090eda02941e7844f00560124036811301fe05fc788401b8ed20504059801b006214d40c7810f0332051c318852f01de03ec37d94308063050402a80b3028e00c408380df009210fc0a880dc802f00dc00b4141828201ba0a6c0b307b10046059801101a505060a080d3014a2b4c262802a828f1aac069414181a61aac0c781470c6229540c780d3016605dc01b817b0f7630c42948140828f14d44ee40c9898200aa059c74101a50296355865f01660eba03ec041014901260d58049147e07e4031809d2a99012622a844f029a032403e8921009101f60d5844f00f9032622781ab00fa197c22a844f029a03249a840498092188c32f81f503de01b40a3832b0f3e0a320d5c1b308aa113c0a680030c46197c91d828a80fb196c67a807d0d2227d203eccf50fb6347c0d586ad0f361f4403e89f48357152465494b50bba14742e189bf19ce2264136827a815b0ac45b6939701590676521854c82d705ac0ce901106ea407a0cec37f06f2441a0b5cfb71ec20edc21f415582aa0d1208fc16b00fd00ee08f819d007506a635e8a2b0689069e1b38f8080ef056409280a10412033a02fd4731ae5007600e80768017002c02f41858016061201cc00b00710016005800480ab002c02a41598016056208ec00b0239067e00581fa817f007405f40d1803a0342066c00b019906660058210832f002c1ac41958016067a0c9c01d0425064600e8d7c831f002c16f411b8016046a0c6c00b0fdd02f600e80bc830f002c28d41818016287a0bec00b097505ae005816a82f7002c42e4175803a0a220b9c00b03d105b6005822e82c7002c3a8415d8016132a0adc00b095d048e0058122829f002c4bf414b80160c3a0a0c00b035104f600581c28277002c5a7412f80161a52096c00b16a904a600588a0824b002c6d54121803a36fa08bc01d0f7d045600589c48227002c6904111801605b2087c00b0af9042e00e8d18820f002c6394103803a3252080c00b10bd03fe00588b081f7002c18640f3801625d2077c00b025903ae0058aba81d3002c37040e780164daa072c00b25b1037e005889e81bb002c4fe40db803a2302009c01d0025035e00e894681ab002c63c40d380161742067c00b1001032e0058a608193002ca4240c38016548a058c00b17a9029e00592388143002c964409f803a184204ec00b18dd0256005941681270074103408d803a05d2042c00b01cd020e00580e480ff002c0744073801625ba037c00b130d019e0058990808f002c4cd40438016262a018c00b12b500a60058994804b002c4cc401b8016267200bc00b133d00564cb800b802e1acc00580150142024c06f859500ae2a8425f8140802f0284090800b0492037c012400b8036028400b80c3012a1acc0058015008e024ca3e806f0e7e14e421b8da0802f011c00d83d900361d1c00b86b3013a37140184025802a02840334017802a024c53384c914ca002e0508121004a2d6c4bc87cb04a2006c050807300860254061877d00de1bcc01482850c16005c0054029804a25e4050801b008602543be814b005101be0508456808700941d1801b0142094409280fb10620cac021873f0205010e0e981a7272a0c72014c38d07d90096299801b0dde056a00dc01b01261acc014804b00fe01bc44b80eb01764d543d28cd1004a0bdc021402580361acc014804b00de225c03f80eb26aa1e9466880bb004a005426485b5008701340704029810601fc021802909e9020e02180a112f901fe00d8025121e0052037c2490086006c01280150126015c9ba84308053010c050866105b20284021802904921acc33080cf0a5a01bc177812480df009404680430cc21acc00d807e8053010c33086b3003a006c0128015012620b45ae806f009600a405d8da100ff01fc25b406f81420d74021406790620e3402b87431225010e1d1801b804a0054023809300361acc06e80df01ae010c18c8067047613246288da680cf009400a80470126019c664891880cf0094046806701420e3441880470812204c31b806f01061f7c0428df7069a064a046c625002902165ba8015008e024c32184871761020e12e949b248e503c2ab835120ce061a037c0250b2d010e359804301be009400a80a1008e024c41880670b521a9445f84c907ba299c15982a7029e390a033c015008e024c0db404380ce1acc06f801b004a165c30e401b831a009400a8047012606dc02387c7004a005402183b30c4a1c1cab8808301fe0fc44db87b712ba006c3a440438a5a011c01380250142198416b81c70242033c16c862d262209ac223872b00dd0096050812100ce14cc01280a10126010c207845700e216540ca4043804a028412880670086115c09282610096097449888310a52180c0048533008e) (q (ReplayFast.packedGroup 6 0x48c005801c807b004c245848d0896115423f91ad23be06f40b1861300a2002c7ef904f007a121200ec041030e115400b81b90a6a27e405840178082060c03e808300c220aa009c48d0896114422a80750522028c048804705ea002c00e8013007e290c811838306ea032480a801718b100fe03a838511c60dfc06484ff016e106c070947f22d9004e0a4848b091a11fc6d1904f0026238c0a28b52803b002c4c282f5091611dc2468041030a012c01f8267101e1f64027816d135e098c031801d0c3900e62998038809f32c47e0404b9fc6477c07491c2808f11dc246844b00fe03540b1811708fe03fc0b685890a5202fc7e684ef09fe46ea01bc53311dd00ce0198037001205c2019c0370066002466d80f2806700cc01b80090896013400380a3208a411c0ce80f1037a009c3774033809a03b42258291006e002482290350c2613848238cdb1fda01cc181889d155200cc3eb8852806f011c22a8cdb006d011e04b8467034a411a01bc097061610940238ff9006e1192023c42501ee14243e791d50016058c03340378016058a019c4251a3e03bc005819d0ebe23fa017c455009d00a60118030802f008c004802928fa06f422b80090096008c014804728fa003c9e59273037a03a42a4854f002e03ec25682eb0046027403f851f0a72169c0178033257a144c40280b0805f0bd415c802f134e34ec1ba8c6c805f03b45e583b7118d00a6004804b001e4f2c3bf8023002e1df436a805308e202ec0378c3b05d6135c0498605006e00bc17f8028805f1bdc2ae867d005e03ac06680850f82222c21b88bd0e261c841d183b123de0e9422582d4806f15745818363293600a450d802f02ba00dc06680851116222422b87f724ea01d428592950746028c4eb406faa1201bca778a8a8177003c3bf832500f201ba029c01f08d603146fc863d29b203fc1828321005e286c0ef894b2a12126c076404b8266005e02480170b0e012a00bc58723ba4d3c03f80bb002d0096029802481f7014c139403980a600e2002c053000903e6029815881ef014c59440f380a6299a078c053034103be029818a81d7014c55040e580a6065a06fc05302f9034e029840e819f014c0b940cb80a6108a061c05302b50306029813c817f014c09740b980a604b2058c053020102a602980ea814f014c06140a580a602c2050c053014d025602980a0811b014c04a404ba3ba0c82023c04b008d005e00b8320810b014c50d8aa1029e2c4c0c0406d80160c72018c0530249008602981150db60252005c319009613440188607001603641cf80110046209c09890670d8a00842f28053024a056406580cf07ee0d241a290c309fe431a010c0530dde0f34092815901d60fdc1a240158aee0082005c0310632012c268808300da021400a805300150216413881905c101b602580472a12038200ac0150c0e01b2032c05323d100c62688031013e019402984d1010a00540cb40858a6e00c4268807780a605cc06586e5014100c602580d9006202cc03b808d079a028c10b407780a6008c26880cb01d610e4092403180a613440188535032d019e24091b88063014c03382472a12008c18c84d10022028c01889810b1e526c03b406780a613440cb406580a604440aa81728063027c0428789063213442138031182a0fac0338064813f014c065408580a6134429b80eb00a61e243b984a5024901b695286f0809f03cc227808509a2013c68f805d00da01742688ca080db014c31084490012128c00882bf0cc201e409094090846032c05080430dbe3c64835806d22410216042808780a60c94072408580a6113c00486f90892021405c806302da021c040811b059e034a043cc2101c611fc04f849101510216084844f010e05b407180bb063a0212043c16d089e002437c8449010e029405480bf09163b2a05fc397091646b2054ceb3072e45f2052c44f029206148184087889e021c22780090df21234224844f0922027e757839722f5021e2468491205900061b3800080df135c043801520cd019e36f86390001014e9b18010808f02ec041402d808e010c0168915223203b488d900d05561254787869f00ae1874074843f01ee112c887402d808e010c88d802d212e004415e82cb20c6446430a8052805b03b46bb83190a4600b2029c41100e5011e228804380863a4c026891c808707fc74d4029829e029448940158046003c3e385331631003e004800f00521cfc16c80b2801f542400a87c70f0e1cfc3748029001e09d422b871902bd003e3e38015001e014c025872b0f0e1d64336814280535184004844b000d009608e80b0803b0d8487940158dce1ba400e80b3002a037c01186610a6e05841a2827d13a1005629b8533002a03ec01180bf01be054c37386e901de02a404f86850aba1b540b983f51b4200942d7888b110e1fdc43b886f10b221f4106850d09a600a456e8ac915862b4c0b785c708b210b436b8dc715b2030456b402989a616bc443885902c203c419a800b019e2c74254939f085a11646e386d725dd009637486e701de02a4053401581f61b9c37480ef0152027c342855d01be008c36a8173017e054c01280471b42063403780670f8a16bc6c780f91116221c02188c510de2164216850d094e134c22c86d71b8e00a400a40fb8dce1ba407780a9016103be3be86ca81bf) (ReplayFast.packedGroup 5 0x99404340258d3e03ca006c011004e099401b800d039e099400382d3001200b407a8040801b1b441cd855129ce009409c805b001a017a020c3c701c900de00282910082015c00488e3006d010613280070076015c148802705a6261457e8267101e238c3ec804106fe06bc7d78fbb27aa3ee2020c007008a00d48a993d5228d00fe004884a804f015c0028265004e00be004802e807b0c9426180e6804f001c0138043087e0dfc87e803504ca30b465a815309fe1414346910502d64c1420c90fe80730e144b2403384ca00ca01bc2650695009e1b98026806700cc1bf8a268067069c1a240038006091c0bc80991dd500be002884a805b0fe492b8024803f001421f40198cc202ca002c049003200440028007005e0b6200cc00500c60c92002c0190a6a001200cc019003e00bc010c0210021007e0d98004803300640d982bb02990066a8480071732115c5cc805d00321344003810900ae110c038862d0fb6347c00f800303ee42fc27d84ad0296005c489401f888605840b288bb095a06b200cc60702ea09bc2688109044a007c09b801903264cd40a1866d08e61cdc9e5401980ba0424114860702ea089409a80190012001c99682d704ee1d9a002c09f000a0292015c205262a0372014c00705b1009e1bc8344804b209426f80aa8043001c16b401d800e010a00bc06d0641004e012809e800f114422a8013002e007400382c70f2a1a8c19280ee800f005c009844b08a211540108d770f2a1484013800700f20234034871b0f9d009e0e883730c6500860108533003a028c00b801308a211543ca86a300c9008600984511aed007600e8a890026114422a8795056a35da00ec01702ce02c200bc02b0092026c05180130896114422a80171a3e0c24192826b064219d406280070206484c6bb40178122004c0b483248027004c024800b002e047c031802318b20c2a00bc01300560124005811f00920bd4228801301da002c019829111c6028c013801702da0074095891517961b142a488170b1d007600b816d08a2004c024800b00660edc076401788a2004c024800b01b20244071801701b6020418e401788a2004c024800b01c6115422580a30122064402080d70402092c18e8007010232648ee4013802e028c009845500ea007401680390026115403a801d005a005c051844b08a2031c09d401d8092002c00b80130896114422a811f0046018c063831d003a31640108773034640ca00ec45108aa112c06380a304a600a48ee8a3d07be03dc06f803702ad005e05a8051002e0104045808f036a035c10040178082061c00b81b5025203040444013808212340098187007a))) (q (ReplayFast.packedGroup 4 0x740598007001600a2003c003002a003c0598007003a008400980a9013e0294018843f001a030c1349067104e0a0429983fb003602840ea81db01f10076001873f002b000c0038533002a008c2234015813e02940ab80308027013416e40078a6e000e00280070172001c1d880110146206c16c826b019603440018076800f00140038015015210fa003c005002a0f64003826b002601e407280250ddd001e002801507b20f4c003811905a60fe4009807907420bac37740158a5e14d400e80230332009c36a80cf012a028404f8015014d009e00e8023000a01da00ec0050a6a00740058dad005601da012c2eb2796024a00ec033003a001c013802d108a0b6401240338022028c16980330962115a019c04d23cd0006000819c805b000480940278002405200fc0fd015e2072006c00102a63d9476a849b1eb500060088265000e000416c8009001a137401c801e8003003413280270002002400283f880030034132831b006a08a40004027852200b4021806300ae0034003826512ae00cc013803b0082049c01b880f0d3e1f6405685bd0ed201ea021c265064a001402080f1006d00b6026802c80830d9c02c4037801a43341bf8f88805b0994003863105a6479c0244027801a001c022837f06ce391a000c00d07020002006c00d009a) (q (ReplayFast.packedGroup 2 0x180c0698017001a001400c844f001207cc10a819b021619ca006c003000200142278009003e027a003c001017a000c01e803e80030014001800d00aa003c001800d00aa0024227801709861d1c1fc83d907a6193432c80070001003e16480b300d5003600180090022198403b400783824b82001c0050006) (ReplayFast.packedGroup 1 0x92000c22a800300020064003800b000a02e448f40078006000401740058006000400c80070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36959 : (runProg 6 (evenMask 217) (s36959,get4 s36959 0) p36959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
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
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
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
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7219,(R u1 Z3 1)⟩,⟨(R Z720 u94 94),Z5043,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u26 Z1518 26),Z6036,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2570 113),Z6663,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3738,(R Z7375 u118 118),(R Z165 u36 36)⟩,⟨Z951,Z5303,Z951,Z951⟩,⟨(R u38 Z1930 38),Z6168,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2773 38),(R Z6782 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z341 79),Z4262,(R Z7635 u94 94),(R u79 Z341 79)⟩,⟨Z1084,Z5647,Z1084,Z1084⟩,⟨Z2146,Z6334,Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z6944 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4796,Z7744,(R u79 Z555 79)⟩,⟨(R u26 Z1306 26),Z5858,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u38 Z2366 38),(R Z6530 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3224 u118 118),Z7097,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R Z7245 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z745 79),Z5087,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6072,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6704 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3795,(R (R Z7437 u94 94) u104 104),(R u100 Z186 100)⟩,⟨Z978,(R (R Z5370 u32 32) u96 96),Z978,Z978⟩,⟨(R u38 Z1950 38),Z6204,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u24 Z2875 24),(R (R Z6832 u94 94) u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4470 u32 32) u96 96),Z7659,(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5731 u32 32) u96 96),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2224 108),Z6418,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),(R Z6989 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4876 u106 106),Z7767,(R u108 Z595 108)⟩,⟨Z1376,Z5939,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6560,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7119 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7272 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),Z5180,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z6104,Z1817,Z1817⟩,⟨(R Z2673 u36 36),Z6730,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,Z7577,(R u65 Z237 65)⟩,⟨Z1004,(R Z5431 u87 87),Z1004,Z1004⟩,⟨(R u38 Z2034 38),Z6236,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2940 113),(R Z6866 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4544 u32 32) u96 96),(R Z7685 u118 118),(R u65 Z449 65)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5748 u32 32) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2315,Z6456,Z2315,Z2315⟩,⟨(R u108 Z3114 108),(R Z7016 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4898,(R Z7813 u118 118),(R u15 Z622 15)⟩,⟨(R u26 Z1409 26),Z5984,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2514 49),(R Z6594 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7143 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R Z7332 u94 94),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5262 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1879 38),Z6136,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u100 Z2693 100),Z6754,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z290,Z3959,Z7609,Z290⟩,⟨Z1046,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1046,Z1046⟩,⟨Z2108,Z6280,Z2108,Z2108⟩,⟨Z2982,(R Z6899 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4748,(R (R Z7710 u94 94) u118 118),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1290 26),Z5835,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u38 Z2350 38),Z6492,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),Z7049,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,(R Z4984 u106 106),(R Z7851 u118 118),Z689⟩,⟨Z1466,Z6008,Z1466,Z1466⟩,⟨(R u113 Z2536 113),(R Z6623 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7169,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z7226,(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z5047,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6052,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z6670,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z173,Z3759,Z7392,Z173⟩,⟨(R Z965 u87 87),Z5311,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z1934 38),Z6184,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2815 63),(R Z6811 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4282,(R Z7640 u94 94),(R u24 Z356 24)⟩,⟨(R u24 Z1088 24),(R (R Z5658 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2156,(R Z6344 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6969 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,(R Z4807 u87 87),(R Z7748 u104 104),Z565⟩,⟨(R u26 Z1311 26),Z5865,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2378,Z6536,Z2378,Z2378⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7105 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7250 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z749 79),(R (R Z5140 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),Z6087,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6710 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7446 u104 104),(R u1 Z200 1)⟩,⟨(R u24 Z982 24),Z5394,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2002,Z6210,Z2002,Z2002⟩,⟨(R (R Z2907 u88 88) u118 118),Z6840,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z406,(R (R Z4522 u32 32) u96 96),Z7666,Z406⟩,⟨Z1155,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6434,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3099,(R Z6994 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z602,Z4880,(R (R Z7780 u104 104) u118 118),Z602⟩,⟨Z1389,Z5959,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6566,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7125 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7277 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z5189,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6118,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2681 100),Z6736,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z247,Z3868,(R Z7584 u94 94),Z247⟩,⟨Z1011,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1011,Z1011⟩,⟨(R u38 Z2044 38),(R Z6250 u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2952 113),Z6878,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,(R Z4621 u106 106),(R Z7689 u94 94),Z459⟩,⟨(R u26 Z1236 26),(R (R Z5752 u32 32) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2326,Z6464,Z2326,Z2326⟩,⟨Z3119,(R Z7021 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z645 79),Z4902,(R Z7820 u104 104),(R u79 Z645 79)⟩,⟨Z1429,Z5990,Z1429,Z1429⟩,⟨(R u49 Z2524 49),Z6599,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7148,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7341 u118 118),(R u65 Z126 65)⟩,⟨Z902,(R (R Z5266 u32 32) u96 96),Z902,Z902⟩,⟨Z1911,(R Z6142 u104 104),Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R Z6762 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4008 u32 32) u96 96),(R Z7614 u104 104),(R Z297 u102 102)⟩,⟨Z1069,(R Z5500 u87 87),Z1069,Z1069⟩,⟨Z2125,(R Z6288 u118 118),Z2125,Z2125⟩,⟨Z3002,Z6907,Z3002,Z3002⟩⟩,⟨⟨Z512,Z4764,(R (R (R Z7716 u94 94) u104 104) u118 118),Z512⟩,⟨(R u26 Z1294 26),(R Z5841 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2354,(R Z6498 u94 94),Z2354,Z2354⟩,⟨Z3177,(R Z7057 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z695,(R (R Z5008 u32 32) u96 96),Z695,Z695⟩,⟨(R Z1494 u94 94),Z6019,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2541,(R Z6632 u104 104),Z2541,Z2541⟩,⟨Z3359,Z7176,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7234,(R u65 Z21 65)⟩,⟨(R u15 Z733 15),(R Z5066 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6060 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6692,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3763,(R Z7421 u118 118),(R u100 Z177 100)⟩,⟨Z970,(R (R Z5341 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1938 38),(R Z6192 u94 94),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2840 127),(R Z6818 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4310,Z7644,(R u24 Z369 24)⟩,⟨(R u24 Z1092 24),(R (R Z5662 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6974,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R (R Z4851 u32 32) u96 96),(R Z7753 u104 104),Z586⟩,⟨Z1343,Z5886,Z1343,Z1343⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6543 u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z7109,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7255 u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R (R Z5146 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z6092,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6714,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z212 1),Z3830,Z7467,(R u1 Z212 1)⟩,⟨Z986,(R Z5402 u106 106),Z986,Z986⟩,⟨Z2022,Z6222,Z2022,Z2022⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6845,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4532 u32 32) u96 96),(R (R Z7671 u104 104) u118 118),(R u1 Z424 1)⟩,⟨(R u24 Z1188 24),(R (R Z5739 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2278 108),(R Z6442 u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3106,Z7000,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z606 108),(R Z4886 u106 106),(R Z7797 u104 104),(R u108 Z606 108)⟩,⟨Z1394,Z5964,Z1394,Z1394⟩,⟨(R Z2477 u44 44),Z6572,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z7129,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7289,(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z5205,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6123,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u100 Z2685 100),Z6742,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u38 Z267 38),Z3876,(R Z7590 u104 104),(R u38 Z267 38)⟩,⟨(R Z1018 u88 88),(R Z5453 u87 87),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2055 u36 36),Z6256,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2958 113),Z6882,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4678,(R Z7694 u94 94),Z472⟩,⟨Z1277,(R Z5820 u106 106),Z1277,Z1277⟩,⟨Z2338,Z6470,Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z7035,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4918,(R (R Z7830 u104 104) u118 118),(R u79 Z656 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5995,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6607,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R Z7154 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R Z7350 u94 94),(R u65 Z130 65)⟩,⟨(R Z912 u90 90),Z5289,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1920 u102 102),Z6148,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6768 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4106,Z7622,(R u15 Z308 15)⟩,⟨Z1074,(R (R Z5600 u32 32) u96 96),Z1074,Z1074⟩,⟨(R Z2133 u106 106),Z6302,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6916,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4776,(R (R Z7728 u94 94) u118 118),(R u15 Z519 15)⟩,⟨(R u26 Z1298 26),(R Z5847 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2358,(R (R Z6508 u94 94) u104 104),Z2358,Z2358⟩,⟨Z3196,(R Z7066 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z704,(R Z5029 u106 106),Z704,Z704⟩,⟨Z1499,Z6026,Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6642 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7186 u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7238 u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z741 15),Z5072,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6066,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6698,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z181,Z3773,Z7426,Z181⟩,⟨Z974,(R (R (R Z5366 u32 32) u96 96) u106 106),Z974,Z974⟩,⟨(R u38 Z1942 38),Z6198,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2859,Z6826,Z2859,Z2859⟩⟩,⟨⟨Z380,(R Z4354 u87 87),Z7649,Z380⟩,⟨Z1108,(R (R Z5726 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u108 Z2217 108),Z6411,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z6981,Z3082,Z3082⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4855 u32 32) u96 96),Z7763,(R Z590 u44 44)⟩,⟨Z1366,(R Z5911 u94 94),Z1366,Z1366⟩,⟨Z2401,Z6555,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7115,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,(R Z7265 u104 104),(R u1 Z42 1)⟩,⟨Z758,(R Z5175 u106 106),Z758,Z758⟩,⟨(R u100 Z1797 100),Z6098,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2669,(R Z6724 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7486 u118 118),(R u65 Z226 65)⟩,⟨Z990,Z5414,Z990,Z990⟩,⟨(R Z2028 u104 104),(R Z6228 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6861 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4540 u32 32) u96 96),Z7677,(R u65 Z440 65)⟩,⟨(R u24 Z1195 24),(R (R Z5743 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6450 u94 94),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3110,Z7012,Z3110,Z3110⟩⟩,⟨⟨(R u108 Z611 108),Z4892,(R Z7802 u104 104),(R u108 Z611 108)⟩,⟨Z1402,Z5971,Z1402,Z1402⟩,⟨(R u108 Z2493 108),Z6580,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3264,Z7134,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R Z7296 u94 94),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5236 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u100 Z2689 100),Z6748,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z281,Z3881,(R Z7598 u104 104),Z281⟩,⟨(R Z1022 u88 88),(R (R (R Z5459 u32 32) u87 87) u96 96),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2095,(R Z6267 u104 104),Z2095,Z2095⟩,⟨Z2977,Z6891,Z2977,Z2977⟩⟩,⟨⟨Z486,Z4733,(R Z7702 u94 94),Z486⟩,⟨(R Z1285 u90 90),Z5827,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,Z6482,Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z7042 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4941 u32 32) u96 96),Z7839,(R u79 Z660 79)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z6002 u104 104),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6618,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7159,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3722,Z7359,Z152⟩,⟨Z917,(R Z5297 u106 106),Z917,Z917⟩,⟨(R u38 Z1926 38),(R Z6162 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2756 38),Z6775,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4212 u32 32) u96 96),Z7631,(R u15 Z320 15)⟩,⟨(R u24 Z1078 24),(R (R Z5606 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2142,Z6311,Z2142,Z2142⟩,⟨(R u63 Z3023 63),Z6929,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4783,(R Z7734 u104 104),(R u79 Z544 79)⟩,⟨(R u26 Z1302 26),Z5853,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2362 38),(R Z6522 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3201,(R Z7075 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z712,(R Z5036 u106 106),Z712,Z712⟩,⟨Z1508,Z6031,Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R Z6650 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7201,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R Z7220 u104 104),(R u1 Z4 1)⟩,⟨(R Z721 u94 94),Z5044,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u26 Z1519 26),Z6040,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2571 113),Z6664,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3739,(R Z7380 u104 104),(R Z166 u36 36)⟩,⟨Z952,Z5306,Z952,Z952⟩,⟨(R u38 Z1931 38),Z6172,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2775,(R Z6786 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z344 79),Z4266,(R (R Z7636 u94 94) u104 104),(R u79 Z344 79)⟩,⟨Z1085,(R (R Z5655 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2153,Z6336,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6945,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4797,Z7745,(R u79 Z556 79)⟩,⟨(R u26 Z1307 26),Z5859,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2367,(R Z6532 u94 94),Z2367,Z2367⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7100 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R (R Z7246 u94 94) u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6075 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6706,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3799,(R Z7441 u94 94),(R u100 Z187 100)⟩,⟨Z979,(R (R Z5371 u32 32) u96 96),Z979,Z979⟩,⟨Z1977,(R Z6206 u104 104),Z1977,Z1977⟩,⟨(R u24 Z2878 24),(R Z6836 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4472 u32 32) u96 96),(R Z7660 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5732 u32 32) u96 96) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2229,(R Z6423 u104 104),Z2229,Z2229⟩,⟨(R Z3095 u44 44),(R (R Z6990 u94 94) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z599,Z4877,(R Z7768 u118 118),Z599⟩,⟨Z1381,(R Z5947 u118 118),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6562 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7120 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7274 u104 104),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),Z5181,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6106,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2678,Z6731,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R Z7578 u94 94),(R u65 Z238 65)⟩,⟨Z1005,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1005,Z1005⟩,⟨Z2038,Z6242,Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4548 u32 32) u96 96),Z7686,(R u65 Z450 65)⟩,⟨(R u24 Z1205 24),(R (R Z5749 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2317,Z6458,Z2317,Z2317⟩,⟨Z3115,(R Z7018 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z633 15),Z4899,(R Z7815 u118 118),(R u15 Z633 15)⟩,⟨(R u26 Z1410 26),(R Z5986 u94 94),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2515 49),(R Z6595 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z7333,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5263 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1880 38),Z6138,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2695,(R Z6757 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z294,(R (R Z4005 u32 32) u96 96),(R Z7610 u118 118),Z294⟩,⟨Z1048,(R (R Z5492 u87 87) u106 106),Z1048,Z1048⟩,⟨Z2109,Z6283,Z2109,Z2109⟩,⟨(R u26 Z2984 26),Z6900,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4757 u32 32) u96 96),(R (R Z7712 u94 94) u104 104),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1291 26),(R Z5838 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2351,(R Z6494 u94 94),Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z7050,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R (R Z4991 u32 32) u96 96),(R Z7852 u118 118),Z692⟩,⟨Z1470,Z6014,Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6624 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z7170 u118 118),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7227 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z727 15),Z5048,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u118 118),Z6672,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u100 Z174 100),Z3760,(R Z7395 u118 118),(R u100 Z174 100)⟩,⟨(R Z966 u87 87),(R Z5314 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1935 38),Z6186,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2826 63),Z6815,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4294,(R (R Z7641 u94 94) u118 118),(R u24 Z359 24)⟩,⟨(R u24 Z1089 24),(R (R Z5659 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2157 u44 44),Z6346,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3057 127),Z6970,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,(R (R Z4827 u32 32) u96 96),(R Z7750 u104 104),Z567⟩,⟨(R u26 Z1312 26),Z5869,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2384,Z6538,Z2384,Z2384⟩,⟨(R (R Z3229 u94 94) u118 118),Z7106,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z7251,Z35⟩,⟨(R u79 Z750 79),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6088,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),(R Z6711 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3814,(R Z7451 u118 118),(R u1 Z201 1)⟩,⟨(R u24 Z983 24),(R Z5399 u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2015,Z6212,Z2015,Z2015⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6841 u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4524 u32 32) u96 96),(R Z7667 u104 104),(R u1 Z414 1)⟩,⟨(R u24 Z1183 24),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2274 108),Z6435,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3100 108),Z6997,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z603,Z4881,(R Z7781 u104 104),Z603⟩,⟨Z1390,Z5960,Z1390,Z1390⟩,⟨Z2454,Z6567,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7282,(R u65 Z67 65)⟩,⟨(R u79 Z788 79),(R (R Z5197 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6120,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2682,(R Z6737 u94 94),Z2682,Z2682⟩⟩,⟨⟨(R u38 Z251 38),Z3873,(R Z7585 u94 94),(R u38 Z251 38)⟩,⟨Z1012,(R Z5449 u87 87),Z1012,Z1012⟩,⟨(R u38 Z2045 38),(R Z6252 u94 94),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2953 113),(R Z6879 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z462 26),Z4634,(R (R Z7690 u94 94) u104 104),(R u26 Z462 26)⟩,⟨Z1254,(R Z5817 u106 106),Z1254,Z1254⟩,⟨Z2328,(R Z6466 u104 104),Z2328,Z2328⟩,⟨Z3124,(R Z7032 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4906 u87 87),(R Z7827 u104 104),(R u79 Z646 79)⟩,⟨Z1430,Z5991,Z1430,Z1430⟩,⟨(R u113 Z2525 113),Z6600,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7149,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7342,(R u65 Z127 65)⟩,⟨Z903,(R (R Z5267 u32 32) u96 96),Z903,Z903⟩,⟨Z1912,(R Z6143 u104 104),Z1912,Z1912⟩,⟨(R u49 Z2719 49),Z6763,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4034,(R Z7615 u104 104),(R Z298 u102 102)⟩,⟨(R Z1070 u87 87),(R Z5503 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2128,Z6290,Z2128,Z2128⟩,⟨(R Z3012 u106 106),Z6909,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4766,(R (R Z7717 u94 94) u104 104),(R u15 Z513 15)⟩,⟨(R u26 Z1295 26),(R Z5843 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2355,(R Z6500 u94 94),Z2355,Z2355⟩,⟨Z3192,Z7058,Z3192,Z3192⟩⟩,⟨⟨Z696,(R (R Z5009 u32 32) u96 96),Z696,Z696⟩,⟨(R Z1495 u94 94),(R Z6022 u118 118),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),(R Z6638 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7177 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7235,(R u65 Z22 65)⟩,⟨(R u15 Z734 15),Z5068,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,Z6062,Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R Z6694 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z178,Z3764,Z7422,Z178⟩,⟨(R u24 Z971 24),(R (R Z5352 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1939 38),Z6194,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2846 127),Z6819,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4312,(R Z7645 u104 104),(R u24 Z372 24)⟩,⟨Z1094,(R Z5689 u106 106),Z1094,Z1094⟩,⟨Z2203,(R Z6406 u94 94),Z2203,Z2203⟩,⟨Z3068,(R Z6975 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4852 u32 32) u96 96) u106 106),Z7755,(R Z587 u44 44)⟩,⟨Z1356,Z5890,Z1356,Z1356⟩,⟨(R Z2398 u102 102),(R Z6544 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3237 63),Z7110,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7256,(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R (R Z5147 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z6094 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2654,Z6715,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R Z7468 u104 104),(R u1 Z213 1)⟩,⟨(R u24 Z987 24),Z5408,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2024 u104 104),Z6223,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R Z6846 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4534 u32 32) u96 96),(R Z7672 u104 104),(R u1 Z426 1)⟩,⟨(R u24 Z1189 24),(R (R Z5740 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6444 u118 118),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7002 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4888 u106 106),(R Z7799 u104 104),(R u108 Z607 108)⟩,⟨(R u26 Z1396 26),Z5967,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2478,(R Z6574 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R Z7130 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R Z7290 u118 118),(R u65 Z71 65)⟩,⟨Z811,(R Z5210 u87 87),Z811,Z811⟩,⟨(R u100 Z1860 100),Z6124,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2686,Z6745,Z2686,Z2686⟩⟩,⟨⟨Z268,Z3878,(R Z7595 u118 118),Z268⟩,⟨(R Z1019 u88 88),(R (R (R Z5456 u32 32) u87 87) u96 96),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z2961,(R Z6883 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u26 Z475 26),Z4680,(R (R Z7695 u94 94) u118 118),(R u26 Z475 26)⟩,⟨Z1280,Z5824,Z1280,Z1280⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z7036 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4926 u32 32) u96 96),(R Z7831 u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5996,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6608,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3316 u96 96),(R Z7155 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R Z7351 u94 94) u118 118),Z139⟩,⟨Z913,(R Z5292 u106 106),Z913,Z913⟩,⟨(R Z1922 u102 102),Z6156,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),Z6769,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4146 u32 32) u96 96),(R Z7628 u118 118),(R u15 Z309 15)⟩,⟨(R Z1075 u87 87),(R (R (R Z5601 u32 32) u96 96) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2134 u106 106),(R Z6306 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6921 u94 94),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4777 u106 106),(R Z7729 u94 94),(R u15 Z531 15)⟩,⟨(R u26 Z1299 26),(R Z5848 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u38 Z2359 38),(R Z6512 u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨Z706,Z5030,Z706,Z706⟩,⟨(R u26 Z1505 26),Z6027,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2546 49),(R Z6643 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7191 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7240 u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z742 79),(R (R Z5077 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6068,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6700,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3774,(R Z7427 u104 104),(R u100 Z183 100)⟩,⟨(R u24 Z975 24),(R (R Z5367 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1943 38),Z6199,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2870,(R Z6827 u118 118),Z2870,Z2870⟩⟩,⟨⟨Z390,(R (R Z4426 u32 32) u96 96),(R Z7650 u118 118),Z390⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5728 u32 32) u96 96),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 Z2218 108),Z6412,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,(R Z6982 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4856 u32 32) u96 96),(R Z7764 u118 118),(R Z591 u44 44)⟩,⟨Z1369,Z5915,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6556,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7116 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7268,(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z5177 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),Z6099,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2670 u36 36),Z6727,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R Z7488 u118 118),(R u65 Z227 65)⟩,⟨Z998,Z5415,Z998,Z998⟩,⟨Z2029,Z6230,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6862,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4541 u32 32) u96 96),Z7682,(R u65 Z441 65)⟩,⟨(R u24 Z1198 24),(R (R Z5744 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2295,(R Z6452 u94 94),Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z7013,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z612,Z4893,(R Z7806 u118 118),Z612⟩,⟨Z1403,Z5978,Z1403,Z1403⟩,⟨(R Z2504 u104 104),Z6588,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7135 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R Z7305 u118 118),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5247 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),Z6131,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2690 100),Z6751,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z284,Z3882,Z7601,Z284⟩,⟨Z1023,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1023,Z1023⟩,⟨Z2104,(R Z6268 u104 104),Z2104,Z2104⟩,⟨(R u26 Z2978 26),(R Z6894 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z496,(R (R Z4740 u32 32) u96 96),(R (R Z7703 u94 94) u118 118),Z496⟩,⟨(R Z1286 u90 90),Z5832,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,(R Z6486 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z7043,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4948,(R Z7840 u118 118),Z669⟩,⟨Z1447,(R Z6003 u104 104),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6619,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7160,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3724,(R Z7360 u118 118),Z158⟩,⟨Z935,Z5299,Z935,Z935⟩,⟨(R u38 Z1927 38),(R Z6163 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2767 38),Z6776,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4225 u106 106),(R Z7632 u118 118),(R u79 Z328 79)⟩,⟨(R u24 Z1079 24),(R (R Z5607 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2143,Z6314,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z6930 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4788 u32 32) u96 96),Z7737,(R u79 Z545 79)⟩,⟨(R u26 Z1303 26),Z5854,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2363 38),(R (R Z6526 u94 94) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3203,(R Z7080 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z715,(R Z5037 u106 106),Z715,Z715⟩,⟨Z1509,Z6032,Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R Z6651 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3443,Z7215,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7223,(R u1 Z5 1)⟩,⟨(R Z722 u94 94),Z5045,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1520,Z6042,Z1520,Z1520⟩,⟨(R u113 Z2575 113),(R Z6667 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3756,(R (R Z7381 u104 104) u118 118),(R Z167 u36 36)⟩,⟨Z953,Z5307,Z953,Z953⟩,⟨(R u38 Z1932 38),Z6174,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,(R Z6791 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4270 u32 32) u96 96),(R Z7637 u94 94),(R Z349 u87 87)⟩,⟨Z1086,(R (R (R Z5656 u32 32) u96 96) u106 106),Z1086,Z1086⟩,⟨Z2154,Z6338,Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R Z6964 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4798,(R Z7746 u118 118),(R u79 Z557 79)⟩,⟨(R u26 Z1308 26),Z5863,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2368 38),Z6534,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3226 u94 94),Z7101,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z7247 u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z747 79),(R (R Z5116 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z6076 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6707,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z188,Z3800,(R (R Z7442 u94 94) u118 118),Z188⟩,⟨Z980,(R (R Z5372 u32 32) u96 96),Z980,Z980⟩,⟨Z1978,(R Z6207 u104 104),Z1978,Z1978⟩,⟨Z2880,(R (R Z6837 u94 94) u118 118),Z2880,Z2880⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4498,Z7663,(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z5733 u32 32) u96 96) u106 106),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2231,Z6426,Z2231,Z2231⟩,⟨(R Z3096 u44 44),(R Z6991 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),Z4878,(R Z7778 u104 104),(R u108 Z600 108)⟩,⟨Z1382,Z5956,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7275 u104 104),(R u65 Z64 65)⟩,⟨(R u15 Z767 15),Z5183,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1847 100),Z6108,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2679 100),Z6732,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R (R Z7581 u94 94) u104 104),(R u65 Z239 65)⟩,⟨Z1006,(R Z5439 u87 87),Z1006,Z1006⟩,⟨Z2039,Z6244,Z2039,Z2039⟩,⟨(R u113 Z2946 113),(R Z6868 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4550 u32 32) u96 96),(R Z7687 u118 118),(R u65 Z452 65)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z5750 u32 32) u96 96),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2318,Z6460,Z2318,Z2318⟩,⟨(R u108 Z3116 108),(R Z7019 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4900,Z7816,(R u15 Z634 15)⟩,⟨Z1414,(R Z5987 u94 94),Z1414,Z1414⟩,⟨(R u49 Z2516 49),(R Z6596 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3272 63),(R Z7145 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R Z7336 u104 104),(R u65 Z117 65)⟩,⟨Z864,(R (R Z5264 u32 32) u96 96),Z864,Z864⟩,⟨Z1887,Z6139,Z1887,Z1887⟩,⟨Z2700,Z6760,Z2700,Z2700⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4006 u32 32) u96 96),Z7611,(R Z295 u102 102)⟩,⟨Z1057,(R Z5495 u87 87),Z1057,Z1057⟩,⟨Z2121,Z6284,Z2121,Z2121⟩,⟨Z2986,Z6902,Z2986,Z2986⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4761 u106 106),(R (R Z7714 u94 94) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1292 26),(R Z5839 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2352,(R Z6495 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z7051 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R (R Z5004 u32 32) u96 96),Z693,Z693⟩,⟨Z1490,Z6016,Z1490,Z1490⟩,⟨(R u113 Z2538 113),Z6628,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7171,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7228,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z5051,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6056,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6690,Z2594,Z2594⟩⟩,⟨⟨Z175,Z3761,Z7396,Z175⟩,⟨Z967,(R Z5315 u87 87),Z967,Z967⟩,⟨(R u38 Z1936 38),Z6188,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2834 127),(R Z6816 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4298,(R Z7642 u94 94),(R u24 Z365 24)⟩,⟨(R u24 Z1090 24),(R (R Z5660 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2159 u44 44),Z6348,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6971 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z576,Z4834,(R Z7751 u104 104),Z576⟩,⟨(R u26 Z1314 26),Z5870,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2390,Z6539,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R Z7107 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7253,(R u1 Z36 1)⟩,⟨(R u79 Z751 79),(R (R Z5144 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6712 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7452,(R u1 Z206 1)⟩,⟨Z984,(R Z5400 u106 106),Z984,Z984⟩,⟨Z2016,Z6218,Z2016,Z2016⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6842,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4528 u32 32) u96 96) u106 106),(R Z7669 u104 104),(R u1 Z415 1)⟩,⟨(R u24 Z1185 24),(R (R (R Z5737 u32 32) u96 96) u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6436,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3101,Z6998,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z604 108),(R Z4883 u106 106),(R Z7792 u118 118),(R u108 Z604 108)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R Z2475 u44 44),Z6568,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3258 127),(R Z7127 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7287,(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z5200,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1854 100),Z6121,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2683 100),Z6738,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u38 Z262 38),Z3874,(R (R Z7586 u94 94) u118 118),(R u38 Z262 38)⟩,⟨Z1016,(R Z5450 u87 87),Z1016,Z1016⟩,⟨(R u38 Z2046 38),Z6254,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4658 u106 106),(R Z7691 u94 94),(R u26 Z469 26)⟩,⟨Z1273,(R Z5818 u106 106),Z1273,Z1273⟩,⟨Z2329,(R Z6467 u104 104),Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z7033,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4910 u32 32) u96 96),(R (R Z7828 u104 104) u118 118),(R u79 Z647 79)⟩,⟨Z1440,Z5992,Z1440,Z1440⟩,⟨(R u113 Z2526 113),(R Z6603 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z7150 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7343 u94 94),(R u65 Z128 65)⟩,⟨Z906,(R Z5285 u106 106),Z906,Z906⟩,⟨(R Z1918 u102 102),(R Z6144 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z6764,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4058,(R (R Z7616 u104 104) u118 118),(R Z299 u102 102)⟩,⟨(R Z1071 u87 87),(R Z5507 u87 87),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2130 u106 106),Z6292,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u90 90),(R Z6910 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4768,(R (R Z7721 u94 94) u118 118),(R u15 Z517 15)⟩,⟨(R u26 Z1296 26),(R Z5845 u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2356 38),(R Z6504 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3194,(R Z7061 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z697,(R (R Z5010 u32 32) u96 96),Z697,Z697⟩,⟨(R Z1496 u94 94),(R Z6023 u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6639 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7181 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z7236 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z5069,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6063,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6695 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z179,Z3765,(R Z7423 u94 94),Z179⟩,⟨Z972,Z5360,Z972,Z972⟩,⟨(R u38 Z1940 38),Z6195,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2849 127),(R Z6822 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z373 24),(R (R (R Z4326 u32 32) u87 87) u96 96),Z7646,(R u24 Z373 24)⟩,⟨Z1095,Z5694,Z1095,Z1095⟩,⟨(R Z2212 u44 44),(R Z6408 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z6979,Z3071,Z3071⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4853 u32 32) u96 96),Z7756,(R Z588 u44 44)⟩,⟨Z1363,Z5895,Z1363,Z1363⟩,⟨(R (R Z2399 u102 102) u106 106),Z6547,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),(R Z7111 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7258 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),(R Z5173 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z6095 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,Z6719,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R (R Z7472 u104 104) u118 118),(R u65 Z221 65)⟩,⟨(R u24 Z988 24),Z5409,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2025 u104 104),(R Z6226 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),Z6847,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4536 u32 32) u96 96),Z7675,(R u65 Z434 65)⟩,⟨(R u24 Z1192 24),(R (R Z5741 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6446,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3108,Z7008,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z609 108),Z4890,(R Z7800 u104 104),(R u108 Z609 108)⟩,⟨(R u26 Z1397 26),Z5968,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2479 u44 44),(R Z6575 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3262 127),Z7131,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7291,Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6126 u94 94),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 Z2687 100),(R Z6746 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z275,Z3879,Z7596,Z275⟩,⟨Z1020,(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),Z1020,Z1020⟩,⟨Z2084,Z6264,Z2084,Z2084⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R u26 Z478 26),Z4710,(R Z7696 u94 94),(R u26 Z478 26)⟩,⟨(R Z1282 u90 90),Z5825,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,Z6478,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z7040,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4934,(R (R Z7832 u104 104) u118 118),(R u79 Z658 79)⟩,⟨(R Z1444 u90 90),Z5998,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7156 u104 104) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7355 u104 104),Z141⟩,⟨(R Z914 u90 90),(R Z5293 u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1923,Z6158,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6771,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4148 u32 32) u96 96),Z7629,(R u15 Z315 15)⟩,⟨Z1076,(R (R Z5604 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2135,(R Z6308 u94 94),Z2135,Z2135⟩,⟨(R (R Z3017 u90 90) u106 106),Z6922,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4780,(R (R Z7730 u94 94) u118 118),(R u79 Z539 79)⟩,⟨(R u26 Z1300 26),(R Z5849 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2360,(R Z6518 u94 94),Z2360,Z2360⟩,⟨Z3198,(R Z7071 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z708,Z5031,Z708,Z708⟩,⟨(R u26 Z1506 26),Z6028,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2547 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z7195 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R (R Z7241 u94 94) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),(R Z5081 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6070,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6702 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z184,Z3793,(R Z7432 u118 118),Z184⟩,⟨(R u24 Z976 24),(R (R Z5368 u32 32) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1944 38),Z6200,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2871,Z6828,Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4428 u32 32) u96 96),Z7651,(R Z400 u88 88)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5729 u32 32) u96 96),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2219 108),Z6414,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),(R Z6984 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z593,(R (R Z4857 u32 32) u96 96),Z7765,Z593⟩,⟨Z1371,Z5918,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6558,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z7117,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7269,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z5178,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1800 100),Z6100,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2671 u36 36),Z6728,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7567 u94 94),(R u65 Z232 65)⟩,⟨Z999,Z5416,Z999,Z999⟩,⟨(R u38 Z2032 38),Z6231,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2929 49),(R Z6863 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4542 u32 32) u96 96),(R Z7683 u118 118),(R u65 Z446 65)⟩,⟨(R u24 Z1201 24),(R (R Z5746 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2300,Z6454,Z2300,Z2300⟩,⟨Z3112,(R Z7014 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z618,Z4894,Z7807,Z618⟩,⟨Z1404,Z5980,Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z6590,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7136,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R Z7330 u118 118),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5260 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1874 38),Z6132,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2691,Z6752,Z2691,Z2691⟩⟩,⟨⟨Z285,Z3883,Z7604,Z285⟩,⟨Z1025,(R (R (R Z5461 u32 32) u87 87) u96 96),Z1025,Z1025⟩,⟨Z2105,Z6271,Z2105,Z2105⟩,⟨Z2979,Z6895,Z2979,Z2979⟩⟩,⟨⟨(R Z506 u90 90),Z4743,(R (R Z7705 u94 94) u104 104),(R Z506 u90 90)⟩,⟨Z1287,Z5833,Z1287,Z1287⟩,⟨Z2348,(R Z6488 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z7046 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R (R (R Z4955 u32 32) u87 87) u96 96),Z7841,Z671⟩,⟨Z1452,(R Z6004 u104 104),Z1452,Z1452⟩,⟨(R u113 Z2534 113),Z6620,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7162,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3733,Z7361,(R Z163 u36 36)⟩,⟨Z940,Z5301,Z940,Z940⟩,⟨(R u38 Z1928 38),(R Z6164 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2768,(R Z6777 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z331 79),(R Z4254 u87 87),(R Z7633 u94 94),(R u79 Z331 79)⟩,⟨(R u24 Z1080 24),(R Z5634 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2144,Z6318,Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R Z6935 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4792 u106 106),(R Z7739 u118 118),(R u79 Z550 79)⟩,⟨(R u26 Z1304 26),Z5855,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2364,(R (R Z6527 u94 94) u118 118),Z2364,Z2364⟩,⟨Z3209,Z7095,Z3209,Z3209⟩⟩,⟨⟨(R Z718 u94 94),(R Z5038 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1510,Z6034,Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6660,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z7216 u94 94),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7224,(R u1 Z8 1)⟩,⟨(R Z723 u94 94),Z5046,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1524 u32 32),Z6050,(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u113 Z2576 113),(R Z6668 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z172,Z3758,Z7387,Z172⟩,⟨(R Z964 u87 87),Z5309,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u38 Z1933 38),Z6182,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),(R Z6807 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,(R (R Z4272 u32 32) u96 96),(R Z7639 u94 94),Z353⟩,⟨(R u24 Z1087 24),(R (R Z5657 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2155,(R Z6342 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6968,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,(R (R (R Z4802 u32 32) u87 87) u96 96),Z7747,Z562⟩,⟨(R u26 Z1310 26),Z5864,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2377,Z6535,Z2377,Z2377⟩,⟨(R (R Z3227 u94 94) u118 118),Z7104,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7249,(R u65 Z32 65)⟩,⟨(R u79 Z748 79),(R (R Z5127 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1730 38),Z6080,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2633 113),Z6708,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3810,(R Z7443 u94 94),Z194⟩,⟨(R u24 Z981 24),Z5393,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2001,(R Z6208 u104 104),Z2001,Z2001⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6838 u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4502,(R Z7665 u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1130 24),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z6993,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),Z4879,(R Z7779 u104 104),(R u108 Z601 108)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7124 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7276 u104 104) u118 118),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),Z5186,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1848 100),Z6110,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2680,Z6735,Z2680,Z2680⟩⟩,⟨⟨Z244,Z3866,(R Z7582 u94 94),Z244⟩,⟨Z1010,(R Z5442 u87 87),Z1010,Z1010⟩,⟨Z2040,Z6248,Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z6873,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z455,(R (R Z4552 u32 32) u96 96),(R Z7688 u94 94),Z455⟩,⟨Z1235,(R (R Z5751 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2319,Z6462,Z2319,Z2319⟩,⟨(R u108 Z3117 108),(R (R Z7020 u104 104) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z643,Z4901,(R Z7817 u118 118),Z643⟩,⟨Z1428,(R Z5988 u94 94),Z1428,Z1428⟩,⟨(R u49 Z2517 49),Z6598,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3291 127),Z7146,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,Z7340,(R u65 Z118 65)⟩,⟨Z887,(R (R Z5265 u32 32) u96 96),Z887,Z887⟩,⟨Z1891,Z6140,Z1891,Z1891⟩,⟨(R u49 Z2706 49),Z6761,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4007 u32 32) u96 96),(R Z7612 u104 104),(R Z296 u102 102)⟩,⟨Z1058,(R Z5499 u87 87),Z1058,Z1058⟩,⟨Z2122,(R Z6286 u118 118),Z2122,Z2122⟩,⟨Z2992,(R Z6906 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4762,(R (R Z7715 u94 94) u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1293 26),(R Z5840 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u38 Z2353 38),(R Z6496 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3175,Z7052,Z3175,Z3175⟩⟩,⟨⟨Z694,(R (R (R Z5005 u32 32) u96 96) u106 106),Z694,Z694⟩,⟨Z1491,Z6018,Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z6631 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7172 u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7231 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R (R Z5062 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6058 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6691,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3762,(R Z7397 u118 118),(R u100 Z176 100)⟩,⟨(R Z969 u87 87),(R (R (R Z5316 u32 32) u87 87) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1937 38),(R Z6190 u94 94),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2837 127),Z6817,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z4302,Z7643,Z366⟩,⟨(R u24 Z1091 24),(R (R Z5661 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2162 u44 44),Z6402,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3062 127),Z6972,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R (R Z4838 u32 32) u96 96),(R (R Z7752 u104 104) u118 118),Z579⟩,⟨Z1341,Z5874,Z1341,Z1341⟩,⟨(R (R Z2395 u102 102) u106 106),Z6540,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z7108,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7254,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R (R Z5145 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z6091,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6713,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R Z7466 u118 118),(R u1 Z207 1)⟩,⟨Z985,(R Z5401 u106 106),Z985,Z985⟩,⟨Z2019,Z6220,Z2019,Z2019⟩,⟨(R (R Z2910 u88 88) u104 104),Z6844,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4530 u32 32) u96 96),(R Z7670 u104 104),(R u1 Z421 1)⟩,⟨(R u24 Z1186 24),(R (R Z5738 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6438,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3105 108),(R Z6999 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z605,(R Z4885 u106 106),(R Z7796 u118 118),Z605⟩,⟨Z1393,Z5963,Z1393,Z1393⟩,⟨(R Z2476 u44 44),Z6570,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3259 127),Z7128,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R Z7288 u118 118),(R u65 Z69 65)⟩,⟨(R u79 Z791 79),Z5204,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6122,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2684,(R Z6741 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u38 Z263 38),Z3875,(R Z7587 u94 94),(R u38 Z263 38)⟩,⟨(R Z1017 u88 88),(R Z5451 u87 87),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2050,Z6255,Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R Z6881 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4660 u106 106),(R Z7693 u94 94),(R u26 Z471 26)⟩,⟨Z1274,(R Z5819 u106 106),Z1274,Z1274⟩,⟨Z2330,(R Z6468 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z7034 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4917,(R Z7829 u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5994,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6604 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),(R Z7152 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R (R Z7346 u94 94) u104 104),(R u65 Z129 65)⟩,⟨(R Z911 u90 90),Z5288,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1919 u102 102),Z6146,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z6767,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,(R (R Z4080 u32 32) u96 96),(R Z7617 u104 104),Z300⟩,⟨(R Z1072 u87 87),(R (R Z5587 u32 32) u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2131 u106 106),Z6298,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6915 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4773 u32 32) u96 96),(R Z7722 u94 94),(R u15 Z518 15)⟩,⟨(R u26 Z1297 26),(R Z5846 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2357 38),(R (R Z6507 u94 94) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3195,Z7062,Z3195,Z3195⟩⟩,⟨⟨Z702,(R (R Z5011 u32 32) u96 96),Z702,Z702⟩,⟨(R Z1497 u94 94),(R Z6024 u118 118),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2544 49),(R Z6640 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7185,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7237,(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z5070,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6064,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6696 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3767,Z7424,(R u100 Z180 100)⟩,⟨Z973,(R (R Z5365 u32 32) u96 96),Z973,Z973⟩,⟨(R u38 Z1941 38),Z6196,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2855 u87 87),Z6825,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z375,(R (R (R Z4328 u32 32) u87 87) u96 96),Z7648,Z375⟩,⟨Z1096,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1096,Z1096⟩,⟨(R Z2214 u44 44),Z6410,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,(R Z6980 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4854 u32 32) u96 96),Z7758,(R Z589 u44 44)⟩,⟨Z1364,Z5903,Z1364,Z1364⟩,⟨(R (R Z2400 u102 102) u106 106),Z6548,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z7112,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7263 u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z757 79),(R Z5174 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R Z6096 u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2668 u36 36),(R Z6720 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,Z7478,(R u65 Z225 65)⟩,⟨(R u24 Z989 24),Z5412,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2027 u104 104),(R Z6227 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6856 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4538 u32 32) u96 96),(R Z7676 u118 118),(R u65 Z437 65)⟩,⟨(R u24 Z1194 24),(R (R Z5742 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6448,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7009 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4891,(R (R Z7801 u104 104) u118 118),(R u108 Z610 108)⟩,⟨(R u26 Z1398 26),Z5970,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u108 Z2492 108),(R Z6576 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3263 127),Z7133,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R Z7292 u118 118),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5221 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6128 u94 94),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2688,Z6747,Z2688,Z2688⟩⟩,⟨⟨Z276,Z3880,Z7597,Z276⟩,⟨(R Z1021 u88 88),(R (R (R Z5458 u32 32) u87 87) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2086,(R Z6266 u104 104),Z2086,Z2086⟩,⟨Z2968,Z6889,Z2968,Z2968⟩⟩,⟨⟨Z481,Z4714,(R (R Z7698 u94 94) u104 104),Z481⟩,⟨(R Z1283 u90 90),Z5826,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,Z6480,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z7041,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4940,(R Z7838 u118 118),(R u79 Z659 79)⟩,⟨(R Z1445 u96 96),Z6000,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7157 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z149,Z3719,Z7356,Z149⟩,⟨(R Z915 u90 90),(R Z5294 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1925 38),Z6159,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2750 u118 118),Z6773,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z4174,(R Z7630 u118 118),(R u15 Z318 15)⟩,⟨(R u24 Z1077 24),(R (R Z5605 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2141,Z6310,Z2141,Z2141⟩,⟨Z3018,(R Z6925 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z543 79),Z4781,(R (R Z7732 u94 94) u118 118),(R u79 Z543 79)⟩,⟨(R u26 Z1301 26),(R Z5851 u106 106),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2361,(R Z6520 u94 94),Z2361,Z2361⟩,⟨Z3200,Z7072,Z3200,Z3200⟩⟩,⟨⟨Z710,Z5033,Z710,Z710⟩,⟨(R u26 Z1507 26),Z6030,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2548 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7200 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R Z7244 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z744 79),Z5084,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6071,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6703 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3794,(R Z7434 u94 94),(R u100 Z185 100)⟩,⟨(R u24 Z977 24),(R (R Z5369 u32 32) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1946 38),Z6202,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u24 Z2872 24),(R Z6829 u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z401 u104 104),Z4454,(R Z7653 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5730 u32 32) u96 96),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2223 108),Z6416,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3093,(R (R Z6985 u94 94) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z594,(R (R Z4858 u32 32) u96 96),(R Z7766 u118 118),Z594⟩,⟨Z1375,Z5923,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6559,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7118 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7270 u118 118),(R u1 Z45 1)⟩,⟨(R u15 Z762 15),Z5179,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z6102,Z1808,Z1808⟩,⟨(R Z2672 u36 36),(R Z6729 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7571 u104 104),(R u65 Z233 65)⟩,⟨Z1000,Z5417,Z1000,Z1000⟩,⟨(R u38 Z2033 38),Z6232,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),(R Z6865 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4543 u32 32) u96 96),Z7684,(R u65 Z447 65)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5747 u32 32) u96 96),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2314,Z6455,Z2314,Z2314⟩,⟨(R u108 Z3113 108),Z7015,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4895,Z7812,(R u15 Z621 15)⟩,⟨(R u26 Z1408 26),Z5982,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2511 49),Z6591,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R Z7138 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7331,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1875 38),Z6134,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2692 100),(R Z6753 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z287,(R (R Z3930 u32 32) u96 96),(R Z7605 u104 104),Z287⟩,⟨Z1038,(R (R (R Z5462 u32 32) u87 87) u96 96),Z1038,Z1038⟩,⟨Z2107,Z6272,Z2107,Z2107⟩,⟨(R u26 Z2981 26),Z6897,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z507 u106 106),Z4747,(R Z7708 u94 94),(R Z507 u106 106)⟩,⟨(R u26 Z1289 26),Z5834,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2349,Z6490,Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z7047,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,(R (R Z4980 u32 32) u96 96),(R Z7849 u118 118),Z688⟩,⟨Z1455,Z6006,Z1455,Z1455⟩,⟨(R u113 Z2535 113),(R Z6622 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z7168 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,(R Z7368 u118 118),(R Z164 u36 36)⟩,⟨Z941,Z5302,Z941,Z941⟩,⟨(R u38 Z1929 38),Z6166,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2769 38),Z6778,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4256 u87 87),(R Z7634 u94 94),(R u79 Z335 79)⟩,⟨Z1083,Z5643,Z1083,Z1083⟩,⟨Z2145,Z6327,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R Z6939 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4795,(R Z7741 u104 104),(R u79 Z551 79)⟩,⟨(R u26 Z1305 26),Z5857,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u38 Z2365 38),(R (R Z6528 u94 94) u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3215,(R Z7096 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z719,(R Z5039 u106 106),Z719,Z719⟩,⟨(R u26 Z1517 26),Z6035,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2569 113),Z6662,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7217,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36959 ok36959)
