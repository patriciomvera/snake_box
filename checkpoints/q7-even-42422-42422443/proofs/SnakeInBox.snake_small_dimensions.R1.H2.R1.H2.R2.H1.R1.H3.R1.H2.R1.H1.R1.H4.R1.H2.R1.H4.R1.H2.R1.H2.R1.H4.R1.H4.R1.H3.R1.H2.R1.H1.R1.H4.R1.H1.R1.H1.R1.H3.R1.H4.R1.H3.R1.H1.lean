import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s32009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 936857587298123844) (lf 57349)) (node (lf 1237135) (lf 9297861653864642740240) (lf 1237135) (lf 1237135)) (node (lf 7181295691) (lf 9150666020136072118318) (lf 7181295691) (lf 7181295691)) (node (lf 62129856946281) (lf 909801898767892488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 3375473) (lf 92918464454789) (lf 92918464454789)) (node (lf 58827831877675) (lf 927836086473162776) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206034056095482002) (lf 1004413776705437704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1098955282677858316) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 107214866432024) (lf 1187857) (lf 1187857)) (node (lf 16443138197) (lf 9297942725255005323292) (lf 16443138197) (lf 16443138197)) (node (lf 121510733455517) (lf 13556596799) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105000128732) (lf 11408998442) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 963870385950048390) (lf 1116999921649516590) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064438813) (lf 8043735271623384268840) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 1098987173548294214) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 115462277578826) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597575) (lf 3293515) (lf 8560235113882099269700) (lf 1597575)) (node (lf 10805813393) (lf 7822203192758487072784) (lf 10805813393) (lf 10805813393)) (node (lf 7315480589) (lf 954865381221597242) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 93467883945996) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064430763) (lf 927841584031383576) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443482325) (lf 1098983321835044876) (lf 16443482325) (lf 16443482325)) (node (lf 13872496543863466164280) (lf 13959856148) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 878301993364799516) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1116978477548437532) (lf 101717107859607) (lf 101717107859607)) (node (lf 23623368736) (lf 97860763222066) (lf 23623368736) (lf 23623368736)) (node (lf 2056431) (lf 8560172049193664806954) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 1080971125435793466) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 9297942734051098345516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241449) (lf 76974940848136) (lf 15638241449) (lf 15638241449)) (node (lf 3408159) (lf 15570141288) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 1098992671844630602) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1134986279256588304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 1080980466318344256) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 7231952416195958210572) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 138546787123224) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104419007622332438) (lf 120959098060820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8255332443) (lf 990899680093700116) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 878304193193394216) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 8855211866882985787432) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 1004410481391730744) (lf 1990851) (lf 1990851)) (node (lf 1056889) (lf 108863999754296) (lf 1056889) (lf 1056889))) (node (node (lf 10478020867438799962124) (lf 1080977173353726030) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 981879282807078956) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 990885385637019656) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 101162318004280) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 1116978477548142616) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227623530515) (lf 1826879) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104933028069) (lf 9002893890470824935436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 107212047908880) (lf 3154255887) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 8855193845887406506012) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1558312547387064346) (lf 12819185706) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 68727732084797) (lf 101166210285606) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 117108525670547) (lf 927848737165393964) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624059232307) (lf 9150404808059149271080) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986815079) (lf 134155384815676) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 16375513148) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 15638077639) (lf 837765192497971246) (lf 15638077639) (lf 15638077639)) (node (lf 7584210991) (lf 990889783683596296) (lf 7584210991) (lf 7584210991)) (node (lf 3522871) (lf 945864778902454332) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 9002902928456405270596) (lf 548869)) (node (lf 8191210140627507527822) (lf 9150341744470226436112) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 9150422830154240180278) (lf 58829174300683) (lf 58829174300683)) (node (lf 1657395039200723052) (lf 9002956938666584981512) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 1080958476085461016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 122604674187272) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 7231889370199221420052) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 113262784528408) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152768077972) (lf 9150404801462079504412) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510666338460) (lf 1827024) (lf 121510666338460) (lf 121510666338460)) (node (lf 1056879) (lf 13960036394) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 8855401018067335692328) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 122609641062482) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 134153975529546) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1044942872938086468) (lf 1089541)) (node (lf 417827) (lf 819734301314039824) (lf 417827) (lf 417827)) (node (lf 1495254454881517580) (lf 9298086856935755857978) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16577896691) (lf 9395732492) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 1135007169977434136) (lf 1417261) (lf 1417261)) (node (lf 16443416725) (lf 14966489108) (lf 16443416725) (lf 16443416725)) (node (lf 16712130793) (lf 9932996628) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 1004411580500721714) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 101167015591986) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 116553870213155) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 16712016041) (lf 990868892962357256) (lf 16712016041) (lf 16712016041)) (node (lf 3522847) (lf 8560172053591711318066) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1098989367538319434) (lf 1105927)) (node (lf 100616656707719) (lf 9298239956233342550032) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125265038) (lf 1117012562409111616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306045013) (lf 882782497342455820) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 95117487743109) (lf 116561319460899) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 1135023662652096536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650839) (lf 12819152934) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 936859783100186644) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 927848736896958504) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 6862972514117985091624) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 122609506648120) (lf 7852597349) (lf 7852597349)) (node (lf 1056833) (lf 14765457464) (lf 1056833) (lf 1056833))) (node (node (lf 121506572230797) (lf 981901280086278228) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 9150512896649229615148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389501035) (lf 101164197019656) (lf 8389501035) (lf 8389501035)) (node (lf 3408175) (lf 882806689282687032) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 819747494782369816) (lf 11342766217) (lf 11342766217)) (node (lf 63228026183699) (lf 860268901815189512) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664461525) (lf 990902978091761676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301723143) (lf 981891930814890000) (lf 5301723143) (lf 5301723143)) (node (lf 12550856883) (lf 6715389547731715719196) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439131) (lf 122606955888682) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 13960003622) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 1080971124496269356) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 7822257249148155150376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798663) (lf 909834889686761540) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 115461874925636) (lf 3416479) (lf 3416479))) (node (node (lf 188431) (lf 774698303697911824) (lf 188431) (lf 188431)) (node (lf 15637995657) (lf 927837185984954414) (lf 15637995657) (lf 15637995657)) (node (lf 110620845065368920025317422) (lf 882780298319200264) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359035) (lf 120959835652156) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 8560199085085080240196) (lf 548875)) (node (lf 4362346525) (lf 6862963493724590800912) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 1116992771199598646) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541480) (lf 6124985642184786214924) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033271307) (lf 3195253) (lf 5033271307) (lf 5033271307)) (node (lf 129204361732267) (lf 837765192095219736) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916741) (lf 12818939916) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393785) (lf 7748398204264028389396) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520417976457) (lf 131954482479128) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424767508519) (lf 8855274910680699322396) (lf 65424767508519) (lf 65424767508519)) (node (lf 138553297895580) (lf 1827036) (lf 138553297895580) (lf 138553297895580)) (node (lf 974911) (lf 11409391658) (lf 974911) (lf 974911))) (node (node (lf 10330428900450345598984) (lf 1080971125167358006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 9150666016837537234984) (lf 532543) (lf 532543)) (node (lf 13282196226605860028456) (lf 122609640243282) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375385) (lf 1704044) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 990902981984075846) (lf 1409392645)) (node (lf 1417349) (lf 7822257235954015617040) (lf 1417349) (lf 1417349)) (node (lf 61028197556295) (lf 9298239979323086733370) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 13959790604) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723149) (lf 1116994970222805016) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002017000365523092) (lf 105013293056020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114361) (lf 828743702544842772) (lf 16712114361) (lf 16712114361))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 6420241649148895789096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 945860937054306354) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 13960101938) (lf 1827007) (lf 1827007))) (node (node (lf 8043618171440365453450) (lf 119859854393408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 7600896322462261133356) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 7231790284410349322248) (lf 8255283307) (lf 8255283307)) (node (lf 3260711) (lf 990900781618610226) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 134154378182764) (lf 4764803079)) (node (lf 127005875298439) (lf 783712100156669976) (lf 127005875298439) (lf 127005875298439)) (node (lf 132505178595473) (lf 1135043453861691456) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724918087124272316500) (lf 76973062193164) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 702640716170477700) (lf 878287698908119056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 1135043453861691416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040023) (lf 1004410480183771174) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 8560235087493820203028) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496389) (lf 1080971124227833896) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639145) (lf 8855220874082240544808) (lf 12416639145) (lf 12416639145)) (node (lf 7852564549) (lf 122610311954488) (lf 7852564549) (lf 7852564549)) (node (lf 141304157634800) (lf 13153894460) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165191) (lf 9150566939844758159404) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930605) (lf 14765064200) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 1044936275868319800) (lf 3195187) (lf 3195187)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 954855485616750616) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361361107) (lf 14966390792) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 1044949472155336716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745239183) (lf 85764256006168) (lf 11745239183) (lf 11745239183)) (node (lf 16308986035) (lf 7822194192156302082076) (lf 16308986035) (lf 16308986035)) (node (lf 120410684874907) (lf 14966784056) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553852) (lf 882796790993616934) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 927833887450071080) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 122608700719172) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 134153572876356) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 1116971880478343184) (lf 1319063) (lf 1319063)) (node (lf 1613961) (lf 1116988373153087534) (lf 1613961) (lf 1613961)) (node (lf 16175194287) (lf 936856483759947784) (lf 16175194287) (lf 16175194287)) (node (lf 3178813) (lf 14765654076) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 120960239304772) (lf 1204357)) (node (lf 270361) (lf 8043555114444149587984) (lf 270361) (lf 270361)) (node (lf 1053962173196812426) (lf 9150539923744552026166) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663492304) (lf 936830095748923404) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 9597722763) (lf 3342709) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 1116988373152940056) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206611) (lf 1004403881369075724) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 9932603412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936828446616682632) (lf 774704900767768604) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 954848888547180572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2883712) (lf 1826924) (lf 2883712) (lf 2883712)) (node (lf 2105583) (lf 7305793452179133595690) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 6862972516317008347180) (lf 1564859) (lf 1564859)) (node (lf 136904835915945) (lf 134155385667700) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473693) (lf 134154512400466) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122437) (lf 3277139) (lf 945870284513755210) (lf 1122437)) (node (lf 1368103) (lf 954842291477413904) (lf 1368103) (lf 1368103)) (node (lf 1504262753983447054) (lf 1117005965339246656) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16309182643) (lf 9396125708) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020038157) (lf 3383707) (lf 3020038157) (lf 3020038157)) (node (lf 11611234445) (lf 117653516058648) (lf 11611234445) (lf 11611234445)) (node (lf 1540295949585891398) (lf 1004411578487455764) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9445854497302812360888) (lf 81371108704276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013707411) (lf 774711499381112872) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 7600833269868454576168) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 1098983324385181746) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 11946262578) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 138551552344128) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 9297996777246626889772) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 91268592222216) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 120960239157298) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 1099005867192123496) (lf 10134560903)) (node (lf 1035927981128999046) (lf 927827290380009496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 50033618231379) (lf 9298239993616737894484) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 7748515293456293724172) (lf 16712114419) (lf 16712114419))) (node (node (lf 774704907479523460) (lf 878301992559493136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 6862945485923151052828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 122610311807014) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 1044916484659019796) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 1135014319756378152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136351858475176) (lf 819747495453573160) (lf 136351858475176) (lf 136351858475176)) (node (lf 2007269) (lf 122608700391484) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 14093533244) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084556) (lf 1080983770423492698) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14027382981) (lf 819750793988456494) (lf 14027382981) (lf 14027382981)) (node (lf 1957999) (lf 801715504489578504) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 120959432949820) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061028098951421958) (lf 3178861) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1044936279962468488) (lf 783720896249823256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056162730178) (lf 122604673794056) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 945832894810177548) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 94560953065496) (lf 11745222791) (lf 11745222791)) (node (lf 12416606357) (lf 783712101364776988) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 882796793678037030) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 954870335063883822) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 1080956277062369320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781927) (lf 1004418178912763974) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 6862891436130552741904) (lf 1269911) (lf 1269911)) (node (lf 1908873) (lf 7896161322331974303790) (lf 1908873) (lf 1908873)) (node (lf 16040911023) (lf 9002893888271801679880) (lf 16040911023) (lf 16040911023)) (node (lf 3375425) (lf 14764834876) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 7748524331441874059332) (lf 90117)) (node (lf 1826967) (lf 6346436645261274316816) (lf 1826967) (lf 1826967)) (node (lf 6107521035) (lf 9298239972726016966702) (lf 6107521035) (lf 6107521035)) (node (lf 70926084186217) (lf 9002920909869565952008) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (node (lf 32438747488267) (lf 954857684640038936) (lf 32438747488267) (lf 32438747488267)) (node (lf 1744981) (lf 122609506254856) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 91269397528596) (lf 16577880279) (lf 16577880279))) (node (node (lf 9346855575561) (lf 4295254040) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515669) (lf 6863008536317934354460) (lf 1515669) (lf 1515669)) (node (lf 139103053766813) (lf 14966931530) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468896988) (lf 107763548586026) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13745439023113) (lf 1135014320159031342) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860077) (lf 8855392010868080934952) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243881) (lf 1099000917913403462) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522833) (lf 14765604938) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3342667) (lf 945863681135755332) (lf 1204363)) (node (lf 10805805200) (lf 8855220860888101011472) (lf 10805805200) (lf 10805805200)) (node (lf 7315431437) (lf 1080966172667019322) (lf 7315431437) (lf 7315431437)) (node (lf 7852679219) (lf 7231889365801174908940) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 954863182198259736) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832803989) (lf 1004393986301149204) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259417144) (lf 115458653700116) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1543675923) (lf 878304192388087836) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1134992876326354972) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 122607492366386) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 882798992701292586) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 6863008545114027376684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712081641) (lf 6567671468958578475016) (lf 16712081641) (lf 16712081641)) (node (lf 3440927) (lf 134155988795496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1220741) (lf 3408215) (lf 990907380299087946) (lf 1220741)) (node (lf 100617059377319) (lf 8855391997673941401616) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125297862) (lf 1117009263874179136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329415253) (lf 7453313345080875483148) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95117487743115) (lf 107212047671312) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142112669538808283150) (lf 1117005965339246616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134471) (lf 122605479493652) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 8560172037099036901396) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 92363272028195) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 9150359772062875484200) (lf 66524279136281) (lf 66524279136281)) (node (lf 1089999768121016514) (lf 891817741928415288) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034753) (lf 111063023042616) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478020867438799912972) (lf 1117005970372755534) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 56630687948871) (lf 1080958476085624876) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 765686710691774472) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 7453367412465659838520) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 1134992876326060056) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 122608834625599) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 990900779068473356) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357227327522) (lf 9150341751067296202780) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1558312547386998810) (lf 860285396771553322) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 68727732019261) (lf 11140562982) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14295408787) (lf 954870334929666092) (lf 14295408787) (lf 14295408787)) (node (lf 33539064422427) (lf 9297978760649094119464) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274567) (lf 891820491177246788) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 1135043458626453624) (lf 270351) (lf 270351)) (node (lf 14027382921) (lf 8855274920576303972398) (lf 14027382921) (lf 14027382921)) (node (lf 7449960527) (lf 8560090965708674318344) (lf 7449960527) (lf 7449960527)) (node (lf 3178809) (lf 120959567183932) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 936859786321412164) (lf 90119)) (node (lf 1318945) (lf 9297915697060171284496) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 927841584031465526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 120955406745608) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532267569981440010) (lf 1116987273641295896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327135043605) (lf 1098953083654234120) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 7305676346494193844244) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971768328) (lf 116561319460888) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 14094426194) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 115460130095146) (lf 1007735) (lf 1007735))) (node (node (lf 31338296188937) (lf 954870335600754742) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311901) (lf 9150548923247225389096) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282160193960349040680) (lf 14765654207) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277077) (lf 14094565458) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3359055) (lf 9003056050843736145988) (lf 872488965)) (node (lf 1417385) (lf 9150404794865009737744) (lf 1417385) (lf 1417385)) (node (lf 182526178574348) (lf 8855392020763685584954) (lf 182526178574348) (lf 182526178574348)) (node (lf 16846332147) (lf 107761535320076) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 102258876825624) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206597) (lf 860285395295158292) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130745) (lf 134150351650836) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422740499) (lf 954870333855924252) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418967) (lf 9150666010240467468316) (lf 135801968418967) (lf 135801968418967)) (node (lf 942187) (lf 909832140035276850) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 11945869362) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 116553870237760) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 9150404810258172526636) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 630578721870413832) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162407) (lf 882803390747803698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 127558114476136) (lf 1006706695)) (node (lf 127005875314855) (lf 9298275985030361579536) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 1135026961187029056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329300565) (lf 909804095509331980) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 95118293082253) (lf 117660831105059) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943849737030778894) (lf 1080983764853276696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116066455) (lf 14966636582) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 909808495837659156) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 954870334661230632) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279021593) (lf 783718698434543656) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047258181) (lf 945860937456959544) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 127555697705016) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 1080980471888609364) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 9298086849239174463532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930661) (lf 9127297032) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506479) (lf 990902981044551736) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293831) (lf 3309923) (lf 22541129293831) (lf 22541129293831)) (node (lf 15637749927) (lf 837761893560287256) (lf 15637749927) (lf 15637749927)) (node (lf 102158438002440724053245970) (lf 1004384089891045384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549861) (lf 909804097791148044) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 5301985295) (lf 5301985295)) (node (lf 12282388627) (lf 6862963500321660567580) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139083) (lf 1098983323848310826) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619436) (lf 127554489745446) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 954848892909928580) (lf 1116999921515298860) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 8855274917277769089064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 122609506746436) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 14765555780) (lf 3449251) (lf 3449251))) (node (node (lf 516111) (lf 819734300642705424) (lf 516111) (lf 516111)) (node (lf 1712325) (lf 954858784151830574) (lf 1712325) (lf 1712325)) (node (lf 16175194347) (lf 909801896486076424) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 1044946171204288572) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 909834884116725828) (lf 77978150488493595035746308)) (node (lf 270365) (lf 774698305040252944) (lf 270365) (lf 270365)) (node (lf 1053962173398212802) (lf 1135007169977516086) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507124957392) (lf 81373255860236) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2885804043) (lf 3228021) (lf 2885804043) (lf 2885804043)) (node (lf 102815948431499) (lf 95661806960664) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443416787) (lf 14966423564) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295481) (lf 990885386442326036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 114908697043081) (lf 136352529055768) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508503) (lf 9150422815860589019164) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827035) (lf 15570821224) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899582) (lf 134151828045866) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 9298239969427482083368) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 1098993770618060882) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 16376266868) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 114362497728582) (lf 4630618117)) (node (lf 1876141) (lf 8855274904083629555728) (lf 1876141) (lf 1876141)) (node (lf 43435743043599) (lf 9298276008120105762874) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 115458116829196) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957189) (lf 3506557) (lf 1140957189) (lf 1140957189)) (node (lf 1351139264859291660) (lf 1135009369000722456) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 882786895388966932) (lf 17249018089) (lf 17249018089))) (node (node (lf 82814444134824463330082835) (lf 1116999920441557020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 6715389554328785485864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1004418177570586674) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 115460666966066) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 131954482479168) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 7822257251347178405932) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 7748299118475156291592) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 891810590002561074) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 120960372801618) (lf 4764852231)) (node (lf 819750800968704134) (lf 819740897712504856) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174948497) (lf 8855392031758801862734) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781798484) (lf 7305793435686459179020) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 774698310208405636) (lf 878294295977984016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 6346436651858344083484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2040021) (lf 1004411579695415334) (lf 2040021) (lf 2040021)) (node (lf 16846315707) (lf 945837292856688660) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 1116999921246863400) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 9150368779262130241576) (lf 16711622839) (lf 16711622839)) (node (lf 16443580645) (lf 1098983324787834936) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 13288128572) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1080981571400237142) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503909063) (lf 9150666019036560490540) (lf 15503909063) (lf 15503909063)) (node (lf 7584194605) (lf 127552476479496) (lf 7584194605) (lf 7584194605)) (node (lf 3227955) (lf 909834881834975292) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3260777) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416524425) (lf 1080956277062172696) (lf 12416524425) (lf 12416524425)) (node (lf 120410819158163) (lf 860285394489851912) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 114358605414412) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 85766403489816) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 8855211860285916020764) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407790235) (lf 516156) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025498824900668) (lf 909818389160493094) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3691175955) (lf 878304193596047406) (lf 3691175955) (lf 3691175955)) (node (lf 855786745484361882) (lf 954855485616947240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257831) (lf 1098986074036666436) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 13960265798) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1134986279256260624) (lf 1319055) (lf 1319055)) (node (lf 1908945) (lf 1135002771931004974) (lf 1908945) (lf 1908945)) (node (lf 16040943823) (lf 7748515291257270468616) (lf 16040943823) (lf 16040943823)) (node (lf 3244349) (lf 13959528508) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 114362363510852) (lf 1597573)) (node (lf 4362346513) (lf 9150359758868735950864) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 7748299120674179547148) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 1135002771930857496) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785941) (lf 882782497342480396) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926621024313) (lf 107762072190996) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 936836693155233932) (lf 774704902311346204) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 963856087936139292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2883616) (lf 16376127604) (lf 2883616) (lf 2883616)) (node (lf 2105567) (lf 7453367404769078444074) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 954870335869190202) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 783720897457799212) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 127556167499880) (lf 16175145189) (lf 16175145189)) (node (lf 3490077) (lf 15571058792) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 120960239353930) (lf 13221568645)) (node (lf 30239724199943) (lf 963849490866372624) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 1135020364117164096) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 134149814779916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946263557) (lf 3408255) (lf 1946263557) (lf 1946263557)) (node (lf 11611226252) (lf 119852807749656) (lf 11611226252) (lf 11611226252)) (node (lf 1540278906820018198) (lf 909832138022010900) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2056315) (lf 7305793440084505690132) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 878296496611885096) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 7822194198753371848744) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892547) (lf 105015708975160) (lf 1892547) (lf 1892547)) (node (lf 1056893) (lf 134152364916786) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 954876383787122766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6778691653) (lf 927836086473326636) (lf 6778691653) (lf 6778691653)) (node (lf 16040943819) (lf 93467615510536) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 8560235103986494619698) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 134155183489132) (lf 11208302727)) (node (lf 1035927981531652230) (lf 954848888546885656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834460741651) (lf 9150666044325327929434) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104664576213) (lf 990899679556829196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 878304191582781456) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 756690503600504860) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1044957720237375526) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 9003056024455457079316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 878301994438541356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 7600878305864728363048) (lf 1531963) (lf 1531963)) (node (lf 1876165) (lf 108864469516348) (lf 1876165) (lf 1876165)) (node (lf 3252619) (lf 1802300) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 1117012567442522202) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630405) (lf 7822239238048180518958) (lf 1630405) (lf 1630405)) (node (lf 7584211051) (lf 7231925392399170682888) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 107759387836476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421956) (lf 3244397) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 819749693805658136) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 882810539452432392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896951) (lf 9002956940865608237068) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 107213926793240) (lf 13892706439) (lf 13892706439)) (node (lf 16443187379) (lf 7822203199355556839452) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029609626) (lf 14966882372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946164) (lf 936857585284857894) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159239) (lf 963877534318641198) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 1116985074618204200) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 120959568175174) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 13288439878) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 702640711002193936) (lf 1269903) (lf 1269903)) (node (lf 1044949476048404616) (lf 8855392014166615818286) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040714415) (lf 891787500258377736) (lf 16040714415) (lf 16040714415)) (node (lf 3408193) (lf 134155183489084) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 990900782826569796) (lf 155653)) (node (lf 1564815) (lf 756683906530738192) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 9298276001523035996206) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 114358336978952) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11342585993) (lf 3457393) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532267570048622626) (lf 963864884028997656) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327135158341) (lf 1004418174752014344) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 747678909252026388) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224988445433233416) (lf 4496818200) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2007225) (lf 819740898383806492) (lf 2007225) (lf 2007225)) (node (lf 139103053717661) (lf 1703999) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056891) (lf 108863060230186) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301641) (lf 878304194132918326) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723570860061) (lf 9150539916047970631720) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642341) (lf 1004418179181199434) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522835) (lf 127556905664586) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1597579) (lf 3375437) (lf 1044956072983199812) (lf 1597579)) (node (lf 319523) (lf 9150368766067990708240) (lf 319523) (lf 319523)) (node (lf 182526178574404) (lf 1116994970222854202) (lf 182526178574404) (lf 182526178574404)) (node (lf 7718199347) (lf 97865930522636) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 1080963973643681816) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416773) (lf 860280997248581652) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710125199416) (lf 14765162516) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1812111379) (lf 85766202220572) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 8855392004271011168284) (lf 135802102669463) (lf 135802102669463)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 945870282366271530) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 819749694476828716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803241) (lf 7231754255613330292744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 16375513196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 945866979670638666) (lf 13221666949)) (node (lf 96218610196615) (lf 9298113855443775946768) (lf 96218610196615) (lf 96218610196615)) (node (lf 8191291231262545068174) (lf 1135023662652096576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867109) (lf 8560117989505461846028) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95118293049483) (lf 13086515224) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 1080980466318344216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650899) (lf 1098983322371915796) (lf 16577650899) (lf 16577650899)) (node (lf 8255266907) (lf 882786898073387028) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 92363473551400) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 9297933724652820332584) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 1004411580903374904) (lf 1876069) (lf 1876069)) (node (lf 1056881) (lf 13960151096) (lf 1056881) (lf 1056881))) (node (node (lf 86322065875085) (lf 1135020368882270286) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 1116987273641459756) (lf 47834057990151) (lf 47834057990151)) (node (lf 1126030764498567338) (lf 9002776794681489833992) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457325) (lf 990899682509619256) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 774711497837576216) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 14966980671) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 8560181039900245147660) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239499) (lf 954870333050617872) (lf 3154239499) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 9297915703657241051164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439179) (lf 860288695306485802) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 107763280150566) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312389) (lf 963877534184423468) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232299) (lf 837761893963087912) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 111063828348996) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 702640708586242064) (lf 221207) (lf 221207)) (node (lf 1908935) (lf 9150422825756193669166) (lf 1908935) (lf 1908935)) (node (lf 7449927759) (lf 801715507710803976) (lf 7449927759) (lf 7449927759)) (node (lf 3277113) (lf 108858899480636) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 7748542345840383574084) (lf 155655)) (node (lf 2214830105) (lf 6420241635954756255760) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 954863182198341686) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 1098999264485212168) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1812045835) (lf 3424627) (lf 1812045835) (lf 1812045835)) (node (lf 102816082665643) (lf 1135001672419213336) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531287650685190164) (lf 1098983321566609416) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 9150697582724241866934) (lf 7453250299084138692628) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 79724190736521) (lf 117660831105048) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 837755296893321244) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944732) (lf 14966997074) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 14765342762) (lf 1007727) (lf 1007727))) (node (node (lf 10330320810210796666888) (lf 963877534855512118) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570745373) (lf 8855419032465845207080) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196222757368004648) (lf 134155385569396) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293461) (lf 1802448) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1098986069003436100) (lf 1409359877)) (node (lf 1384581) (lf 9297978747454954586128) (lf 1384581) (lf 1384581)) (node (lf 182526178525196) (lf 9298113878533520130106) (lf 182526178525196) (lf 182526178525196)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957195) (lf 3375485) (lf 1140957195) (lf 1140957195)) (node (lf 59927477723179) (lf 954865381221548056) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330671253) (lf 860288693830090772) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018101) (lf 7231925398996240449556) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570224147) (lf 963877533110681628) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 9298239962830412316700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 1004413779524010034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 107764085456946) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 116561319460928) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 9297978762848117375020) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 9002641686692668473352) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 7453376416366379712562) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 14765654124) (lf 1543577607)) (node (lf 100617059360903) (lf 756690501989793816) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 1117024657037197376) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250681444) (lf 114358605021196) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 95118293049477) (lf 138551552344099) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 1117024657037197336) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 1004400584578973734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 120960238911508) (lf 16980599003) (lf 16980599003))) (node (node (lf 46730922074131) (lf 963877533915988008) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511056563710617518104) (lf 7600842277067709333544) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7852630117) (lf 1004418177973239864) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 12348915768) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682645) (lf 1117009268907638868) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430101703) (lf 8855392013067104190508) (lf 14430101703) (lf 14430101703)) (node (lf 7584194661) (lf 107761266884616) (lf 7584194661) (lf 7584194661)) (node (lf 3522863) (lf 909828287046959160) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335497) (lf 92363272028184) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 1004393985495842824) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549845) (lf 9002920912068589207564) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 774704902110019612) (lf 16308953267) (lf 16308953267)) (node (lf 121510733373595) (lf 12819251250) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 11140956198) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 9150422822457658785832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040927463) (lf 1004418178778546244) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 127556503011396) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850932691550222) (lf 79169132363792) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15638077637) (lf 963865983540789294) (lf 15638077637) (lf 15638077637)) (node (lf 16175194343) (lf 74774038937608) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 111057922768956) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 9002920942854914785348) (lf 1106053)) (node (lf 2214797329) (lf 7600833256674315042832) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 9150512902146787754038) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541456) (lf 7231790286609372577804) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 2885902347) (lf 3277173) (lf 2885902347) (lf 2885902347)) (node (lf 129205167038635) (lf 954858784151683096) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916693) (lf 1004400582834143244) (lf 14295916693) (lf 14295916693)) (node (lf 70926621122665) (lf 97866467393556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 114909770817677) (lf 138551552344088) (lf 114909770817677) (lf 114909770817677)) (node (lf 30239992635415) (lf 9297996768450533867548) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827031) (lf 15571083368) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 882798990016872490) (lf 2105595) (lf 2105595))) (node (node (lf 1946378251) (lf 1135014320695902262) (lf 1946378251) (lf 1946378251)) (node (lf 516151) (lf 9298275998224501112872) (lf 516151) (lf 516151)) (node (lf 16175145191) (lf 1099000918718709842) (lf 16175145191) (lf 16175145191)) (node (lf 3490073) (lf 14765670482) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 945864780647383110) (lf 4630683653)) (node (lf 1876101) (lf 9297996761853464100880) (lf 1876101) (lf 1876101)) (node (lf 1504262753983479878) (lf 954876376337989696) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16846315731) (lf 14765096972) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 113254932676632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426781003847) (lf 1004410478975811604) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018041) (lf 909808493555843092) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 6862963506918730334248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 1044940128856637490) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 14765408306) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 136347495432227) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 8855274919476792344620) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 666607518889443336) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 936859785113452594) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 9003056058540317540434) (lf 4765048839)) (node (lf 1035927981531660455) (lf 837755296490422296) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131955422773392) (lf 8855419056655101018196) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250566740) (lf 7453367388276404027404) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 774704907479523466) (lf 878296495001272336) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 6420223628153316507676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644751572) (lf 122609506500646) (lf 16644751572) (lf 16644751572)) (node (lf 16846250203) (lf 1044956069761974292) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 1134999473395925027) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297257) (lf 9297942731852075089960) (lf 136901614297257) (lf 136901614297257)) (node (lf 1908965) (lf 1099000916973879352) (lf 1908965) (lf 1908965)) (node (lf 3187075) (lf 13556596796) (lf 3187075) (lf 3187075))) (node (node (lf 8117288054694580748428) (lf 1117010368419266646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14430036103) (lf 9298239971626505338924) (lf 14430036103) (lf 14430036103)) (node (lf 8389500973) (lf 9127690248) (lf 8389500973) (lf 8389500973)) (node (lf 3277107) (lf 114362363183164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15637881001) (lf 1116985074618007576) (lf 15637881001) (lf 15637881001)) (node (lf 133605361377491) (lf 860288693024784392) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 1098992667683880972) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 107212852920344) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322962) (lf 9150359765465805717532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 1564732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 936856485773213734) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 107214061174830) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 963862685005905960) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911047) (lf 1099000917779185732) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 115462009143366) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 6198808649475800924176) (lf 1564833) (lf 1564833)) (node (lf 1712265) (lf 7822347324439237607470) (lf 1712265) (lf 1712265)) (node (lf 16040943791) (lf 990899679288393736) (lf 16040943791) (lf 16040943791)) (node (lf 3277117) (lf 115455969345596) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1098992671441977412) (lf 1138823)) (node (lf 270353) (lf 9297933711458680799248) (lf 270353) (lf 270353)) (node (lf 7315480645) (lf 9298239977124063477814) (lf 7315480645) (lf 7315480645)) (node (lf 7986913395) (lf 666609717912698892) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 3375481) (lf 11476770955) (lf 11476770955)) (node (lf 129205167022219) (lf 837769590141796376) (lf 129205167022219) (lf 129205167022219)) (node (lf 117112149942421) (lf 1004410478438940684) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515496) (lf 108861583835156) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 936836693155233928) (lf 878296495806578716) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957927) (lf 981870486714056732) (lf 101717107957927) (lf 101717107957927)) (node (lf 23623368736) (lf 16376389748) (lf 23623368736) (lf 23623368736)) (node (lf 2105535) (lf 7748515309948968140842) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 7822203208151649861676) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 134153237332076) (lf 16712016101) (lf 16712016101)) (node (lf 3522845) (lf 1802348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 1044949476316086346) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1080943082922835984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967755) (lf 963886874261880896) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 7305712370893166362636) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 3441023) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 131948912050200) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891350) (lf 122609506353172) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8389615707) (lf 7453367392674450538516) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 878297596123529256) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 7895981175048344272936) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 122607895019576) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 12348522552) (lf 8658067521) (lf 8658067521))) (node (node (lf 10477894764999764770828) (lf 963883583041880142) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940565910645915652) (lf 954857684640202796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 945853785531105330) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1099005860212736104) (lf 13355786375)) (node (lf 1384489) (lf 963856087935844376) (lf 1384489) (lf 1384489)) (node (lf 63228026200147) (lf 9298276037806919712880) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549875) (lf 8560172032700990390284) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 79169132453904) (lf 1140973579) (lf 1140973579)) (node (lf 32439284424723) (lf 7600815248872875294748) (lf 32439284424723) (lf 32439284424723)) (node (lf 1558312547387064394) (lf 122606687453222) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072701) (lf 93469628776486) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 878304193461829676) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 7822239234749645635624) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 122608834625596) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 15570108476) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489035404) (lf 1135026965952036954) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15637995717) (lf 8855256906177794457646) (lf 15637995717) (lf 15637995717)) (node (lf 7584211047) (lf 7453286321284087955464) (lf 7584211047) (lf 7584211047)) (node (lf 3424567) (lf 1098986069003108412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454791) (lf 3211631) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 837764092583575576) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 1004410478170505224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1044956069225103372) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 107214061027352) (lf 13892968591) (lf 13892968591)) (node (lf 1466517) (lf 8855220867485170778140) (lf 1466517) (lf 1466517)) (node (lf 9224371956382669815962) (lf 13289119814) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975708) (lf 97867943788586) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 981891932828155950) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 1134999473396121640) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 108864469827654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 134153707094086) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 7822122127965194256400) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 9150539919346505515054) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 936859782294880264) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440961) (lf 127550597431356) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 891820485607211076) (lf 286725)) (node (lf 1826959) (lf 8855193839290336739344) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 837769590544482358) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657386792662171752) (lf 945830695786921992) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 981879282806915096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 122610311561224) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 93468420816916) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 13086752792) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2007189) (lf 7822239228152575868956) (lf 2007189) (lf 2007189)) (node (lf 138553297944788) (lf 1704127) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056887) (lf 111062083518506) (lf 1056887) (lf 1056887))) (node (node (lf 18143619751945) (lf 107214598045750) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221912093) (lf 9298113868637915480104) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129454227497) (lf 1098989372571549770) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178773) (lf 13556875338) (lf 3178773) (lf 3178773)))) (node (node (node (lf 873778601320824964) (lf 3391821) (lf 120959433277508) (lf 873778601320824964)) (node (lf 352291) (lf 9297942718657935556624) (lf 352291) (lf 352291)) (node (lf 182523896823820) (lf 1135009369000771642) (lf 182523896823820) (lf 182523896823820)) (node (lf 111830139851395719213236274) (lf 101164465455116) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624369291) (lf 3539321) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 1116992771199516696) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295802005) (lf 12819005460) (lf 14295802005) (lf 14295802005)) (node (lf 16712130805) (lf 127553281785876) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422724115) (lf 107212853215260) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 9150539909450900865052) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 891817741525762098) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 120960239091754) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 113262784528448) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 7822239236948668891180) (lf 1597507) (lf 1597507)) (node (lf 16175145129) (lf 7453115184498247565320) (lf 16175145129) (lf 16175145129)) (node (lf 3490079) (lf 891810587452342322) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3490135) (lf 1044956073385853002) (lf 1613957)) (node (lf 127005338443943) (lf 9150666003643397701648) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 1080983764853276736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 828739304498331660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 13086752803) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 1117009263874179096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134423) (lf 1099000914557960212) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 891794097328144404) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 107213658521640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 6715398561528040243240) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315726437) (lf 909832140437930040) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 115461069619256) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230805) (lf 963886881576763476) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 1135001672419377196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194667) (lf 97865662087176) (lf 7584194667) (lf 7584194667)) (node (lf 3359023) (lf 8560172056890246201400) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 783718697226534936) (lf 12416524455) (lf 12416524455)) (node (lf 63227757748243) (lf 1004379691844468744) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114389) (lf 936859782563315724) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301723147) (lf 963877532305375248) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 6420241642551826022428) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139091) (lf 882810541734133802) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558077) (lf 108862791794726) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 117108525670533) (lf 981891932693938220) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665770) (lf 7600896320263237877800) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449927751) (lf 909834881834975295) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 13960249412) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 756683904919994384) (lf 221199) (lf 221199)) (node (lf 1630345) (lf 9297996778346138517550) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 9002812823478508863496) (lf 7449731119) (lf 7449731119)) (node (lf 3326265) (lf 945866977925742652) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 990902981849858116) (lf 155659)) (node (lf 2214830097) (lf 6715389541134645952528) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 1080963973643763766) (lf 120410416439435) (lf 120410416439435)) (node (lf 141303419314385) (lf 1098953083654602760) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 96218878664843) (lf 819750793317302296) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832804051) (lf 1099000913752653832) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 936842190913880084) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059469) (lf 119859854393368) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 7822257242551085383708) (lf 31339772698647) (lf 31339772698647)) (node (lf 1135028616763703452) (lf 1802431) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 127554758180906) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 981891933365026870) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11658900734477227884572) (lf 9150566937645734903848) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 13282196226605860044840) (lf 122610312167506) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326229) (lf 15570960488) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 936859786455629894) (lf 4630585349)) (node (lf 1876137) (lf 837748699823554576) (lf 1876137) (lf 1876137)) (node (lf 1695823) (lf 9150666026733141884986) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 111060070252556) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946263563) (lf 3391869) (lf 1946263563) (lf 1946263563)) (node (lf 59926403964941) (lf 1080966172666970136) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 1004403881905946644) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114409) (lf 7453286327881157722132) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 122609506598962) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 108863597101106) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 117660831105088) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 837764092986343468) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939)) (node (lf 3227943) (lf 7748524321546269409330) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 134155184242804) (lf 2617319431)) (node (lf 127005875364007) (lf 774704900767711256) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448465) (lf 1135039055815114816) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250681428) (lf 120955674787852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6346382602072256233604) (lf 107212047581200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 1135039055815114776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761493) (lf 1004403883113906214) (lf 1761493) (lf 1761493)) (node (lf 16980598971) (lf 114359142285332) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190509587) (lf 981891932425502760) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511308765289750265880) (lf 7822203205952626606120) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315693637) (lf 120959098355768) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 134152767569976) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682637) (lf 1135023667417153620) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503843527) (lf 9298113870836938735660) (lf 15503843527) (lf 15503843527)) (node (lf 8389533805) (lf 13959757832) (lf 8389533805) (lf 8389533805)) (node (lf 3162419) (lf 120958627971128) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541129293829) (lf 3178857) (lf 22541129293829) (lf 22541129293829)) (node (lf 128105521160359) (lf 927833887449874456) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 12818907144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443547861) (lf 945870280353005580) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 7600833263271384809500) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 12819300408) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619388) (lf 134151559610406) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3691192343) (lf 1135014320024813612) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 9297996775047603634216) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 1044942878508122180) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 13154222148) (lf 3383707) (lf 3383707))) (node (node (lf 1319067) (lf 1080943082922508304) (lf 1319067) (lf 1319067)) (node (lf 1908933) (lf 1080959575597252654) (lf 1908933) (lf 1908933)) (node (lf 16175194319) (lf 7453367386077380771848) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 1098989367538040892) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 945870284111102020) (lf 1138821)) (node (lf 4362346521) (lf 7822194185559232315408) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 8855392018564662329398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731804368) (lf 7453151215494289850380) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5033517067) (lf 3309941) (lf 5033517067) (lf 5033517067)) (node (lf 129204227498123) (lf 1080959575597105176) (lf 129204227498123) (lf 129204227498123)) (node (lf 121510330785989) (lf 860288693293219852) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926621122617) (lf 101165002326036) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 720655664502898824) (lf 878294296783290396) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 927827290380304412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827023) (lf 1564780) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 120957688053802) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 107214866481210) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 6715398563727063498796) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 134155184103540) (lf 16712016103) (lf 16712016103)) (node (lf 3391773) (lf 14093746258) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 120959567495238) (lf 9463472261)) (node (lf 125355869667460) (lf 927820693310537744) (lf 125355869667460) (lf 125355869667460)) (node (lf 1504262753983479822) (lf 1080977167783411776) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 3359103) (lf 1946296333) (lf 1946296333)) (node (lf 1351139265865949196) (lf 116553870213144) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 47834326425623) (lf 891817739512496148) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016057) (lf 120956211658772) (lf 16712016057) (lf 16712016057))) (node (node (lf 10403094675) (lf 774711497837576227) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 774711499179786280) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 122607492759602) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 127555295051826) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537319477269) (lf 136352529055808) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 9150422824656682041388) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 9002677715489687502856) (lf 7449960491) (lf 7449960491)) (node (lf 3162411) (lf 945870282903142450) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 127558113656936) (lf 9597689991)) (node (lf 1035923583082487942) (lf 85766202163224) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 936856484028383244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 774704907278172292) (lf 878297594512916496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 6715371533333206204444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 120956212051988) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187346) (lf 1134999473396146216) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711622825) (lf 6863008542915004121128) (lf 16711622825) (lf 16711622825)) (node (lf 16443547845) (lf 107764957872188) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 1703996) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 1135024766928781398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 9298276000423524368428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 134149546344456) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309875) (lf 945863679390810172) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749897) (lf 1134999473395925016) (lf 15637749897) (lf 15637749897)) (node (lf 120410953375891) (lf 1004403881100640264) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 990907376138338316) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 107213658325016) (lf 13892706443) (lf 13892706443)) (node (lf 1515699) (lf 9297933718055750565916) (lf 1515699) (lf 1515699)) (node (lf 8191345281055680184474) (lf 13153894463) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 7748515307749944885286) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 981877083783823400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 122609506762822) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 14765572166) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 6346382602065745772560) (lf 1826977) (lf 1826977)) (node (lf 15638077577) (lf 9298086850338686091310) (lf 15638077577) (lf 15638077577)) (node (lf 16040911055) (lf 882780301003620360) (lf 16040911055) (lf 16040911055)) (node (lf 3350935) (lf 127558113624124) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 990907379896434756) (lf 1204359)) (node (lf 532513) (lf 783705504295010320) (lf 532513) (lf 532513)) (node (lf 5033730061) (lf 927843783054721082) (lf 5033730061) (lf 5033730061)) (node (lf 8255348851) (lf 9002677717688710758412) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 837765199746654346) (lf 100059853537304) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832804037) (lf 891817738975625228) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259515448) (lf 111060607123476) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155217544) (lf 878297595318222876) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957911) (lf 1080949679992602652) (lf 101717107957911) (lf 101717107957911)) (node (lf 23623368736) (lf 860288695843356722) (lf 23623368736) (lf 23623368736)) (node (lf 2056439) (lf 990899681570095146) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 9150368781461153497132) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899561) (lf 134155384815724) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 16376365172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155205) (lf 3424597) (lf 114362766164042) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1116971880478670864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 981901273039798336) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867123) (lf 8560090967907697573900) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 136347495432216) (lf 25841409253391) (lf 25841409253391)) (node (lf 1540295949585793046) (lf 945860935041040404) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 878301994170105896) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 8043555127638289121320) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 882810542673657912) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 107764488110136) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478020867438799962132) (lf 981897981551394894) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026937276495052932) (lf 963864884029161516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 936842190108573704) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1044932977333436466) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 1080949679992307736) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033483997203) (lf 122606687084582) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662549) (lf 882782500026875916) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140973575) (lf 79169334018064) (lf 1140973575) (lf 1140973575)) (node (lf 63225878437907) (lf 7822176177757792567324) (lf 63225878437907) (lf 63225878437907)) (node (lf 1558295504352788506) (lf 1099000915765919782) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 68727732084845) (lf 97867675353126) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 107213926957100) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487963) (lf 8855256902879259574312) (lf 33539064487963) (lf 33539064487963)) (node (lf 7449944167) (lf 134153237332028) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 884796) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 1712327) (lf 9150404811357684154414) (lf 1712327) (lf 1712327)) (node (lf 7584211023) (lf 7748434226463977652232) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 909835981346619452) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9731907719) (lf 3285391) (lf 9731907719) (lf 9731907719)) (node (lf 58827026571307) (lf 94562295316504) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 120955675181068) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 107214597963800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007219) (lf 9150368772665060474908) (lf 2007219) (lf 2007219)) (node (lf 139103053766869) (lf 14966898758) (lf 139103053766869) (lf 139103053766869)) (node (lf 140754468946140) (lf 101166478721066) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 9150512894450206359592) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 122608834936902) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 13960298570) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 9298113871936450363438) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 990902977823326216) (lf 1974385) (lf 1974385)) (node (lf 3473729) (lf 7453376426261984362564) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p32009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c21c50b7828a120218cc395063142d63b98808a167155411b4ee587223b92858c02720fa0bcc19850af8aaa42b615c90ab807e08da854c09f0829429e0d281a10829429628a8179004e067c10450a391721f1a850c51f037a427e42b909d91621e5a81fc6cb0d92150a06cc5bb0bf9035606a801701b139ce04f84169ccf3e4420e8f7e9bfb37f480d9097201537f66fe841f083a39ca6fed03f0846399a6f8cdf11c0a10746fe509b8d9a140c37f50998332138a84bc421083a395a84ac5e10c15111e28b80fd088d424604f841888e31b4423884f8a113140c140506590023c1642f885c9dcb087c1d24e65807a1c04013489f8d8e06741b441dd8bd61cca0edc1db03de0772441c48b024e056a43dc56b00aa0f2a3b9c8ab0ee520a62f88614902b202c3f1c89b10f51f1637486528ebf1d7c44a86528f731a2c0bf83308f6b1224094815a8f5b084c0f6851d0f3e22e442a478b90fe1e2a3d5c79510be2292359c5f105ad033e04e80ce8d531aa435987328ec70ed43b1426f8ae609bc30cc32100c60962309c6130e3218623b1c5c30152105a3acc5490ee61ddc3ac8763112221d432885290b191d9e36b83748e0304dc09a8208800f001c380870387d63e42380c02f1edd06ee2c6806d8fc61eaa003c1bb01c201bc03680e30202036c00387c4888f17ec2234675873a0b521f6c5170bf6112a014c1c503960314104813500510a0638087150e0500a60688027038a072c8324007805a001c0148f0507d63a82014c02f005a3a6c017802921220aa415c8cf919f63c0c84487b90eb21eb440a882911063b941408f63038a072c06283b300ca082409a802687bb145c2234007805a19d40038ea707da3a82003c0070ce900263b387b4800f156c1d8802f005a00a41df83dd000e39947c78ee904d605a452640078012001c000856b047e0f2440cc7b30a4b214c40c43dd87ba149233ac02f005a19d48488e9a8ceb00bc15482b90cea227c7815091805e00a406c81d11ed52206389860b116e207645c8880902722a440e47558eaa204a414c0070002159411f482190261f8e454886e8f6f221c41444af876212ba214c8a90f6d06ee21481bb03660384037806d01c60404016800900021f14140882105520ae47828ea11d523a1c84487b907b21d643f18e9ca113001c00185b5050d1f8e40a8870850300bc016800700063a6c772828105520ae47b78f030b6a0a1c3db87b90eaa1d643f1881511063d8c84483071ee142262bd822b20ea0c0c1858f3f0d320d3a3f3c7670fcd3de62da85b31e351f16015802d0f8a384c782c55b076200a425383be90731d7c41c488380120004438c56307911da62c6875b8eb221c2214c0e1020206cc017802d0052001c002800308521da441082a9212219d444f8e651d423e442da82870f760c1c17e875b1f26220c7984e6587620fb41df8ea7095a3e6a44fc02f005a001c00280031ede3a6c2da82870f760c1c17e875b1ee23cb4441c7d306ba188c173482183660a023eac75f0fa91e663ac88148377038403780e3020206ec0d987990aca00240008007047e1ecc3b18819079200bc410828105723c0c78483d91e0920862b280090002001c11f87b30ec620641e4802f005638ac71883d91c591f16017802b1c551e66017802908521da606c82b91e063c3c1f68f08885300bc0158e371c560fb471841bb81c201bc017802b000e000c00081bb0ed2159411f87ab0f5a1d543ac886f0f7210a4143476983760384037802f000e000c3b487ad0eb21ee414385b51ede1db67d083ed1f211da60178007000208fc2b585250ed20f761f683dd1ee51da67b383e11ec514962928f6c8ceb3d447ab83ed1eb916de45587ac895f155c25783be8a4b3de41ec8f8e85a30e7416844298a4a16d42db85b90b16163439f860911061da44138428837706ec15481b3020200ac01682811c4a0bf470942818052036211ec763104107ae3d688ab0f7106ee070806f00da079c0f1802b005a002400380011cca08fc3d587ad0eaa1d643f1886f10ca42241ae8281037608f43cb87990ed21db43fd889f0f8a07ac15b85470a5a162c2c686750c461cfc34f50898fa21ee4003800500060b9c295828a847b3994000806f01c2001c11f87ab0eaa1f8c15481b300da04040f381e3005e00ac016802903761e5c3b487fb211207ae0f581e3061a08f41a687430745399615481b302023992844c0d9211142462aa855b1ed942268448237212238da11ec00700020c341a78e710479424e45487aaa12309d47134e658ad615947324e718f5622a43f14e65805e00ac01480d91c560fbc73883df1cc9423e3e9908d91361eea845c5650b1942262aa855b1cb9421e10c8071210b147c841c10b2103216c83fc8870efd05e60bc817d004d41f60bd8177004d41ee36681a509f141e60708108a0ef175405c842aa0eb019412c507383d6079c35f836b0de21fa445c88aca0e30e441d140818bc21d14070821d0a3e215442d876f0eda21243bf888509c6041c210860880fb01f40408026a0df07c40fc81d89f9b06840d284189f8741bc7e684231f8541be210841f1f9141b61da83b120da3fb47e9c4231fa541b6210841f1fb541ae010853b04b541a638e871503460dda833c05f20cb018c104506380820efa830c2b1055a388282fc21f0741) (ReplayFast.packedGroup 6 0xe861c883a0873f0e441cf446b875e11aa1e3c3ab078d0f261d583c888df0ebc2374785900a1e12099c8050265200e40288028fc320143f047cd900a1f323c1c8050f0507b642f81ec8f37217c3cd483390be20ca3fbc85f10a11e0642f87808f2b217c3ca40138fee004a3bcc7f70ef11f663fb87d88ebb214c3ae483b90a620ea43fc887110920c644388308c4f228c313483f914620fa422c8a3108921f645888ae909722c442548279162209a3f5c8b10fd51f0e45887c290c722e4431476191721d82424c8b91091210645c8840905722e441547e991721fa23edc8b90fb521b643f88948feb21fc3fa47e590fe1f923f9c89b0fe517a645585e88f4f22a43d344ad915212b241bc8a9106d1c4e460871290d722ec3894869917e1c4a432c8bd0e25218e45b87128c4f223431345e990fa17a2296c8690a591ea6432852c8f4f218c29647a590da14b23d1c86b0a5907b63d381ec8f3f1e940f647858f5207b23b2c7a303d91d863cf81ec82671e1409940138eca004a3aec76100251d5e3ae80128ea71d5c00944ad8ea6004a022c045095a45b21b6c39306d90da61c9836886d70e4c1b5446d875e11b289bc21f226d44a61349128a24b09ac892511587324452878c26921e1418e1d89062a1df0ec487750d78732435a876c3b721d945c610e90b89dcb1d24772489f8b72227a853c3b5214d42a61da90a8a16f18e485b5091876a4242739c3b51ce521ee1d5887a88e3144c23846b3873a1aca3b3c3990ecd41ee281907a85a70e7416942d9873a0b62225c517089545be1da906289eb144c27a516d87620efa20dc3b5083510561da841488270ed420944458a2e1112221c5170885112628b8448865f0e6c197433387360cca19ac39b066911e61db847886eb0e641ba437387320dca240c3b7090111ee1db847a899b1454266432d87360cb2198c39b06610f5e1d983d6882f0ed420b4419876a106223fc3b708fd13f628984fc89f3144c27c44f78a2613da27dc51309f53f361da8fcca2830ecc8a050e1876e43823dcc39b0f7112be02284aea2d70fac08c51698be2185a8b3c12705ca20bc0ad5165823a017c12b5163831e458642c879391461e4a16ac25304b215dc16a515f89d208223d0c7a103d9457601a83bca2b7056c8acc85d0779455e0948c10908f217c42347dd91461f728aac05f0411454e2f88610a2a30a341b9514f80e237228a6c65122970ef48a4c80f112d451e0938c10a28b1e3444b51438af215cc35c514180ca15ec1eb513f8d9e1b2417a513d81f203d401343bd87520ef289dc01b0a6a08da89cc53b0042095a89bc7490a3944d67528f5b226706e471a51318e92054c886909f224544be1be911a88fb0edc23e512d870e446a895c39d01e21aca894c03921c6449e2978236a24b15cc859801504b1448e108837d2243065c0df502189161224810511f835a03b410441e18e82446422c8849109622e44588855108614740f084bca23b1d04886821310c206fc3cec8050f39446e10f90faa2330674363911788b2138288ac6cf06e9444e2f685eb0a8544463a0851d0d3a443e42c88a191462282886c2130a392a7e54f910d14da0cf4534510d86920d0c5ac4a9f86960d041a38a9e928f443447b8349128d44361a58347120d442e06581daa21315cc2d54e6d883a108c73647bf8ab61efa883c11f100d30461d4803502b221741de447d8c7211f2553cc11154d441687b8932a1b7436c5908b1306f62bd2881c74d0df5331e6638d95090e35d2880cf711d56121c7cc447d828a11f24a9c953122601c447650ff957e2ac41bd8a8aa1fb254c4db8345122543ee3a4851d21f3419483850f7936e0df44d150f5876a170c2a150dba1b62f141be8bb6a1e714ec010825886ef0e641bb50f18072016c04347c18fee1f02608cc11068a0cec5b04c1196f60cfc60850ef808e0efa553caa714ea0ce455f50ed827611fa875c01b0042021a874d0df21c5439e00f8086a1cb145426a50e380b60962870c5130a2a11e286fc5790aee1cca86ec28d06e90b9611482e4a1b70e041c38c24a1b30edc09d847ca1af1b3c1bb41dd8e9a077286ac3b708f9434e2b180510b1a01dc868c8750eef214c3bb50cf929224241a289a6903b15cc12a47c7903a1f1a866c0e105910de61cc8378a1970e643678378a193170c05482a4a18f0884065811a85af0e7416b50c59c4238a41568e38a187152c2c650c18bf217d42a14e7f844e023c1444e699cd2396c20e8e7ea17f152c1de507584ce0cc412d505f8e721bba44fc227012e0a22407c853101d1e36429878c90cf0d2c328485d90221e3e3fb878e8f7f011c11b46db8a6e14e436d47bb8a6214cc36d47978e920df4108819d0726215442b885d117222c442f87e90f2e200444f81bf20be0b6c0a4833706111dfe2bd90748cf708743a285e1072e03841ad885510b622e4443879f0f8e22dc3bf8885217a0b2408381090c12182c13d8565009e023c01585b50a8e0a243df87bb10a6226c3b088670f5e004c296824102e619ec0f6871303261aec1bc50bd8bc20e5c07082c687471cec1c8821f07120e8a85dc73d074142e63a2851e8053032c062802900be009a417c11f0f0d1f3e81f874b0e651dbe1d985170a2a0f5a08fc8a90f9d046608f81f302311dae42088450ede1dac42a882f0a3e)) (q (ReplayFast.packedGroup 6 0x4b36312813108d54b2e2ab84a5007700ec8b65181890e460489b52c987360e74963c05b04a54b162f08608a163114485852c387261afc43147818e8e086c3c046378e9e169430846338c6e18ca960c6bf0de1491e013913d248d4afe256878702b1481e0759206a57b1c5c3938610a57719dc0b884bea5733c143fb851f03be138a92fc21d01c6497c29052b784324ad60c7879310b2148292dc73b24b54ace07680ef004d0da60cb86bf06d14ac63448334a0770ffc81d52af843a488a956c67d02ea0c6a955c1710cee12f23cec3850f394aa609f8026a54f148494f87e18fc22182952d07d004e0bac1984e65813a3992951c09d01ad4a861098199232947fe1a191fea53f0d0c0b78679063544463239110a53b432427e80a503520a9429f8026a31b16248c6529b82fe133294cc6bd22fd4a5e10c8190a52b19dc34f51ff82de4a2a734d1ff1cd104fe0a1813f04114a4e2e985cf17ad4a4654685cf15114a3e2ea85d3159d4a362278762a5171d048f5c21923d54a2600a801d01ad4a1e1cc81a3041148b607d85ef24594a160d18378a5071c5430a52818bf603f422451c386f609f48e1527f86d649fc83851a584fa0dec363819d234a0dac93fc7eb0ff549f610f91a4a4f71b1c8e052798346435a93bc20f0e7202dc90f5275816e083c939d1f524e34204083521b8346486a937c0f9049a0b5a936c83908d91e7e3cf8106a4d70874934d1e10211499e0278240a4a317ec928526587be112a931c6bd0de149868f9867aa4bf10dc92ec83110b5496e28e917d0ddd49663f08712a4af120425848ad84fa22b28bfc73b22fd495689e82d6a4a70edc1da84f6a4a303f416b524f8346075a925d24b032120d63c28834a49b06a4104479d832e1afc3ce81c0a4971e4c3b2524984ca182a923c28f0ce9490e12182d305a21c9c921524584860b5c921c201066549060cd8368a30b03f48c2523f8b1a1d6c404523d80d208e42bf8278a47743740435239a2fa147291bc1fb023948d61c3879aa46742740e052319cce3d9a917c84510b148b61e88448a457054c0de5229a10247da913c84b10ad489603881088f3741c40e0879b1001488e0718106a443027401f80d2a43f173c85d521d8e9a20a245ac7211169068642088550a4101f60cf81a100f9486e14690caa14b031c85251ef832e47ba90cc19f0342009a90bc23904f147be1c291ee8f3f41fc3cf521584720cca909c84b105948460d190caa4071784070885510b6428c83f887f217a480c083520f8e2e1c7c37f520d8b4e1842905c41f1edd1a0e3418732a4130ffc903c5e7086d18ce3198732a40b179c1635203855e18228f8c1a323e148061fa8278a3ff3dac20f8f82a3fb1b5c1bc50bb81c2178485d51fb851a22d40fd90caa3f30e2c39e9070a3ef038408351f58e76147a8f9c85b10fe41fc42a90a301c2178484a888504c604228f8c28d116a1c841bc51ef8d7e0daa8f6c73d20e21bc443e87faa3d714848b08190a3d30b4416b85f50549479e0f38780a3cb065c8f1c1c1213a215c28d51e1a10214828efd0a30ef9477636383ff09c5476e14885c4a3b341f419951d781d610e28eac6d909f9468e10980b522e2468c42d81e720fe041a8e9c0c90186009a8e8c67d02ea12fa8cfc5df233d473e0708780a39b00f40684781a0e21e0408351cb81de04728e4c0f1116b0a3433a48b38b9e1ce40cc86bd07fe1bc445984e28f3b1bc43ce88b4a38f021408c51c58b4e184a8e1c19d0d8e0daa8e0c19d09c546fe07890c6a37b016c12b43e987d204728ddc73b0baa45fa8dcc57304ad46de0d284faa36b177c21b51b38d7a138a8d8c3e7023922ce3fb88b2a347084c8d15073a3261822456c6bf0de241cc45690a3058d46be0d786d909f518360a981be8c0f18343848606a35b08448d451ab917620028d4c74720e11e063c08800a34f03c433a51a58e9241c28d1d171213e07028d0c0f1230d467e0718436a33b21fc305519b832e07028ccc037232f027c06b51958382427c28f488b9006222a8c9d18b0a4146460cc918f8d7a445a8c6c5df0c15462e7828888a31303c414691878be219d28c2c5fb0ce9460e2f382c8a303216442284bca2ff1474378917d90fa215a8bdd17122f34204084517790023c1489b5175901e1e8a8b9c7c10f4945467a6911f9e7e108c71350fd90c62152842c21d0172421286ec05700b20822866c75d0f45420e8419170a17f07b443450bb820e18243c1c783111542c62f78448a143007404350798aa2453283ac6bd21312a9e0718108928f121474d48c19b4237541578dba917f38dc7d082af1e1d22f63f7873b11773c1428e48b988a6184a45bc5f105a522c6377854d0de119ee1cc867a805300f401448afa0ea095a455c39b2161078633b81e09153084c85048a38e82147244dc39922a12256289911e911b00bc85f41dd8d960772443c94721f90efe1da83be910b0e5c8664883873a4372438ca9f154d217e1c890ba90a70eac4384851806a220a170c22905c10e961c883a4858f0e5c1634285844e0a12144c22705110a2e113828a850f089c143440b875a102a402c21b20f10f2e1d583ca86370e5418d4241844a090211fc225047d0b261cb82c885870e5c1614317872a0c5a1b3c39306cd0b2e1cb82ca858b0e5c16242e784520b9a171c22905c5) (ReplayFast.packedGroup 6 0xdca698c02301ad34ae27290ec9a4f1b7c3728d2590c622743514d1f8046034a675c2110f35339e098862508d9339600782e699c7200c4534cc985ce1f643d24cc5823e1fc2660c7430d3e229c40183a497730e2c5dc4cbb8a6214f43384cb3824e00d40ac882f05c90026004881094d306245344cad8a520b92650c4ad0f0d327e68b82fd19424bac17b8c9f196634fc6568d4b1a7600d4245914b0f8932ce64f8d1705fa32849758cf9194e342c67a8129091600d43e288970f1a05640c48c6f07ea341a658c2b925c532ae0c48c109943327c2a88cf8993f0bfc68d4c97803a034a646c0190046034263dc4871a1531d635b83588f8b122431087c4951f0cf41a48a8e98d31a64328400386ba000a5cbc5630b15283e31690d488cf0cec50743cb86762e5a13fccc907360e7413f826b10390b7685a83bc850700bc1de90b500e909fe6c58cc9050609fc1338cee84ff0a0c13f8d131ade4c6c97f839b073a094c12a93030092007400f85370a72157416e8c7b18ea31cc181830518d2323401a8cb085bb0e641ce839b04aa14dc129801d054e15740249303050609fc1548d6f25fe0b746b18d3f1a4a339c1d58303060a08a46598d731aae049c311835d153e0b9c6b4930d0fad0b761cc839d0736095429b8253003a0a9c2ae8539003e0124981828304fe0aa46898d6f25fe00bc2338cab196232ec29586250796350c6728d4b1a760d7416e881b0f8239fc44f8c971a8e327c84843cb87320e741cd82550a6e094c00e82a70aba14e400f804925fe0c146c08ceb1abe364c1ae82dd10361f0473f889f1942361c84884e51b2d0b7639281fd07920f2c21784b3082e0b7265dc22907520e641ce839b04aa14dc129801d054e157402492ff19760ef44038755023e1e9c6608305198a33ac6af812725ad33061cc839d054e350c67283c90b7210bc20b8d46997708a41d48399073a0e6c12a853704a60074153855d0a72007c02492ff090632ec6a18ce5195a121c6a78d4b21aa11fc27284b31a8e0f2c2dc8cbf8a4a1e8a65dc48304520ea41cc839d0736095429b8253003a0a9c2ae8539003e0c146628ceb1abe121c1ae8d971b262a7c23f84e51b0d32c61548cab04520ea41cc839d054e0e6c3118ce306b21a3c8a68483091612146588cc1197e11fc2728cbb194a0d7454f4ce38c7a0c22655c22907520e641ce82a706060c1c6a18ce51aa634ec311835d153e351c20b8419085e214c40d87d905ce04c46a58c9f89ca353a40bc75f102d2a7e2dc9173113d119e01792ff07520e641ce839b04aa14dc129801d054e157429c801f00924c0c1418d6f0e4a07f46938d1f19c60c0c1828227195634e424583bd100e1d541e483cb085e12cc20b8d2b0b72025c3d384ad08ce34c416ed0d50902123c27d42839a2635bc98d92ff0e3a0e6c395839d066e33e46ad825304aa4c0c024801d0a6e15741418d2718e600bc13282dd21a606244388c9f19550b761cd8a9e85070e641ce82a7073631bc01782651b3a35f4132802f04520ea419b83990e3a0e6c395839d03120d0c19d887121862d2c5b286b910de0b7418384ad050632926cec33707321c741cd872b16ae2d644388a690d72198c0c4830716c60dfc6584d7d80ee1de443b8a9f218535ee132802f102220243bc875b00ee0d0c8614d5b845609fa64fc3070d7109fe6898d6f19f2356c1338cef25fe327c6ad82671af6097497d827e99fb0d0c1a48ba484ff00bc1d483990e3a1cac1ce8cfd19c2158c98982270312329c18386b91a361a6417e90c325be33b467a875b0c460d743d4827f17c9356e1cd839d04a600546ad4d7ba63631ba6adc39b073a449c12a4c9fa636327c0178c6e993f4bfc6ce931d04ba099c64f8cef263a09743bc88770ee2047c97d931b26164b3c18382ff19c231bc6538cf519da06241ae812725ca0cf41704c9f8ef220441de83990e3a1cac35c8c9f19de35f46c08699091635ec65b81d121b6356a6bec77919de21dc96786991a35327e43b8cef193e108c6be4d9d87360e74297822f04a935f66ce931f1af9327e64f8ca1263f1a64967531d87360e741298015046d4bee1cc839b073a366e15092fb053d35be98e8d6f0a9e366a98ec54b19f14c6e13492c8a63305c494a87ab8f56063a98bc33918314c562728478a28f122c8a3531380a201da988c48309a94c36292930d082d4c0e1cc839b073a094c12a801f26054c3e028818900ed4c3621783c8a6174bfc67e53098d1e1352983c5c301520a9a6c5c55b1b154c162da87a6a60714e417a4081833a1b1c0404d8b9b1643ba980c7990ea527ae4f5833d13d9362e1f5849f1b154bfe1cd839d25fb15ec032825aa5f714dc00e825aa5f3007406852f788761d8a97ac4e5212100ee2ab803aa5e7158c3d352ed8aae4bb23cac7df0f2a063a978cbd906862a4a977c62d0ce14bb62559062a5d70e641cd92e9828a18e417a400380060014144908f05cd4b9e6268343181d4b961cc839d15562a4c13e8a7ea5c70e641ce92d4a5c3062486952df87362eae5e2833b17554b76311812725ba0b943eb811f0f1a223c0ac83490ca14b7619e833b25b5219e311812725ba0b943eb811f0f1a223c4338158a5bb0cfc1a092db82b2451432852d986ba16d473f52d786ba0b9a96ac09d053d4b4e2b192d180a20f2a967c5632185))) (q (q (ReplayFast.packedGroup 6 0x1f7c2a5857f261609b401a83bd10221de46848cf1261e0fd463848478afe4c2c4238cdf19aa09b46668cd10afe21942a583bd10221e3c651851302b606cc8728cd90cc6142a423ccd504da3334668857f10ca152c1de880d10da331c66b8621108e194266ac26d199a33442bf88650a960ef4406886d10221e3c6638cd719b2128466f86212635331e6638cd1199b0fac66a4cc78a2a09b42bf854b10ca331c85b90e119be186c984914c998f123c66c4ca38a2a144c094812719ae36746664865806a4c2a136cca30afe34a467f84830292145428988651a8a122c663826d19bd351624185150a2633446b6826d84ce11ec870801f0a7209b2432c48310c933fe6948ca3090605243ef872d040607fc39490b71ada335c2a580350ab20c1467f8ccf8072016c1348cce99ff353467f8c849a53328c24181490fbe121c2448cd11aea334c1828d290a8e35c2694cc7d005a350467fd0e504ca062434790d299a7156422b872d040607fc394803900b609a41828ccf85fe08dc198814721e6491c1294ca39946120c29990e10aae4c8c6cc84891b1d32e60fb81ff0a264bb465c4ccb805a4c3a651c48321dd317e0e986fb0a15219638d85150e521ae426a48478d1e43923efc5150a2e33fc8a08cca8eb3201c1de46e186620b5218dc6b121c900ee2b1803b267a3592136c25906a6135201dc5630aca1d6401d84830916121c6c190b7194500ee3ac85630aca00ec19b85610a4614a428a85170dc2360c358826d22820f9c9a0831b05f63332136c759006a148c01d85630aca1b846c186b1077a201c08f83370ac214a42ae8cd310ca09b49a0831b05f634a218dc035077a201c41b811f0a2a049c60882e503060c6c26a87df0926211c65184bf08d52196185831d1a52049c17246e18eb200d42b18565007615842af85230a52453434a8ccb006a0ef4406886d0ca6453462f85150a2e450437088650fba318c17b8d2898c700d41de8807023e049c172929f18211b8628b851522821b846ae4c5f8a2a145c631914118bd1dbe3b9878880771dbc17f803a9947145428b8cd7228235e201dc03b0eb34cfc654403b8aca158c6678d830d321c6c394857f0d7200ec9a082650a2a00b40c484d509064d0c006875900ed00ee3b792e50aca158c66785230a520f9c6bc933f1946351401d93451b061a641f8914d1ac94d1617f876e8077158c2b28483090e12246b2803b1b05351601a83f11ac91dbe2b28563199e1574101872906624cfc651876f19a63514016934518fd35162b28563199e4cfc651876f19a6080c39483310aba35149a2c26921c5351699f8ca30ac61594667876f1a52049c9a08d45268706242b185650a4614a42418cab02b235943c684a5112e31a46c14d458aca158c667933f19464d040c482650ede1c8c38d81ff0e5215fc87286b91a8a29c4331822b06ee35745648a8307062ab26a2c563216e35e42438d451ac91dbe2b285230aba1454289851722821dbc1f38ccd18da0f6c00f8127031235946088487090611ec66b53418a2a145c63f914118d94cfe2bf8c938292324a99ec3db1a8b0fac6bb4ccf8a2a145c6a29141199d09b613690e2a6430274151531d8ef2206a985cca91927344464981d10a2614242518d10a60b1bec2864c939986324a841c21d2105367e11385472609340e24990b699d304c43128cc89987330c6544cdd893242da661d33d1a0634546618cdd0a964c2c6b84cdd9a2a340c66193211b224c746748cdd0a26145c20985ad261635c4019933f100e0ef424283071b3d4cfe113933ea617129c9854cdd8a2a145c2b2856319b94cfe1d787a70c4a188469b83011b3d4cf668185130a2e104c29884231a22011467d4d198ab643ba681cd031a314cee09882e69a0710846815339894632a299bc5830f4d35fe2b2804f04c608fa66ecd7f22823372876c49b21d942d610f874922ee0e92255c4ab216911a625684690f4d32e60e9850a9947145428b85650ac6328c8a08cb8906b20d421b533581c649aa6b2c5150a2e15942b18cd1228235926c1c5150a2e337c8a08d82a667462c30450b5a5da07dc0ff8513095e42d2998c0550ad60f22997c621228a1ed2996c49f264520e641c8756a65708643a0851d2653443c351531b8a261ed432981b326354c9e4228764a64b128c87253238e461c6c28986fb0a0d49b6094926c8ebf1d7c40653218a2a144c28b84150826008c29e8480a63f144c283531d8a26145c05485c308354c6e36e850ca61b128437d530b8a26145c20a8413002e14c48b653038e12147a97fc0e701d212b2972c5150a26367296fc159228b451432952d78496150a967c66309a948160759204a2e745cc28f529b88a6185a8f3c1290c424332893d127074946763a2917122e7462c3055127a33a1ffa876c5150a2639fa85bc62d21c142d60e985089cff04ec23d4d9d876e42da379c73b0de51e6e05b820f0e720e2c8f3879a9b2f1b640d783789b270e2c1c28aaa9b1711342244d878c8e228c6c0d10f0d3d20be41782e69afb015411f4d738d9a13d26b7c2a30a6e095a6b4c5c30831358e28381a50a21357e28385111ab7069427e4d57a4b20c6a6a9c56300a20f226a7c7c50372225c3c687b49a971b3c37d4d478aca499a6a1c5630b1934fe38f87171a7719ac37d4d398d164a6a149c2930356) (ReplayFast.packedGroup 6 0x197437d534d85e24d329ffc4cf16e948f61a1923ca7fb241c1a18986a7f719b437d5329914619dc99453f989aa4fde9fb8d39076643029fbc3b721814fd610e8520a7e70fe408c47ab82de19e43d553938cda4e4a662ccc5071d4fc68558237007204629efc1a327bd4fbe198832f02f6095a9f6c45323894fae3dc84d4a6eb06ac15143c3878643323b2d3750ec94fa6100811ca7cf080408d523d8432228c887874124794f961ef84cca7c705240de53e18a7e17f2674c22919d14f7e390928527aa074a9eec1a327b70ba41bb53d98cda4f129ebc08504f14f562de9320a7a7443c35053d18ada16aa66bc5f719ad4f3e1788376a2c32bcc1c58bd49fdb054c28d9161031922767f6889d1fb54f3600d802501ad2eb619d8baca7870d4412193c2a79700f40b553c9805e4e629e3c24306aa09e29e2c7210e321bea9e1c2ed065d33f638c872706ae196435c4bab99fa2eaa9a7c3b70c72150a91ed2a723fe48f49a753c191f6150a9dfc96b0a854ef60e480d6a7770bb419851638432054c8b1910ca3630f7c8d8470782e2319c94a848925691a96363819d09c10f1610c88a310b221143c9867702e212fc945818f078a00b403a46a18d4a1c1c35053b98cee1a8a9dbc73b0a314ed607f8208992b084c28d8857017a427464a53b381420a8a9d8cbbb178208649d7c8a3275b49748d153a18432122c9d05213a29a484c8d153ab89fa07e426653a9843205bc9d053a7899e45021b3c6bf06cd217e1c4834910bd48e691c92c0a6b30d249ac53a58e7647aa9d1c4530b36184a8b2d1bd22c91bce10c86f2a6c30d5c9b051b78a0646da3d5c7ab0d3d4e868b1851aa73f0ba43dc539d82fe0cd29cdc4fd091e1442379d2390de505d60ba84bca6bb4d748f4539980a24b4c98e8074a4b30e5433e925925594e5e22c84bc98370d2419d8c1aa72b0e2c1cf53938a0a1bf29c8c69925154e3e19e934ea71b0ba486b538b85d2435c0fc83349a8b05bc6a247538ee61d4a8cdc2130702466a9a9c15326a54e263a092a784324a9a9c3c7450a3144761c0911ca70b0dbc1044e478cf20d0c3514e4382820822720cfc31c8e390420e8e42a7072e6c1a48a78a70306bc0d3847ea6ff05fc199537d8e424dee38c86fe9afb15ac6be53798716217a9bbc849229934ee39087191a7544760cb911ca6eb1f746a241c39b32427c0e1537387ea046a9b8c34b15792d7e5398b7906762d7a9b7c09f01a54db622c8c66a6d7019412b535d81ea4d72036c5651afe01b42c553698ee201d29b3c67902de42fa9b2c74104321482004c00923f14d8e19e8a7aa6c31c6439386650b3e1ae29afd2ff111d4d6610b9358a6bb0274168535b8402045a1cfd13720ca0e7a9acc74923560e7a9abd0d100e94d562fd8454a1fb1b1c87e5353832e22a29a8c44f02394d3e33c86a2a69b068c1bb534b8b9e2d129a4cbc30b9e2f1a9a3c6791a494d1607882d0a687216c43f8604a6830b3c2fe533f966e2d141bf8b34a67b392c20e8e489ca303c4110811c913b107c72847db8cf21f6c44e4ca19942056a824c1ef03f6045a740d02d2092107c740532f8442074a996cb410baa2e4a991c43d1ce54c6e01a848b0c4641e2987c623024e0b9a96ccb7d071a2b6a950c2f706ed4a0e1108116a4e3049c63c524d968a2b4c1c58b36913b227434f4ce9875e33a291ac489265d48b62a58caa953f0eb454f52098e424a0a455c541115531a62a48c689b0f1cdc6c34d4f8a9a353a8e7c21b239d43a696490e899ab087466a51f98a9645728eec2ad25b1468e0759208a29b06748ee50ef843647da85bc38d234533fe0bd8cfea1630e1c8d6507ba5da4cb26a3c2631a8d362e2f78d8a86d30e141b44ed5842247e26ccc21323e922361d4888c873f1d241cf4d8f81e642c26c1c44d2459336e289907a908f211c66d4d798b6a0a1a6b2c4e5083135768f4829e9aa315b42b787329a8b19e418c4d3d8aaa09e2694c28d1b2d348e04e80990ce910e628f925d087134260118019022a073c0684d038e4e1c8431d911283ab07e40f881d499ff09241994cf189163b5211fc565047d2436486854299bf3f6420e8fe899b3170c05485030831335e2f9854299ab0384938917099a7084c3a4923499a3038c2ef8438999f18bc3384ccd814e13b420c4cc7813a0a92661c513249932e636782e906ee07e41964ca38bbe467264ac1991929326688c92270a3506fe10981be992b084c0e04c878e824a5263cc62305c9319e3a0821903424aaa398c4a10a11081e103826d87d63422103c57f261609b40a48731040e340c42387df1ada04a46698c7d005a0c146a08189261e1dd43c581588e63081c67d83070a2a4b2c252830509aa198c65c8d5104ca321a103c2070e623264633854b0afe4c2c136803502520ef44038811023e1e3c66182ff1a46328c64a4c6799320cdc39882070a96340c423872d040607fc394857f261615640a4826d006a04a466383bd10221e3c6678c791946319a663c02f0fbe152c13682dd261d330e094862518220cfc1724c99840e330c1828c9899871cc42a5857f198600c41368129077a20443c783051a7a328e0dc815a914b4a5445d88a490cb210444e47319a063432103c305040d1b863a092a0840f211c432825d19e20994398820704061ca4638855900b60bfc85686e090cb)) (q (ReplayFast.packedGroup 6 0xed49d553fd8e4e15dc86093ef04a94fee9ec83faa7ef34ec06c90aaa7c315dc12b53df9f4a122c7544df3805e41e26dbc495288536ce31086231bbd36c66f98db11b6612146db4df39be6122c2438e089be737e42448df2a7b30f7c9f48331279321c47a25393899a13529a9c03d0936510a954d1010912122c7b44d31803234c28d8c6210ca545ce0d790d6a2bf34ec32e911299d70df467551558e8a45ca88ec5f3212250da830c17925512a8619e8aa09df70b3ca0c4ee7806a122c83c4c5b80a2013c77346398c7251525e8c051009e3bea06cd3ed01b12b2e19e90b48aeb084c60040d984560214a4780d901e21c6412e81010e4215d41109393278a047408b91b10dfe34ec26a865d25da0fcc25990c127ee3f441828f4b1b923cfc9e48f408aeb03642ba83df26fa08bc9ec85a181e217ec2fa872709aa14242d0935b099a0edc23a90c08b43142426a872f0e5a0454739915f275515d638c80d90bf617d43908119246e4f349448e730aea1684a0045758bf64df456584cf093e15d2565c72109aa142427e84751a76430206cc085291e0362350cf01055e3d7a2b6c2ab20c23c4206cc0d904424d44115871921364f142ec93df15962f4206cd43b0ada1a8422783f307be0fac13c937d045617f42de911d01b21c8438c85d90df619b417f84d50a124eac3dc84e9282a4554944820b27fa316c7208c010df32eac53f46a1845648dc08c943928761c6439086f90dfe4f642b680d9283e4f5488e80ab0e421c642ec84d50a12418c27e84c307f615fc37d863d0d4250c462d874526a51a862ec9431294e1a84a4f94a10692520c7ab46f9a7d248dc08c87210e3203cc9fd93e10df14fee390871927f617cc390872709aa14241e6949128814ff62ec94a5294d1a86a1886a1294d4f86335865d19ad4ec69f0844f28714ebe10991e4a6c749749034ceb832e33aa8d2c22d004d447639087191b2e1bec37f866d0a11316e6269425223930be1a18c0a96132eac9b18a8a94a7294c5844c018e8a52725e8cbd1189a2afc9fe8745043241ca5e8cbd10e7e146442d887f0c12174c5cd93b114fd2f465f78c37188e50ac9d74acb9596087c6008747226e41cc42a88490ba62edc5e4914d17a1300662d8bd3185e46946004acb87221d0c565821f226e42d4839885510b60d2443f860b0d26218c2e98a870d8e29f28e1c21706925262565d137216a21541a487e915122abc54b91c315954f7e9ef94a9860249e29a9d4a9293a2ef45d7935314fd52a6a4e8aeca94b527ca5294a0a94f436c88d54a5a236520ca51c349216952863a190b50692527452746a18e861a841d2549fa2365216a428af306f62c42529c34914a552762e99072a93709f490253fd989a174c5e24fd1a7fa3f42a12cabd284a2c7a0dfc199037d52663a383a4a88f38dc34c8e3aa7fb511c1a493fca7574eac26a54978e8e18229c9c7210e324e4a4a3c9471d4552569c3918ba316181aa47c5a9291d4eae9d58508a92704e40b55491a5ea1332a47c7190e4e0d5ca43511d97862c7c88e8c22a91b1d14839548b841a48aaa44c7190e4e521e33186b8a90b0e1c1be8bb4a5af0d440bf937f27764b5a9bad11526ea435aa41c38706fa29f2a40c28d05e24452a3fc6bd03321382584cb0906762982a3ec82710ad51ee1469284a8f30cec6044fd19fa2244a589d47906fe0e2c5895479965e0df46195477893e3462452c741114951d64fc8a40a8e716ec21e8412a8e313fc37c5467843a519aa37c213117a47baa36c64724b551ae8d19469a4ba146aa33c0b72329338e26381808d43338c350546580aa0902a31c16903b527e64fc89fb070a28baa30c5cf2581517e1e684cc93f30dfc1c589f8a8bb0874451545b843e1482a19c87d0dd54556397872d2866455412d545987ea184aa2bc721284234ec88953298e824ca2a2ac14508fd503e390872714570ba4a07837693d728ac4f58349068628a2515ca3f13e20cec51554538b9e2fcaa28c3d100cd513e1c59358a5f3005497c533b8c464ceaa26c1d90946074aa25c15f03a5457e263915ea7571c8439393aa859703ac1654a5394ae0cf4529544995560cf454e5447a7fa0cf447f4fd1936e0cec4c9429385d20a4a7e3c035246939167e88e4508463f1aa22c743074150e61d99438a88704ec0b5431782de0c5a2bac3fb0aea0f5aa20c44509fa13ec1e6848f09a950fe20f8ec4a87b173c8bf543b8e421c6418286faa8730ed49f0943781e61112a1ac0ef00cd4b9e552833d1579306e60d92e6a867018ca0a5431843e084c10c8a5699ff33fc952542f8b7a0a9aa16c2210196045aa15c21915794d6e0f8935aa85303bc0bd8066a83f14bca0f5427803a0054124907d00cd50960a98c40a847313c58f83851845508632e910285e7150c17991d2a7d307c49f441c38426070aa0fc5310bf94aa6397872d0e4e019c26683b725514f8629d93e0a82b1cbc390872d0e325052a0ec5bb082d506e04d809904114ef604d93bca83316f41515417814a0822a0ad0df04b55006a0090c08adb15b42bb8278a827071406b523783de48daa08c2e921ae503e0fc8330a81b00f406b940b804605aaa04c4a1091e340aa03c7370a394f9e0f893e6a1fb43f4886535181e602149a8540583321eb2a01c0ed01ad47a600e80f923d1033e01f80cea803) (ReplayFast.packedGroup 6 0x188c1725159a2b200122b6c56d21894e76345939caa7f139431c553d879a54ee22794dcaa730c1417f87b888b701442b183af0056151c113808f0b6a1ea43d187990eba116c969552faa5e108c79655378ab208daa9ac5bf09d61062a99cd69230a105221fc0a3087e1052a98c259103a017c33a552f87d6346424f8fb8a9031d546a953db89ca11fa96dc24305ad3fee7fd848b1fb11b6636c93daa35b0df48d641c1832e0e140e0527f83ae4bb40e946838a2a1a0a69dc27b24fd18ce31982f4909f34eca40483187fe1b1c0ce914d09c6213c0f18831086d11ce310812925b506a60d4847309ed54b62ab916caa573bfc794835d1e7954a611081d68217306c5664105820a078c0855527872a05bc3c2552583f20dda3c0c0e30f01548e1ff84e2a44f1a14176833489c7147c91384e2aa4310747b5551fa4ca111aa8ec25f04c61a8a9e7c6d3279d518639c9460856f02f42ea82b6aa37013ca8cc54b0505545e9fe881d0c2d462e8c5917091771d1445d5417853e0284a0b5515868e3b92a89c5e1233941463a2920322e13f2627384789d633ac42438fc89ceb414473a55118c7234e2917c131245d414680e842320a12c262cc859f0a851be658486f8a0bb153c2a5855120b94dc61a39370aa1f2b341a28c4caa1b0d14568550b8ba6175462c5509a5262f4c2ea8c5caa0f14dc29885aaaa0b14ec29a85aa9c870e6c0bb8e432a071a04198550185d60cb2a7fc72106ed53f690c81d2a9f7444c30852bf844a013c0c492bea9f30cec54442e58aca0c34130858d10de424c08f8241001a0b92a7bc043216553d6094848929e7188423654f18352051aa77c21324b541968b89065293153b689b92272231210e4258842a9d7088406581d8a9bf084c8ca41ad835a537aa6bc03729ad53a617f8376a9cf0f3422453118d1e4c42a72c1af0db20ddaa71c1f103a553862a98670a9bf06a401345f7879e17dc22451d58d9a13f236ac1af23a91b4636886d50a8553760798448a817005ca0554db8986123c2728d650a7a11e2a6cc01f02d534ae24d8d2aa9af027c01354d58eaa4b4a04ac429012a0a240cd84aca45f18941724d7b8aca013c4038d7b2126499a25fd0b9245e12faa69c6e90a9a175a0aec0eb02b91d960928123024e1d92a68c39b0d021cca6b4c0a91ad1347e00c8d1ea0cf419c12d54cda99a0b4aa67c76301ea105a318c6350c621cca07ac0f50ce9533607a82a4a99718ac3148732a993083c1c680b50381531e10d94c5871241c2a61c15f02ca44f2a60c21b06f641c2a5fc377028e1b643698478a30703ac8c141bf871606fa2cec5df0c11165e2cb859d207d1a761e6928080f71cfc9fa885910b6228443f869d0e1e182a03cc3491dc9000603d800100f152f62a888510c464512a5dc21b20e105762f3920702ba0b22a5cc62d08f13b6e76d902aa96f3dac7cf848b1d4952d67b58f95090e3a92a25c1f303f6032c997944b02ca4acaa59c505050152c639087150c2149fe05582ba8f930dec13e87470bc21f2416381e303ce49fa3e4c7c921461fac3fc836b03be46a20aec8330f95055e1038d14800b05740028156a95f079c21b54ad86fe2b62a55cb17183e0e1461d54a595b62df41c28b64a9130dfc59654418e8a1cec62754219eda38dc20f8f848f8b15343e24d4f8062353a9a0c5bd26814d4e0e89352a7871b24a1053bb8d0a4eea9bfc685278535161a18d44a3af179c8eb534d8da64d328dbc6cd236d4dae345937ea64715ec9b550618b764c8a234c3af08d133261148cc88b430d141a38ac681b31684830948901b21c9ca5294ab10e2510419754ab8b420fd48308f44a94b16841fa9061291201fc06c857727c217d49e2866b0cba150c4438f44a9130fe4a44549d87f2184a954c9d313b211644e5511f8b76104a830c7210e32418433186faa0c3418406c85a125521c8438c8727223e1bea830c7210e3203641ac90610df55206a4090c0a553016c9f0514b814e13c40d850558912396276dd055090e3b6a880c551006a122c8a58654928f4aa44a39100a7f30bdc19a50618cd6197433693f88b4316848308453023139162c48e44a6671d149999386a87703c408b53fd8aee09529eccc0f067e2af288fc66d05f652722d0c719223e1c8437f86fb0cc619b432e9441287608cc83080d90e4e4f641ef85a127624ff422782bb0ec652922d0c0f1285a1682a53c4971a312b5e5ab837d15ad52961f584d526fe21c472054a185d244529a1c7452686147aa4fcd3909a952761ac939d09a950e685a8b78a68315dc9a0542b9b923d2c1318ee0a23f510406c87bf287250ec830872702324d6ca15833110e2447aa48c4231e7d523e59b8a6506922d0aa1cd43b288250e2a2ac55527a150e683080d90e4e04649ad942b066250e2a20c7210e320bfc37d543990e23d32a15c3f3291150962118dcca83f3db420e8f84a7f746a44459496a7ef52145e14bb3977a2bc41be8bb2a7b3418408c51578aa2455a830c0d90e421c6483085eb0bde440c37f8e730cc64bb41829457110e4eae79f8f4d083a3d0a830c0d90e4e34ec9fb80c901864f14336866322da4f449d590ad060a0bfc9a293b127f6043c08a872727b2418426a54018252121c60853ab8e324fdc39086ff01b234ec9e286630cda19740658727060a0bfc9ec93fd076e)))) (q (q (q (ReplayFast.packedGroup 6 0xed41db88e101a239a428f850d10ae1b5484e92c3132d43ce218897507660ed493b88e12067113ca1b48b387620ecc1da902f200210748194431a256487449389b92b1626cc21888b3132e1afc2e7955c916710c490e912b1372562c4d99575134e249c1da83b70daa22cc4d84431886244ac90e89b9124e03c41c2838d132e257c8e4828d05a21c841ba82e9045643caac5d21d086244ac4dc89272b160e141c689972312257aac5d12b086248744938213234209ec4dc83b5076e51bc4cb86d5231226c44af86bd2375562604283faa43b44ac4939575134e10c401283b100360ed4109921d12be035c6fe84531366560e2ef8c00a43b55d44d3912b124e10c496d8997032e084c1d883b52b1248746fe89b30156177c3a290b91062215c4d8909d0f6e13fcac189acab1355d44d3912b124e10c496d8997032e084c07880210a760ecc1da83b708a626cc2ef87452172215c84e883113621edc36684ff09fa26b40f780d905ae08ac12c8d39135e5624a1d8069120e05c47f65589842602acac1d22b120d4b6e06c91c8a25710c4110912b019650ec1fa91bea25710c4078912b2b0617c496d913aa25710c4ac1912b27da43caac1c95f2aea269c4d995830ba60ed48db89b107fe3e1aac1d575134e26cc4af83b5076e26e42e88f5f1f0e0e0c4cb86d507fe26c2863d42d07ea431aa34c21524494c0e48786d512014b060d9850ca22301c46d050098ba24b02735c8d91a72239a6b9c7410e8a277a4dbc9090b3a2442412c9211a7224b23dbc3b5076e35ca384c5df291910c64709575134e150429a83b107660ed41db821d2b1e39ac4d886d5132e1c243db89b90e761afc28f8857213a21f44128431222226dc96189270a0226b433886470dd6107480452c3816e0702888d5830b464444ac1482591c208743db89b90e76147c42a83b7076a39ac4d886d5132e560c9618825136e168c888c74f22a520961d983b70cf219dc4c38d39135d1ede41495828e13238410e9575134e038c3db870928d210da3dbc8e12aea269cac780e3043a1edc73589b12b06147c42a88571056427421b870f104a26e4414c74d105120961db83b50daa265c0e089270a02356c4d6871522a615fc2d19111136d1edeaba89a711c2038c10e958f0f6e39ac4d883b1076a0edc05b8927236e14046ad89b9135a1aec39d851f10ae21f441284231ec920961da83b7084a1bac24290448f6f20943db882b10b64c0c21b4e6baaea269c1ff88e1043a560c1da95892b22147c42a885b2b1641fc4af80b91cd6561472555918e6a1d048a985a3136d562eaba89a7109245344cb828d05755626470821d2b06009400d80d301a25624414d58b1051563eaba89a7004a006c1da890b01a24c644d8958d87fe3e0aac5c3f322a55626aba89a70e6a1c5428f947b10aa4ddc4cb558782d212c2ac2c2b1255d560eaba83b1076a560622a9230aaff0e14960517b843a45eaabed07f10b645c2abdc0b7210555d62fd9574aaf3265c35e95778daa26c2abac3b3076a03f4225557383f207c40eb557188a6168c1fd556f87660ed42f7844a91ab259c46a895d12ca087464c537b8bde110a98cc1a524a5082e1d883b51256082c7344fe98e42112a485c3b1076a39a2105c20b034a27240d1899b03f6064c1d883b5135a242c47280cb12c60dec4e3ccdf1ff1242e3a4821f0d8e242ca9189ba92170ecc1da844b0bf617bc4bc808113951f6e95791df2409082e4858fe9138e266c9c690d7131626b410582810e9218f433189cd0fb64c624e3c9ad0e92494c4e486c7033a0e4c4858fe9043255c44e3851d10aa21243b091c126f655baab8c3b3076e05bc0b8956a938f1b1c0ce839304320ecc1db871f0e42147442a8849238255bc3b0816d02e213344e3556f87660ed406d844b07fe26ea7f4c9cf1fd2266c4d6956d86fe446a1f6c0fd07d93fa67f489aca6330b6c1748d4513153fa648590b50417082c92989c90a7e0ecc1da833706920cec1a289cd1316252c34093dd05d20cbc39083732a06090c10093210896032c31b89bb08aa40ea105d06f121626b4105899b216a0cdc1a4833b139a262c7ecc2e92a05082e1d883b50416393c7ec841f1fd11eae4008f0527e9082e0ec89ad0e92076c485820b02920ecc1db837f139e0a0431e8663139a0d243d593192ad7262c69c89c68b2714bc29c859329f5450e340832f22864fbaab4c19f02be075aab3c5cf29191f8610c94070fc23512ab2c34b068e2b02ab1cb2f0696298aa36c37f28d913be39984ef0c6318c423f556188a2184aaafc37f25815576109917e887303ac2f38438a76b506c9da554f8be2553aaadcb7b16da0dfc5ca548996ee2d948a68b70a70b0c9c9c25423a4320884104811b018241f2928cb3715a64e545a24b11a8464944588838b186149461be948885a74944a0e876305a51986316847e8caf195c3308542aab349443b1555785460a7c2e08376aaab1394286555381e603b420b55518c460b9aaa7c74d0c2d553669180d6aa970314a05554985724c82aa3c1b5024a056aaa2c7170e4e185a672c35d19ca0a2221ad3230efe46143dc9140878703c416b40e981e617bc22883dc81cf0ffc0cc9099017a137c38686c10d8a109c0de842b08ca10dc21a854f006a039c07483c2a2d3114c3a785a322d1550e3a69152aa83) (ReplayFast.packedGroup 6 0x4b4a18913710b2215c43088a110fa200c371893313b60e2c74746e3933223d437183490d3d26661c593791d1e0d24487496787660edc4b88d3912f5217e31e86bb29aa217ca5488f490bf18f435d94d50e76086428e8859114252a442f496187660edc4a68d39127d217e49986e30d3e20961a4812c8dc70ecc1db86770cf22092254c4a90c7a1284371896110be44dc096485fa6321cec42b886110fa200c4b38219025a0e2442f8e8f13b5259e98c890f0d7a53ac37746e3a632052439d81db221602ac4b3890f119e1af410e925b0a3a215c42d887d20fe1bac37181d703e604b4877837f11fa47c448049678e76086428e88611006216c83f885710fa2164450814903b602ac885931912ce075c4cc81f3025a276c4768e8f21de0dfc4c091f11345259e39d82190a3a215c43e93190346259c90e49998432076c055910b2ae61cec1d983b703ae07cc0968349288a229434f837f0ce613344ce88e723e243bc4bd496784320ec41da8cdf0dc7068c98c86e32256267a371c1930e761b8c0d181fb0b9e548c4b3912b1341259eab7912b1331258698c81490e76150429a80250a7e14ec00d83b32782259c10c86bd0a3a215c43e81db0dd6173c06989691b1e08844b081d707fe064c27144a9894212a2a77c9d11a72263aa19d43310ad53ae1c4812c895312a475254d5a9de496c10c88f4a9530e2c096546b886223f2a32c8bb11114eb666a88e6935b18944d6537b81e6112a90ec6eb0d7e1af44cf51d58e8e182a8bfc5df268544ae1bf812ca1e71784a46508f81b6111281cc0b719a940ce2f089c0a02f27148d189dc9e4b0ffc83a4e8f8d7a1cf43774e6f83fe1cca4dcc3371362221a4d9c33705b608e4186893f13631a0419749afa12620ea4d6c131134f0d74173908f113d265e0d18372930f10c44bf4975872a0e441a6495f8026208c205484b90962542493c0d9234d241e135825891c30ba4197832d0e3e5492463d4d5100d22b62f085df138655d44c0484b8b9e256241dc56b28c920b618381da8fb71c7c37d477d8afe1842153c21d0e92148442d907f054d1c164ca8d3913ad0a9e10e83b30762169c1fd8069100a192c153954f154e25da153caa7138904b6153812d08730ecc1da9032825b04b44dc843112ea0e5c1db89a701d610e44d88cdb08de249c0c982130a3621543b08705135e05c4483470587660edc69c89868873269c153812d137210c44ba80250a7e0ffc8d19213105a20ac4cb884b10aa1c14493921103460a8ca758505135a10e4229938713651c1684c8705221910e61d883b520160edc81c84d7025a26e42418485090e142482094a91d910a9e21c80ab054e26cc470843119aa25d221cc2a713662384218897512163354470812d13720edc3be89b119b610e23bec8e10efa135c2188975054e26cc470917110aa428c85e827b025a26e428480812422265a3bec12d1372141421cc0b7124d0a9e153843888df0ed41db91d4854f238410e846f086225d43be82a728d626c2153c431004a14fc1da83b70daa0a9a3bec8e1043a10c44ba83b5076e257c05c91f70fb61df413e882b132e468cabb446f91c2009400d846f01a11c96336828088df0ed409689b9236e26c42188975043a51ac21cc4b5134d04be10e8106825b1cec8798927086225d4097873b086225d421c88e101c2087428f885b20fe04b40558106887311bc096c439025a1b7421880250a7e0ed41db85070baa1b54153895e887304b48798927086225d41da84390a0226c42e789b30e4a238407489a7275a4eda392d0f3124e10e428089b1086225d439d821d0a3e215441591a3134e04b42e789b3096b17bc1da83b3225510e639d90f3124e10c44ba812fa632242c4d880ab08de238410e8cd50a3e26cc42a882b087204ba237c12d21e6249c06585d512bd04b6ac589b321e6249c2188975025a4c644d8812f08de4eda097c3b50c9640ec4d3412dab1626cc36e843112ea04b426b8507025e12d4055864b134e468c1ff882d104e10aa325c3b3076a4dea25ad3b72b1626cc8798927086225d442a882b2346269cab781fb03e65132097c12d2b1626cc097958b13661cec2188975043a147c237c855105610e68d1844d134d04b639d90f3124e48741da83b713621b542808997135a04b421c851f22fe215c1c1882710fa257c37586470c8611bc05581d1085a3b9c2428ed288df10c4012853f054f0a9c15d4439ab1626cc10e812f88a62382096d0f3124e26c428089ad076a0edc6ad8721243a10c44ba88c70766110c4d38725025a0864483412d81d6179c39d8397074e0ec41db851f0872215442b882b10c621f421b85690dd6100430e864b0f4620ec0969017083e39ba096c4b508de04b409787608e4b10c44ba90f3124e0ed41db8d5b0e420ecc22189a701d6179c28089ad0e4a1b544cb80250a7e0a9c0d285130e7648741cb80210156073c0e888ad019623849da821d02da147c8bf885510ae1d844138363085a3c942438e8e915b265c218873b12ea257c1c188acab1710c44ba85e1266555e610e948c930f261c0b78906a43b0ed41db86bf2af144ae2268442a1e70ecc895921d21e6363c4d9521d84261cec2188975076a0edc4d3851f10aa215c415909d10fa468c90389b10daa265c0e084212afd44ae109873b03661b7401283b10036)) (q (ReplayFast.packedGroup 6 0x1d14456821d0a36216c83f8465130255d44e186c5a4be1b0621092ae88cb46742e68745043a146c42d907f07620ecc1da8cd501c247cc21184210212497c7ff8d5308c720846a14445874e08743fb926081cf02ec2a085350ce2277c05d89cd07620edc4f185cf20a6409c242905a8177039c2a085350a7e14ec05d93bf025a1d24a2d886110063b9411588868177039c4898219025a1d24a2d90f901ce02ec1c388c712650f160968fd12169039e267874101ce02ec3db84830a8214d429f83b10a760ecc48689d1078a274c222846307f615fca82825d26ca215c41386c1137a177c1ff925f07620ed41d983fb0afe1b044de83ff201637f44598df10156014423285cd05051b061d983b52aea50dc4bd951311cd118e4e987b713a24d9442a88611056212440184630a0a24b43609575087225ec81c88e68d83274c4de8455234645344bd899d08624b6c858896488cb10ac1ff84651379118e4e983b1076a39a4055846308cb55d421c93ad12f5118e1da958d137911161fa83f900d2039c1e289d30a7e14ec29a8541121a086405d87b713a20ecc1da936523fe216c83f8463132650dc22288e701b60422231d36510aa20ac81d83ff236a128481e81e9272241021e2c53f0a76039c29a8541121a086405d87b713a2232c3a08483074e0ec41d983b5078a0fd432589bd20760ffc28e8505205e402c42a892d07f2128c4249099207a3b2436286c10a9647e42b19174878b14fc29d80e70a6a1504486821901761edc4e88741078a141428e892d10b221540cc88a11056118c229844d11ce26f407183ff2a461c3421b446384321d041d883b30c960fec4de857f0b4e548c72389610e160d2c35143c58f6e274424183b5078a192c81d89bc878b0ec41d983b5089a0fcc4de83ff2062403c6ff87ab208d063e1c38c9482970ecc1da937a81cf02ec3db83b3076a267c0a5890f11ea063c41588490426054442b909d104e0f1406c80e726f62422073c8c50a8214d429f83a70a76039c8a691a3278224048e488fc878b23d446780b7119e1edc48788f502a22184401885b20fe084c2a085350a7e14ec37083c5278204b4a8a8952878b47dc1c3946a831f21540a8c7412219052e4cf80bb0f6e0544497820d02962154451414b81761edc4cf8151125e210495586dd090620943a0820d02e24ad44529329029653cc2a48837111e46c20a8c0bb02e219dc36e848307620ecc3a0821902a2040466f818f104a0644451885910aa218442288a12146200c95592bb0d3e1a8c23180510afe152440b83fb0ca6114c44b8777078a1624a8e8ee52306261a0c7c069010a221c94b4151933e02ec10c81711146054442c87dd10aa23440c784650ec2038c07089292aea247a232c193033a248c86b938d05b63514490418f87220e5c218891e82a308644518859108a4aac23284630e8205c40a89405072204b20a8c2191146216442292bb0dba120c73588c3104a014c10c817109060e9c0c788a5265205442a4881726be194a735c2191146216442292bb00a61b740718825114a4ca440bc549102e214a3dbc4ff0f6d267e05d88c78a0a0ec41db866d2b0d22c611080cb287520ce1f98614831f08640c7879310b2228a371c3b3076e19dc37147f7843a41423d5c8c7111912a610c940686331cec3d594c683bf20cc3fb83ff295e46ca0dfc3b5076e4c0a05dc3b1076a0edc254899f03be06cc18c80bb0daa14342588149037e276ca27812c81770c644cf81df0e76084c28e885710fa427442a87e90366120c096838b272a4d644d186bf03820da489194d5116202ec96e49d585d20c224ccc3852241264e1d983b7131234e44de471187660edc73541bf8e76084c28e8857213a06fc0964319933e077c254873b0426147442b909d03660ec41da83b70632233c96180b712021b54487850d03324f8c2584319863210e448443198e76084c28e885710fa427442a884910561fa41da83b71e4a243c36a8901070a07048f7957f28c209ec2108911240e468447e41df933e1cec25485410a6a14fc1d8853b076e0c6448988f502d212c4280890f0d7a1c4448483ff0a324ae442a8801105621248d1914d236623f448081e703be10c48da89111326233c8c493c1071246ea4c9c4310e76146442b882720ee545447d8953845623da388c9130a8214d429f853b07660ed4aba88fd072e133c21c890d119e19dc10e851d10aa218c2ec85e1088611344884319933e12a41d883b7133224cc0b484b10a02276c18c84cf13a90c6610c873b0a3a215441588590f261af40b883190e1e1c4433e899312a6270ca9183ff295d254e10c95750872260447680e10ec206744d182e906120cdc1a88953252d0c6639d851d10b2211435e885507660ed425e84630632270caba8981072e218c2ec88ad088611344ef43198e761474430880310aa212441588590fba1af42a085350a7e14eca9191a307fe45340f381931302268c8da843113be3a3c22988ed298e4efc44d82db05d2264c7e883189d1f0ec41da90411d923b9c8054cdf8f2621649b24999933e086439d8998990f19e46a295510d3d267e48a89e304321d044ccc51d10c2200c03c812c895318f4254891513c608643a0851d10b22284412885f8e820ecc1db869f190e1b8e33c8704895312a4250873b0c7a0ed41db885f09ea) (ReplayFast.packedGroup 6 0x262c89b833d1b01078606c8614823702ec040899b01ce1cdc1db83b50daa272436e83b10a0e39a410580ab033252a4a6f408183c20a9c05d821101ce020439b85410a6a046c33887070c8a18fc40b87b71256232435f8393074e0ecc1da83b70b921ba420e8423276e21541058fe71fbe392c424886303a247042b38eb524da14b240bc11b0176150429a867104220204073873703c21c1c49583b10f6e173c2ea86e91396258c105906d0a0e392427a80cb1faa1c54472812d239e0fcc8a989788f6f04b43d5d55f22fa44da383c707076244ac7ee47078d7e0ed4371912b1fdd1b8e20e9433276d0786073808103c204b2370ce811cda40542108e608887205c819897683c31afc10f946c8103046c1d983b7010234e44eb80e70176273c22181e113b9110e08d80bb139e084449a83b3076e020469c89d70dc2039c37183930f6e27143a0851910b2215445088630bce260c2188915043e1d041a487068103046c10889350dc2039c371839307660ed43a0882513ba1eac42a88630bb220a44e2814b0886113404048298f564ddc42a482581ce1d0408d8995042224d437086e30176273c4668393074e1edc4e2851910b2215443088a110c6200c2f385df0bc617944c18431067a4e3c42f86490c821ea43ad95150b151ede08d8211126a039c3a083b5076e356c39086e10dc60e4c1d995750886260c28c885510c611342f089e08f57228c10c89148dc30ed41db86bb0d8e356c4ee42118dc20e140738737032e084c8ca80ab04211b8608d87ab0726039c37189dd0e82054487e88550bb221248a689c502961b823d5c1b3023602ec28884f524a61c7c1d981f9076e13343a9c0bb09a91b86012801b03660344108c0bb023606cc288890a8237084408d83b719b6039c3a0851910c2200c096807911e911963a98076842304b41be8211023611bc0c9906d23c5116e10b9498854f039c05d83b3076e116a08dc0e702361d3423287410dc223a410e82a70a42215442d8861105641fc401812d2a2a253c2d3844d22a626fc4be920721de10843d542a78dc21b74073812d0e8223a49fa886110060a9ca8a894e8dc3039c3a086e1025a44dc42c88a108a64fb4309894f0afe0d1c351477da7ea215443090a310065304218949b12f91c461bd911a88cb046c232812c8d830874a2e80b92451119689b88551092453425a86c70e9a0e4c07380bb137607844c986790e8244dc42c88551142218c9c785d90ef905d622c817488b719dc33c956a83c70ec41d9958882371194040c0e701760ecc1db81e3023655d404089cb13b225fc47581e1033a038410e89d328ba34e443089912a4e2442040c1e3023655d46b9845b033a1b1caba8d730726039c05d83b3076a14644308f05010221a42ec85e1089625e446b80db03c208744b3952711f9020633b867912ce0204388445b8726039c05d83b107660ed41db89c912fa1b84474851901c2544c2f0821d19aa215442d948d2146218c83f842108460b1c36181091ffe116c80641e39ae60ec4217845503c610c43db85df106225f4474821d24be3354a4680ab212d078e6b981e3106227644748519043e497c42d948d20fe1b023dbc9d9242625fa232c439023611943db88178bbe179c4bf47b79ae60e4c073883113b225f49c388551e0a428c3708869025a446c1b292048dc30ecc1db86770cf253ba232c4310872046c6b980e703c620c428c8861100601e448741e38e1a177c4ec821f033a548a08dcd730726039c05d89bb138226fc0f086c71326146433c8f0510d217844bb8acb0861039e1da846502361b844ef938710aa215c424887d01ce268c40b94610f6d039e37080bb076a0edc36a81e30a0e039a0f1c3b7076a1b544ed86e113be4e1c42a882b115a046c23292111042270c1ff91a3236a26040f1828d180225aa410c0d90295205e37089df270e2154424811b08ca0ed489587b793c646dc4ed914d0872270a370c11b076a0edc37089db0daa336c4d189e30e764edc42b887d0f6e557c09647b788ca114c08d83b70dc2276c66d89e30a8214d429f83b10a760ed42ea8dfd01964efa370c3b308ca363c4e1811b044202ec26b86e10a0e04b489b88551056468c4c080f108a6553c1fc811c8dc30ecc2328d8f13860ed4370411b88ca02ec1d983b50f6e14244ed811b1b1e270c370c4532075046e49987b713b60664370811b042611942a085350a7e14ec4ef8d732172537c42a88611056200c06c814b025a44144e190b123464efc8e489808f6f0ed41db86d513461b84499821321ee4792370c933017627341da83b7025a1b8428486d5134644c448946e18156242a08dc9330426119405d83b3076a0edc4f1851123ea039c42a88571b1e212484e89c31e4a276c36a9253134607bc0fd81c10156114c08d446591da1b8423287ab11da1edc4c0821d0a36216c83f90ef02591edeaba89c311da1b84232821d0a36216c83f92af0f570ec41da8f6f083e3e1a370c21d0a36216c83f80b923ee2604aba92af1385119647686e108ca2602370c21d0a36216c83f83b1076a0384083842308423d92232c53f0a6a150429d93bf11da11944ef86e1105255d44e188ed0176087428d8855109200941d8801b076a13d428389db1cd24534068947b134513d61da83b709fa358c27a46e18be21c54419915288cb))) (q (q (ReplayFast.packedGroup 6 0x54c0a688da82a7006c10a814d12e61fdc87d89a107121d3ca4389a4829b0dec87d40e98036039c26984d10042009429f82a5066e0edcaba843124860cec10b88d9130a256c4c4898d131644c43a48319193224844ca8cdb0ef9039e00d84d309a2039c01080250a7e0a941db894111a624ec4a6894b01d210c489694ed0632245c4a78cdb12b103a64a0801b07620edc89c893d04fa3b747858f03136612142438efd1e260c0474340e7868a04b2040c80523be2212010c3b5076e1b54096833b068a039c040893f131e008446c80e912e20edc1da86d5131e085c1c8835b0036134c4c5913710b2215488d884521462124268898d02e211643b084bd0976064c385870f09ba2214163883b04f61ebc865908d132a0e2444f40e9803655d44c480e91322052e3a785a522a503a646c87470bbe0ffc92f4021825a0cec04083b7076a1b544c780e913120cdc1a2835b01ce00840a989910bbe085c85c885510560ffc21b4021927e006c010853b04b625c40a589910b4a4f5a0a5c0e91312085c3a385e720e642e442a8861214620ac4019183240a475c90391a910760ab40f5889e81d30ed4074814b1322176406c89950b9e4cca040c337025a0d140a6808084170e2c88d414d80360ba44d882430299020600d833705d23f640fc835b0102226c89d41bfa0fe06fa0f1cf0522e106fe42d93f4829b3f640fc80250a7e0dcc11582a281cf04b41a2821706760cdc00d80e72aea053407189891292090c17489b0829b04b419d8217068a039caba814d127e262446c81531322177c1158c0112b5054e8b4801a829b04b419d8217068a039caba833700361a0417494111362090c867895911a61cf48b483b3076e34e400d82e91362090c4a683b50daa253c340941112b225442ef86bd03d2079c00d84d31296138c22c84330ed612ea073c3370036039c3408153282205320a9c0db07660ed407080e3037e25da0a6c01b01ce1a041db81e701b60ed436a833702a60534ab7820b042203ac4a485a508a6078a108c01b0e9e25f449e89670b4a44dc35c88550cce21248c789788417235c07588e2837f503c2254153930623bc07581bf13890536073833702a605344bf80eb138206fea07814a82a7006c34080db07660ed446b80eb11c63fa4515414d83ce0edc1da86d5023625f489b8855109246cc89b885b10fe0ffc2e78977292e17640a5411b8bc2559a073c3b512e2038407588d9131203a40a589910bb203643a490730b9e265205dc6810665020689c894105d226e200dc01b0236020405d83b5076e3e041da84851f11020600d808101770ec41da8f648103006c1da83b71f02046c00d8487060e0ed474f401b8236020407383b5076e053436a87410a32215c84e80bb19b611bc49181930426006c20f922b1201006e1db83b50daa020466d89230d9a039c3a0851910b220fc00d811b220618f42468153120102ee0738081076e0ed40a686d50e82006c08d80bb0a8214d41d8867109ea269435d87150e42191c371901d07e618420c7c6cf2205053600d8081096a053448483ff037d0536073801b096a046c0a6818f07fe4db44c9418f81760ecc1db949f131d053607383430cf2006c2ff811b01020ec41d983b70e8214648ff92a7275221640a687dd1142321c723869f2a3a1f442a4848909161d6c5cb90028037020407380bb07660ed41db820b13421b544ec8d73031e4aa469c8991072a19e428c885510c2006c26c84db07fe218c4e085d90296112c47580db12220874a93401b81ce046c1058d73076e0ed404089a10daa02ec0c792a90a32216445082110fba0ecc69c899100360ec417d900e831f082c1d983b7031e274c69c89911ae6006c08d83b50102268436a80e701760ec428c88590fba2284108901f05f7141c93c82db1a8a2442108c3b3076e34e44c88679122205bc1a193a10d3d063e10580e718ce244200dc20b076e0ed404089a10daa276449881990236039c05d80250762006c3a0910d0a1221544158849031e25fc8d189c1087203444758211016e396c24388a8831f0edc1da86d513b255d421889c11e4a40ec0c789e108aa03648e4896884230ec41da83b72086407c20f8e768417084404080e7088a04b4565820a8423046c07380bb07620ed41db86d504220e9c31f8645078a142493c812d05f60c0419e8f3f1e86107475846458c7e0e9c1db83b50daa046c07380bb0762251c2849279025a0be419e8f4f1e8e121479f463f874e0edc1da86d50176141a108c4450421159e7cf8f95090a3daa222c4b30ea50f161d883b5076e3da47c0841d1f2d08461db83b50daa02ec10886cf078a4f7428483a787620ed4153cf9d2a423e0a108c11b01ce02ec2a0853507660edc33887050c8e173c7d2420b87660edc4ce8d391309054638f86fc823702ec040899b0236273c10589cb01ce1cfc153892b076e0ed436a89c91192054442a882b042225e48d18445137610e44724211817602044cd811b139e082c4e580e70e7e0a9c1db83b50daa142410889c92aea47ec4dd903b01b21152153c2a7025a25e4aba921b1376258c10f9582854f146442a882b076e0ed436a89c91192468c22289bb10422392108d3cd1215082e05d80811336046c4e786cf076e0ed436a874d025a440c37f863d0a12039c3a180bb0102266c36782a727ba) (ReplayFast.packedGroup 6 0xd40178c6a924332d40168c7c920f15cc483491f806a456248ec5150a2634b46ce8d84922f134c1ac4915868e4c5a489c6af21c9244630d86210c464384699490f90b641fc097490d809e1f7a485c171256d242602780510fbd240600a8c9687d303cc22783e9089123fe3a6861491fb364c52a837f14ad23ee121937f045a08bc33f87cf11791bc639c838d0ba21bc247bc37f073d23d600b90a091df00dc91d48ed8cca19642a148eb8e9a210c30a48e98c46153437485b50ca6223c214811f19c9118e969826508c511ce0c4847291cf04a4243846a91cb02d493948e38e72173c96248db8e8a182a46cd09d2991235e3a2910c8db306bc36c48d58152170c15144f5a7ba0ba43d784f491a70ff4468c0fd0bf6547a07dc0fb004d233e063932e919b0a5469f8542919703340628178919332fc1e4446d825211b2463c5730ae2019c01348c58d9a1bea165c5e70595230e04d9412903339cc36a41df8bbe077a2c8c7390b9e498a2c7c7270e321ae2291c5910a46163a222c8191af9008622280208037006ca1146578036195a2c9c01b0b2522f600d92549167006c58448ad8036535a368c01b0da122ae00d94fa835b006c0d648a5803653f2451c01b2149227e00d9218910f006ca2545978036165a432c01b2985218e00d91d890bf006c8af484f80364b5a425c01b2349210e00d945680fb006c03e48418036509a41fc01b19fd0bce00d82f29067006c66b483180365022414c01b1a05209600d92469043006c959481780364a923e8c01b1cc91f3e00d90c08f93006c8e947c78036444a014c01b00511ede00d87ce8f63006c81f47af803641f20bcc01b02f1009e00d80268a87006c2a140f58ec654cc88f80f48f571f1c84a477d824e188c664476b83fa39ba306c2130c191d4e39c921e8437086c1d2446f8e7a11ba221c38308851c1e2f091d48e0b097c6bd46ff8d9a51c237ec21f20c91bce10c851a8ddf0d4c7ec46e38c6a3f2233fc1772a01192e3a494408c8b006c89e463f872a4d9a306c73b2471178e1068fec8b6f1cec3794541a23a537229fc20d0c1914ee1138a9e8a6b1a1445544f781f6514227ac71f066913760b8924a81cf1d1407344db890611fa26ccf3106ba3c2225ac73d298d12360cb946688df0dfca5d444590864462221c739201110e610688bd06d1100600d884e85c755649a2418b8c4615ac2a8802f0752013c112830d10761ecc3d885b70a4a1ddc3ea87a926624c4c03a8c7905c6178c20080e3031606140cd883488630ddc1b983c58b824c821dbc21f0bbe04b21dad3b910ca4aea1d9c6a70d5a1cca1d8c1d1074f027c8e643198cfe15f217dc1f303f6075a108cdb31bce1894704417589fa13dc366851082a738bc7b284231f0d04b63a3912681d315441de40e7843a42ea00dc12d003642d2010c67d02e9006e00d802101d210e4484808502a624442ef812d043e150429a853f0a763004108401b81d20084467821d01ce006c488874522e2216c83f887f045623ec3fb88fd2aea10c448489b72b0a43ea00dc02100360ecc1d885a907f608742a085350a7e14ec226890901c6146c42d907f020e02e4108c22b2781039e01088cf043a01a41fa80e71222192c48480e322f2146a073c21d07660ed43a2917110b6039c83f8909211e0422074c0e90042006c1d883b30422168c47b88cf21d608741fd844d1212146c42d907f01c60ec41da8107021202ac163c2652841084601088f7119e24448b8821d0e8a216c8f9887f11fa55d448480e70bbe4922074c02101d223dc47f8339025903a6096801b0d02008419b843901d245a42d1913903d6238448a956d120103a600d868100420cdc2a085350a7e14ec47b890912221d2410f85df217243ec42a885b214621fc305857f04c207ac8c1891511fa0dfc1c489012782503c8e440258e9e169435c4021804a006c269821101d20084096833b130a55b44ca40e9843200841db812d067626144c6898b193244c44c78cdb1241009600d84d300420edc18580250b5203a40968217068a25844a0894b193244c44a78cdb122d03a6012801b0b520bec096402580361a0401280e902a6134c1088021066e07ac163812d05f64f1c18c86b90e2a13d4012843901d2054c2218217217221544159567202e260a18cc025087203a40a9801b066e1a040f5812d05f64f1c22193b10042084426982c70632006c356868103d60e6c115814d0472055c39986bb0b9e26944b787c913050c6610b948c85f71d241a2802501d2054c010884b12821eac4ac42c7803626844e989cb13c208648fa8c990e761afc42b89d910fa13d438a86b90c7a44ac377415380360ec41d9957081d300940108337003604b41a2808502a6250434083f9003607ac074421189a2006a0f5c74b290d054e19d8345127d05362d48278804b0094010812d068a04b400d84d309a20edc1158941129a252c89894ed122e253c66d80e9aada2562073c0e324d100960108337004a14fc15280e721d603a4218924306762614388895a81d304b40738021066e0cec10b801b21d616a487884d301d2054c0a6898482a7006c340815281d3006c1d883b712b6258c4d882ff05fa251a073c021066e006c1db84d109a6039c2d4827901d241ac340812d042e054c4ae8963226243ec46a891d06fe336c4b74153842e)) (q (ReplayFast.packedGroup 6 0x307225bc23904fe055c3d784b692b3198c4a9c74b0df5254614d81ff845e07fa4a7c259113e1ebc0ab494d83e6075a4a5c71f0e2a1ae24a4c1cf0392055a4a0c94107120e1c594471b822a1c6a4a0cc45071a2c6249fc4c3228120668c28454883702742e190c91032106a49dc5c1076524d696c838707122b9238dc03d0e36230c3ef493399b224c62258454925f096c25b81a3251124b611f825a8977145406944b99872302c1a18ab483cb216442a8845109212e425d870b03ca13822f3c5e724bd24a648983329243029c0ab491d81b20822489c7170e4e1852488c13d0301042e60d92e70215243661c833b182924261d583af1ee923be2d687a891cf0dfc57548918da213ea42ec1ab10a3069c0134847a6c6366241fcd970c711f7e031805f02ad1f460fd90a71f9a17cc224449b893639fa3dbc62111cd1e4675c8ded04ca3f943d687710ef21d54408887725a612cc3c8856323f24c4486147919fb61e441f88dec8f231e443c4877307de0f6c7fe8fe50f5b09946654791805a0624023855b22da120c248815902523fd23bbc54921150dbe1b781568ecb4dac23e4039807254da399c55122b91ca6245885110ba03a2052c0a502ad1c8e1a8883e89f3105c20a85bf09f11c6e08a831a807700ec91d4701807623ba1d9c03b07651aa601d93b489df00ec2774631807618c234dc03b2709006e01d801a8ca300ec35446338076505a2c5c03b0c65145e01d8e428a2b00eca0d45138076532a25bc03b20cd129e01d94d088d700ec6a8443380764a1a18dc03b0fa104fe01d813e84e300ec86e41dd8076077211fc03b21bd089601d90e8805300ec014420980761eda101c03b0e0107de01d873282af00ec10440e58a9208943284053894e346201dc20301ca34441fa80530d1e134c01d8d8919ba43b49728d8d047e32f201dc0530d1e03941fc8d1500760fd410181f71b1a0c6c0ab8d4904c2430c43a930b101e121c8fc41f780a61a3c07283f904061884773930a80a7080c07283f91a2a152c1f383f51aee31940348d110a2a4c9465e803503ee135424184a1091e0ef46c68d89100e2044406862102521d5441b878f10da11aca79815b18d246c425b8199041a06443c888490ec241d4029843310a509b602d8271237108fe4888ee6840f104c6fe41f79a2250046c48cdd25ca36343968d2e832b189417340e581ca06542478d1081cb07dc1038d4d1a22144c07281f7040e35540ca84830c42127c6a0855109462484074880d10da194c36e893f195d081e13685171a22065424f823f040e120c072858b1a2a4c2c132890d14ea1de434c8811111a35d22c5c3f301ca06542418d11093e123c25185170b151a564f8834713d9162e65e8d8d1b12455c6b54517832a3444251823f031232a211fc0e5191e08fc68a8c930d32039464781950906344424f848f124232143108932847f0fcc6414207840e09ac11f8c6d01ca323c12e81950906344424f848f09460f944908c7d190a31ac63f81290c4215440748c1112523b9a11fc1951a224ce411f81950906344424f848f1a1a33ec09484ab8aa232aa136c4d3032908fe0728d1c840f065424180e51a223454985823f0d32127c2478206847f4c2c072872903ee1c6c35c822b032a34446388189157e2a2c11f8d61070e0e24530850515a108fe0fb930b18e206240168d1504ba152486992170fbd08963b48890840f323c6ba8d95025248b20cac0e50e361c8c37d893481cb03944898d1481cb344425081f70afe4c2c11f8d1101ca12ac6a040e583ee15fc985823f04da344466e80e51a3235b2072c20704c615fc9858189121200b403b87712126351c18680e50a8e0bfc69b40e582520ebc0c4820704c624240168225007601dc3b887750ef2424c256878b0fca21dc6a38d7f01ca05544ba858d061e065434d87ac84db07dc2bf930b047e24b4688423f840e00ec6888cdd0a2a00d42a5892f047e31dc6428261090e24c426a423f806a00ec28a890904c6135434790c310ea1ddc4078077111a06242438d4c83ef07dc12e82752616099c42382031a2a152c01a83a9044a00ec19b8d1118e23184484831b1a3a122c0748283100e20444068809212620dc3c7877910da1d6c11f8d4700ee16342c585e101c219e40c381830d1e1a543b290e5095a056c24781951a1a42fc8d886bd29e5080e1368cfa83ff4f3c2a141f7860a080c0ff83031a2207dc24f848f127635d2101c1ff04064c2c68a83031a221c8c38d907b060a24846b88d590df635d42a386e91a22144c28685070366123c91a8d6c83ff080c9858d151a221c8c38d85130a2e00d40ff83050df624d4241848f215214340d9891d02b61e2c406888d19121074640491d824e04a448e841d1b2124fe09488110f1e4b040ad4935a63e34420ffc93506060c140fbcd110e461c6c0fb81ff0a26317a49ec6211b3d24d61818d11094224d2101c6b705ee1554101493b9ab232d464e8d711a9e35b2396c551228d080e39682030e361ca41ac83f3066a185488449359a22144c0fb81ff03a61c6c3919304926731f483c8c8e8013002441d49318d1e48fc1de492f89423442496c4ab18f90c6e68884a10635244e4898d109257128428347058e0a2232489c4a112252436132802d00ee332c4864929900e0d0c4d7492386860d0498949219242) (q (ReplayFast.packedGroup 6 0x1ebc198445187d2044ca4e43e997be22e218fc42528fa147a179c4ad0eb1020e2298b3d01050b2e5998e68828338c47b384231f21020e0f0814127da363c30b85ef2ac2114448982cb063e4c8c6ba80650ae20bcc041431f866607c41f442cb863a0c7c64c414188a60784041861705d61f24064882101861ebc17b81411172231c17482ed01960b6c9f69209122623ac1998239049a166c3e385430c2a1cd44e182cb1e892b766389230859750c46c0852110aa428c41582cb15322f8457c8bf308722a4a4e1cb6f138650c48fa8855214620ac56e8b6705970b2c903827b07fa17125b3ca6715aa10e45a44add94de2d9c21c8adc92530e7c5b293af15b505060f080c301921ebc1cd8113028224a26c6cae3149a36261a48ada85e7166c179408388a6020a136c01d04ad020e17b861703c24f9c08c89130c260ccc136805b23420a3c04188169b0b2e145b9834914e10506088810d00b605040ab4a99868e0d1454c4d819afe30ec58b8c1f08722ad26bfc347068a2b0a6acd4290f9105060a087c8902b20542eb4617a7da356430b88709afb10747e54d5988a635647a24d7b9ce648c26bbc14102ad25a61a288fd12d135d60f0829123412d765ae8a708c2f168c30b4d739a2e108c6484d71868a0ce45514d6b910e50b230bc6171ab2114c9e44b6f96de35aa6b6cc13158125a61a28969156527164e28a768c2f1d3c6ac84530c2d2dbea52838b06fa2dba6b5cae5295a2b6a6b1c2ef06e5358617883749ab70a04462c8c50a113456a17801d28291a3629e85c10d1a07da638d307279e43d2605c7c7181531966328da7083a36aa632c423083e3802599d39b0a19276e09f863092d30df463548f78e7650cc28f46738a223e320f0cc6513b607822c9c5a50e9a1cbc95e859312d2077432b41e1917215fc63881e11a2a322422985a7166e29945a28b43069223dc9958b350ce619e49048a2b166531c62d188b8967b168c3094617997e185a0f0c45303c11a0e34181f683c3078459e8267167a31c411c827f066e3454644835924a208845848d5b01e23944041801a9ab72cf48dc861298e31d3c1a9835722d2545a59ecb3d03c3114c0f04b3d991234546ac835114ca2cdc10b8b4506a62d0c45c857f066e4d64994837f167a31c459a4d599172169c63a4d5597ae0dfc5db4cff99fe29fa6a8d0b5166d18361c2860c9a9b29fc67f839e9a9313942844d418a123e3269fc62d028d34de00a87df277a0a02699c7df04ad34be06080c7004d337e66f8a7e9a5b139c2834d1d82fa228a68ac25d08a622e42cd93f09a230d1419c8a7a9a1b0e145d74bb986fa2ee2681c345216933fe546837f14f933ee0af8165004d337e546838b149d33767f98e4d08463f5266dccdb178a0d145454cdb868e0d2c53f4cd7966e299419d8b3289d713ac2834cbf8bd617b4476858e997b08e412a823f84fe08fa65ad2bb16e9304e5be833f18252d765b9833b16b932be3a18cea8d0f1a1c2be49bf8d0e26fa655c4fb09fa123c86a4c8988a632243094ca98cae1bea64ec64716e532669fc8332992b1ebc1ac4c938a5e14e43384473805a11ca647cdf71c1e12147034c89855231969f68aeb17bd2c561a58345164113b604f84ed08292c366328b15161a0e0c5914c87855a388a641cc83267932163a78593257a184435c85eb11d90a7e14f89910c65320e2108fd298ff104c63f841499030a8414f8c7f8a62005c11b4c7d9eba372c1318ee298ef3bfc7a682ad1e791a867138f4d05623cf22b6c56d0d424312638c17f0d160ba419a468d8ade1a3258ac37b07122c52636c49f1f1931ae47e8a6298cb0e1c1c68381184d318667082ad1a2d317e71b82b11f4107863a681e098373c0c71582af1edd305e2a585471edd3056410928298233894a978f388f2b05bc3ca929e981717142a14bdf88a64fca584c07f23952bae2aa90aa95971cfc3514a9f813e112a461c03d1185295636986d71165278638f89e093e32f64549834317e1278e09f84809147030445149e18b8a26724efc57d0a85277628a80d6932300744c849db8e9a036494d49d98fbe094a4ebc9d30a2a06c2248c4911a31274e08a810f02ad27464ce81f6939f0d4c47686b8929f031c4a746d58a22143424786d4939b4a0c110937293971a041a981ea93931d2c25349c586762d8a4e1cb7d14ee4d645ca49c1828e009a341c6830d0e150a4b3c96718a126fe1e9857c937b28a451f938913d926ee10c89ec88c71a6423149b9890e122c73d49b7827e43524d9ce151c3e121470d49afa87e3b2a4d2ce151c3a107470b49a389a614424d0cc41158a0cec60b499f8ede00024cec6890d0a150a4cdc5bf03ed26562988cc69327122c8134991804606024c7c6ab0d6a07da4c6d5490a6242aa4c5c38d158126263d88958930f17d43e7934d054908160fa82050239261658f83811845260e5ef833b15311cbe38e872f0c2126068a2815a8f231e447e0497f945e0e0c520497d8d321524aa0497ba0924cba4bcc3fb098613524bbc3790dae07fa4bac7631bf925ce4ac871f03d525c6367895892df0274218829e92d70eac1d68fde92d3163c31b496798260d0c5604965984a0e0c62849638e9a210c308496189a6346225bc09f082e035c29b90a7096d257626784c712b91e463c88ffc92bb05d4284495b8676) (ReplayFast.packedGroup 6 0x26744ef40878d8e548a03fc941179e2ef41c58af080b7016c72d405d96262c8202dc1b91d81016605e82b480af066426f403983f2538a00dc3f9003500de0d684fc80370fc47328057021a044400d868f006e00e4065805909a6017402b8e650072030c01b807f0036016468884d30196043408881130f9225cc2888cc300b6343c09f405b8a2252d202cc0571cca00e4065801b0226016c26983e70d5608cc70b86728073399402b810d0222006c347803700b2021c269803900bb05aca4994430406342c13f8cf91a2633b41728cee8073006c04384d300b2015c732810d0222044c02d803709a200e411b871d0a6626dc4a3805d1362272c1748f5712822eca043c0591cca006c04384d32819021e00d835300b2015c73281110d1e00dc01c823705ee14cc6ca84d309a2035c698805d013a43541cc8c61128e2eca02ec0d71322277202cc01b00ae3994086811100fe044c01b80c100b200e4697805d0e3a04f47ca405d8a2e01660af802680af0fd400d84d31cca00dc644805702d6341c7ba405780b6399401b808700b2006c45680bb08a20fd426884d307e208cc97c8e65006e021c02b805d191223d46a08659141e48c43e88d9309f2341c3174d419cca1c7431794b719872d747a248ad80360fd41f88e65006e021c97c86b10a2f06cc7c1441b9eae3e4c7988f0911d23e4216ad28505e9016e00d8e65006e016c043810d0222044c20d87c907e2134c1f388ad0a2e4b1c16a92810ec648c2456ce65006e016c0438111021a4b243e480cb022622b415c82d4915b0c846618d408837006c732803700b6021c086811102264b241f884d309a20f9c45692c705aa438c9408539136e106c91848ad9aee399401b805b010e043408881130a2e22b26bbc3532251006e1f8801a93c31c9c4f049afaa22135200dc01b135e35dc4388e6502263d126bbc3590037006c73289af021a044403f81130736080c4564541806a456a09ec13d1aed006e73289af00fe044c00d854127921f240618037102e19fc3938689237a0ae48d34541935e399400d80c3021a044403f8113006e0d641cd8c950f92330c91890a907ce15024c2d485130a4fda00dc9af00fe006c73281131f813f2e1f38d389f83399469888ad915a48c200dce65021a044408980370182006c7e48027113e055c09e8f9580720c2200dc3590736006a4dfc9bf0f6126be4d78e65006e021c7e08f951f930e6c4388cee9f8326bc7328037010e0d641cd8f95a5f23dd601b81c5039600ea4d7c3f5135e07d47328f7504453e0e17b8d829eff3a647a88f610e523caa4d7ce65006e021c02d89af1efe4f249b584d49eff399401b808700ae01641ac839b02ae26bc26a805b00ba4e7469c8639034a4be2228c4511cc926be2678f7f2792399401b808700ae016c02c839b065a489c0ab82ff25f2322431789ae9eff399401b808706b24be4732839b1eeb18bc7c6471d8e561c7435c49af834a495a4d2c9a5135e10842118ebc8633093c18c44139336104a793c5111d913bf66b2853d27b53b2e4cd84189d933dac7ce84231c69392e3b181539c96054a462c8c50a213ae63a586b899e333c4812499b8b76266a75ad4b709ca251a23dc4e508f536466c880350066384a758ce311efe10847c84e6587e23992678ccf120b13a3e38691ec93a30e6c4e84aa9868a0ce45544975a50225d2740c2e922e50b4e1698e009cf753946b44e4b9c96482c71c4e6f8ec60aea725c41d1c9539b688392709cd725d415d4e6587ea0502725c4211c55390e28181da938b27146b64d3f852234fa717d18521920fb2688c681102d335e6888cd69c3f13543dc953f1a71363e70f8a731b1e2de270fd3712a1d387617f86149c3754346284d119a222e9419f8a7e9c2f03642be89889c2b25642884e079c6e3a9c7d18f371eda06e43748bec9c0335a4a7293069bff3d8474c8b5b89163d42537ca6f16b60cec5b84df194d60dfc53b4b5d96ba35c4606833f156d36ce5b48b7306fe2e1a6d3cb73170e0e2c56f42e58a9618941724d9f9e7e3a5c2438f469b2b3d447b08e9926363caa594cb0f16520dfc58c4d939066112216bc7cf05ad364671580311d35363e1a48b90904b49bc4124d839ece3cc47c987291d41360623e89469aeb4e7426a4d618a2252da16ad2c900b64b1c07882d49a7f093c2a14cdb933a218a64bc7af0659322600c90e698e34af44314473891211ca47dc35111f51ca601a8728856f0e3415b4bed891652f2427c68b109d1b4e3698d60819f0ae40674bdf857248824c6c2b913192d9e27284970a621064011853308fd08fe11c823e967b15e40fb495f875a257a56ec02d257d02561138094922b069ca5f48b98e7e4632304c7450c111a6e1cd869a80db098c036470189264bba317c1cf03921c0230bc35d0ef9114e1a58a3e81ff03fc0ab4451806e325c04343e999b6523a1a0c915181a0d0462141e18c5e34fa041c8b90b46185c0f083e90192030c3d7808308a6244c19a88b90b2a4fb4228923724122d9c12b8d830c2a23ac19b83770afe032ca188c8907de2b7418283031eae42d4a55851b10aa2f7c4158b330a220ff4267920716792f7e793904d20323ee4766904f091623a256ec8b907de114c2ca93a308a248dc56e8b6783c20fa415c91a0967b2fb49948bf093871d0439d8c508c2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a361d588c88b7b16f434649878d02273a4bbc987283125464a8897685e31d2c654429985e20a62821c5db0bba1e9a448c8910a664362820c3e100cd3f067b58ea50e523cd26c2cd8514a53e567e08f50985f0d24617498393062fc224ac4951f292c3e1bd8b0ea07f42d45cd448183ae067c0d28480a07b04d4266503b95da2bcc37e89f6a06742d453f5031a16a2e92817c1b31b05409eaac88d4a03f090c9b5501d8d321dda80cc5390d0a4fba80bc645202b1f3c33a500f890a46c27a1d26f049a1c9c43144d989b23d5a4d6cf471e7a3bfc7a189ad1e514036a4088068e571c5c395500b95322fc2533ca6716a60d245a5418b84be062a804c8711e9128067ba83dc93f351d44fc8a3506fa2802498c6d305b209442a148919cfe069444843d987b224c27fecf3b1f323c4c4d68f889ff706b470b4ff384e6006a7f7c085003506c60d882569fdb12649774feb82ca05e40e34fe990ca059a7f3c3f31f193f7eaac93068edf1dbc03b490f89163d9a168c64505a1146648785188d3f1d0434f4fdda0722d4a7ecc07118293f4eaa591cc880310048fd4fd1a30a35a41f64161a09205849974fcd96fa2e54a518a7692532dbc4944fc5818a03340134029847209fc0144fc1890a3d62448d0d91cfe14e44484f95898611f207fc7df064203fa736cf611d323d747a88f2b0a9239b41de4f83816e44427bad26508a93bce28281da982b36bc6e68dc70e52375a0b3c1fb03e6074a0b0c16102ce3052778c6450ce921a62f088688bfb1d0439d874518b903ee2fe81f681ef03dc07d4a31827a162a0a8c71702a107369588358838f07340e381568bfb08fc2fe49fd947227f41be8a309db7365c1014ed1957e2b441c58a60937f1c844df46359b2e18e41ba83730c6a4e0275bcffb1d6d3b0e2c490949aeb35d41ac4ec1802a5362759c21d23e539ae0a1914a9cc302dc082472b8e3e1c9c3958682907f20fc9744bcb868e29825d8cbcb17760dfc5d84d7f847209fc0e781c90fbe1aa2683cd7f18720d2c68346a9839e07243544e279db6408476884851d85385e36884fc93674dbc47a497f936626e482a8e60817b02f44bf48e5843a23926bec411004d2a7e2068508933b1ec437d40a5a3a22dd2050c0a10149262e4c58a9f14ad262e1c3898a88e71a642a4847288a7114c4ce4d7787e6050260ccc190676310a172c34306923032165c2e5190a0b2a638c38922352eb65468bad178d2ba6527833b15d10e0e1c189e895bb42d45e34a9f8712298a54eca9d068a0cfc6034a9d95560ce454e4467a9ca141a1c1c46714250b962d182cb9afa2a7c13c838310e20b9495e833304021acc19782e903f252c44b182bb15ba4c1c16542e59afa0e0c54f827910e24dac26a92bd1aee0ccc100832f05da07c40fc94b10cfe4dac1cd896304620bf417f8c7105ca027c6554d8b884637d254fc5a7070635f443885950b360fcc1f2920912260ccc197820105da362c3e385431cd621c4199817b162600fc40b496781322a7a382c73b12cd0e0e70b82791afa4af4309844d07be21c41f4833304021acc1c1815311aa15b21c1ce17257a35f413c887106660804359936b09aa120c19782e907d2020c05580d502d242ac01f85312ae6258c4318e73091e0e0c04487049c2f35f42d3859b07e6244c85583e9046e005c2b6887106660cbc10082e91ab90b4e7138eff05563cf2054c0a905a535f68a88deb04f2184c22692bd0e5e50ac0418bdf116e4eac1fe809f082e07746be4df183a247326f5c3f31e891116222933093eb28144fa838b1415294e5298b0514ae0d0c5904d95a16a284a6c9c0a3083135f66be90b50e7628145a585e716e136161c6838712cd286e5098a1b069227a26bed0b516f925fe88d897e817b02e405e911b13f52fde183828092ff2bb405b8a128f2325fc1c4879095bb0ccc0fc936b066613540f8944c8d830c2409e884a86df24441b7438395ba0e0c1c4897f184a1b045f04add8f22087428d885b20fe47dc9578bf68f2329041bd8a348e0b1e4456e841d1fd63bcc3828dea983f0e0c1c48c1e95bb3f5c7598de91de20ebc0948adc91eb3f3c6be8fc48cd323d456083831555196e32d86690a852d3628d9081025e4abc0708b4c9aef033406288629adb088c28a80d09a8337c453646959b0a168455b834b1885114e34a834508a5341e6bf8ab4998701741a588fc904b17c44124c6b96260342014c15f00512c4e04f82970b8920562a7881507792ace374923491fb23f46358ac106fa2aca02ecb1300b906c600f81b095534d2c5a049c59ada2aa44e24c8983a20352616cbdf18ed06fe0df92ae9653177cab34af187aa019a4f3c26518bd278e235854293bf02f405c89f4933b279c5048349140925062b9953091eb0e241bd8ab2836300740d887de915b267419748519ede3d441588e2a903b4fbc40e47ff805e01ca3e8c5592155195637b81f68c9f04f417a45278caa149c327476f8ede001228bc7ff10fe145a363c043046d1a76227869c8ce70f0425f462fa8ca181a1d1c8030745145e2e8860689bf03c49d944518ba64cb214cc37506ee0a6442842e58a1a278c25842b596de2c4415a858900bb0174612838518a10b66149885106e5080e1018b29188a0e1461042b596de2c442c48b1284072ca41c5837d185904463e782d90522) (ReplayFast.packedGroup 6 0x13fc5d98ce287af0bdc0649289022a020c16c816106420c2c18e828102021efc855803f131a14bc2a289dd277a5284699817f089e0f5c6ba84831dc6338c50a90db130a3f642c48a188643032418e80d90642058417b87bf01b2469c82490d72192054a190c03f2a990c760b08359061603243df82f7089e0c748248e4b01060dcc2f382b51a190c760b083590f7e0cdc04180ab022a00fc06b89dd013a026c1908373125231f415a8fd8819303241f5876a85b305841ac42039dba40b48098ec51f563c8c1d685b90c2d03260b0835901920f7c18e40c982c20d6406180c9192a274c1f58115021e020c15c84ed099e0f7c16c8d39027e39ac4ae84e90406271a276c16106b2030c0648c9507d60f7c15c89d30616032422782a901060b6426a84831dc6338c50a8fd920ba0ad444686dd05023844403880d091e13b4090811f10da3ff463c91b11e650c76175831d1ab134366ff8ce39cda3d4401a8e9880eb01d48688d4298cb38ec2118f7083b308840ec815f02ca31920b0c30304ea058220fce792046107c8224c9992de068c96a49c18ba6313a4bcd11b15d9245e85a8bc491ab020c9474175a2c22f0a0b0c16104560bdc0ba9237122e25bc46a84830835235668c88d4922f08ac13380f107864d7439092a091ab05d49f4923705ee08ac1ab8161007e338c06083d587f613544bc83d5138105d617b822f0456058401f826704ba05d41f5810f11aa120c08089171a1905d60b0810f05ee08bc115803f04ce05d446ac09d1aba035c0d18977078610c20bac161007e0d441ab822b05ee34640ba94b70e5d05d69de89d3022a32649de8d31232e142446a8174922f28547ec89172a363b8a686c3eb1d09338e8cb9230955f0da45574c99818205e426a48d5a512338c4ee44cd898e26da171cf9d0dd23e7a0b0d16b02c108ee6868bc682c3133483d810104ba120c1338e8502c2412419b808328620d4417b85e7182e054c17188d50ada0dcc48b8a15207e40c49fb90f304760a0c64c507b857604649468152a05f00ac0188dae848315941204da39b4654bc6f244cda0924cbc1ab8d19099a020c3a888c51d9113369ad8119050213541ef88c50a121c5c26684e502a540ae9ab858c88cf49e42334c659042071a5dfc0cb12f5080e140820296271d043a28b90959731945df476b889e2c4a279d10f1595029e21e80a709e61daa101c2b519e2080a7eccf0f1f463cdc7b68fa11d4e122c4744fc19d323d642438f509f0754443dc4f7f80ca009a784ccfd26c220ca777c0a7082d13ce27984188e3f1c5c38f930d241d3b8e64c8dd49dbf417476ecedd205615348144edd8a8e15248164e859b963b8c0278f511b9654647ae4e11850244543ffc4ff12b90b763ff802f05b9381e85a8aec9a9b0cb4198857922c9320e806888c913b320c44e475f8aa21d7a655ce7d20ae108c8124c878f924d6a02cc5d500b130562f085749377087c4dd42d986e607ec0fc876704660b644988066969b281c2e78a0a942b3dc47818f2d11d23dba48bcedf1dda3bbc4748edc8e5f3d6c7cf8f9d1e6a23a4786441b9f223d5c78482ad0835179e7d08e071eb90cd628081da81ff3d447af84231c5102f63d780ff066901762f385a7017a017457540bd817a05022f3c0bd0c25146e6438e5e86eb08745a640bd85ee0c0c1f983f5099e113402e89630e5e52c405e80d5007e347c48081b306ea0d440c08ba51f810dd601f80d3013e240406a889f17be265c0d98d1f099e0cdc85585331efe305465583750f2219a4038851a86eb353499f40bd87e60bdc18183f5089a017419b80bd06a2392ca5889630ada0dd47c140bd87e652c417b844d00ba0cdc48b822f04ce054c1fe80a90ada0dd445b80bd091e3b2205ec9631052184439a80bd185e285470885e7207d38465dd8bb1073d02f66ca903f1c2202f47144e118bce2ec26b6d01d16dd32666dd8dcb1bae23a46e34c6b9e46023c72f4c5b9d0a108c708405d80ba27e61fa949c80bb08ac02e830307e60bdc81789f9057205024fcc231057603442bec09f246101762698613089a0f7c02e94b12206120c119823106060bdc1ac830b16260ae41ba857d13f2372c7a8802f1cd927e67ec8b6e8afb0d64397848f0afa0c8462d405da962440c309823304620c0c17b8c991d9202ac15c837500ba41847398fd918d501764e38fd900ba23f44fc8741210d32661ac872f091e15f41908c5b1627392c15d457da9624af424788310c7615f41ac8c990a8632545898297852e0aea62dcd6d039e072428a87df13812efe6fb8def084236925d2c0d5039e12ea50ccc5b050500865df8ba5178200845d749bb843a26ea50aca11141a28549098a189fb306cc7e044b1890212c26a6cd9500e235327c1cd951a9a35447c18fd895432a8455a50738be24f82836c23f04b51bae39b86eaa0d73464165425184a2205a59ecfed028d1b6e64992ef1c2d095612a93fd0db62cf2833c2031eb541961328f48a0b70bf49f5451b843a146c42a8849216a522282ac19706d9414610e831ea09f07dc2be86d0a08f3ff47b04fc19f823e7a80ec8fd00e227e2617c50128c52436617890c9a23098480e43198bf20c62654c3531a2123a615688e893af1cf4a62494f8442253a4e7c74524c1257608a89d68e374bec38d492f873224ba464c1f912b9)) (q (ReplayFast.packedGroup 6 0x40b42448ec48507153c141436f8aa2194a14fc26b22110816102816081430a7c050885d06de555a193c13d064e248401348ff90ba432a465c8cb068a0d2c61248cb95620d1c55548c785da406245ac6e90c6102864c880a0910722d444145e78cc6179c4b947db8fb625ca458c6630e96356a354c9010d520352399c48b0e6522963408eb890330d4ca814535846608c414785351a7d1fd62728d688f7b09cc0b04631a3ba0d742cdc7bd0fea0e3a2abcecb004618c2257cfa11baa320c7bd43d59f3637446418f7687a711540ee8416852f0f7c70f422584d2006a103ccd902a506767ba923081531b2c8ed408781961aa201dc297040e021c18486f50dee1974119822b0a0a019c4b984af09aa1ee44388cef007608fc3bf8225197a150c1fd88b122a60a4440c403b80ce25cc1158087052e141426a87b910e212bc01d82bb0152390201dc06712e608ac04382970a0a13543dc8871040e06741188503095e032c06281c9039e252401d83d5087e4eaa043c2970a06141431c808705fe0a5c282820700ce25cc2cb84d5033a0b647a2419d919600e2043c2970a06141431c822b040e019c4b984af10e21a5417482eb046608c417f85971c4e13544d78fcb26d60f4c0bf945f07be36c49918f7f133a09948df80c50e6a26ec73a8699171e2db45bf819d010d0a5e11582072ae6483c140806712e60bfc1989008840f2fdc1158165040e0744281806712e612bc18382fd0b2e185448d420783a20a5c0e88067095e25cc0b485030aae081c115801a840f13541fd83cd040d155e033896307ea35ac0b2815f08aa03dc0e883df05760c1c9e28932895f22942578557094a166a257c4af1de63462456c7cf285d12be25788a5a96634623edc74b0b32167c4ce471787e637f2033c22b00cd16569e99364839b17848aa406780ce0c1c0e640678b2a0fbc03380cd039a1c5c2a980c50d5e0fcca8393d10b5623fc1fc83e52ae6231c0eb81f3089235ea38bc3050cc63f222cbc7170fb5073603385950bce4224a83909107de0fcc91840678aaa019c282946280cf0fe42ca80670ae226242d54067915a00e472185950462019c31c85970b5615bc9c940678b2a019c88485731311019e0ed803902ce165403388a503ea11ac1848929039a16aa494c6b7061111ae37b86f50cc611ac2d548ad860e16541f7830305fa0a0428185972a0e4424456891b90e20aec6b48e408b2f165c4ac48ff8dee1bd428989e28b3703348b645958b36165447f93c30a8523fe2f583f311fd231e0fd819f118d2466115887091733abc20e8eac88db13340ab4135826a274a21bcd1d20dd1016094802d0ac61d5441b90430f4e354c236840525fe10da445cde51bb21ba46f347bb875e24f23b2c4cf1f0518de12e83471b1e0d142298ad10f3629822fec5fd0a3e216c83f887f0eca18dc51b8a3f117228f23b2cabd157e22e455a47078b12236a31bc071154e042461d8c3903d21eea02ec08300b90ffe0cc91168533091412382990a85086e27389da82e70ffc8cf4085810a293a04ac239058502160b9888b0e0e2bd404a83550d02491404240958e0e2bd43b28aec810b086431b8af3010a27dc85c885b10fe41fc42a90a310c21c1c445825d04362bdc39d891b12322b9c2f080952a250216042870715e91d96574888b0c6e2bcc10d8af70b9e0d5c26985111f9d02164458aed0b52021431b8af304362bdc10c9567216a17843b293c715cd22ee45d880091cf29544c348b383d249aa31bc63711172b4c6818aec8c6f1c1c57a81730c6d1eee038834b27491b2631181271301086e0b987bb15da44dc43088031a062b4c10d8af32076470c5748af50d92272210dc7bb15da44dc43088030e9227dc3838af50b4a086c19b89728d931b2436588b313951eee0418af30e8a0864290886110062bb43dd807915e91eee10c808315e61d14290886110062bb43b78ad30b52381c4e58ae88edf0d141d2476b842e19dc1a48cc08ecb2ba457646f38e72173c2ce417382e6293a04ac095258905ce383817315e91b163a291931171195e42d945c82e705cc57980830bde17ac2f6865713ee2bbc57b873b266a01c456988ed0ec905ce347817313ee020c57982190e8a1c842ec87272172216c43f860b0afe1c1c57a8aed12f242d419b8ae912e628ac4738af682e708643a285d9123624648b8948d10aa216c43090a320fe21fc30586f3012a2b9c2fd86c515dd02562a38219072e038444290bd025e042402785650b6a00ac047858d10de424c256809524ce05cc3c246f390b641fc03891f3154e2b9c2fd8aee8caf086404185ef0bd617b44fb8aef01c61c1c57a86570eca2b4c038810920fe216c37947658e4e009419b8e068e0f528c5764633a38e006c08c4617803604722f3c59712a50a262da82888b731c1c445927c8a8b53e45d444ed86922f1a228c66d0dfd0f5e2c0864c86471d9441f4321805a1dba0dec20f016e06f2052c0a516b10c762ea89c0822f4d6c08b80f10c6503ee2288aa88193032407d897a85b34f9426a40fb863a032411081610106031c08780c105b21ebc4e989490866069444f828106421d4485585310f7603ec1ef942881f7020c191844f01f50c86126935c863b2efc064c16101920c7416c830b06420f5c824938d05ee0a043df8c810ada113c0a98c7f1d6a) (ReplayFast.packedGroup 6 0x107474f42cd8852047c166444184ea42ba166c62319c908162ad8d19090624f40a1c2b917be4b8c3de90ac81a70c141818eab12f20bdc4bd8d190b8626044c3897b028621344c082f70b86027c01f830506063aac4bc86e90a9a0b341158273040a034a166c09f09ca54cc97a853d08fe007c98a90a90b7614dc2d68eab0c46346412b94e708823a1c74d8e831d3a0d742b582cc909b0bdc2e1898112f6346418283031d5625e4426894711d1213668c8eab1d123a44242893c82870c141818eab1302188c11482f70b8625ec68c83fd12f21ba42a683371312050c47486531d12329444783a9023e20dc28a8e91267648bc67392cd09ae49ec8549091109a10ec2d687dd1d161e9c2b592ac82870c0c182897912f60bdc2e1898113123aac4c584850286329428a8e9082870c141818eab1316121404f897912f60bdc2e189811312188c01f86e90a9a16d41ae898d25ea139429e90a9087e4c5423f82cd087605e4684814302ae09fc2b58cb6931b0c0c751498b86060c144bc897b05ee170c4c089891a323aac2a68cf91d1216d41ae83df0a2a3aec75f8ce90ac60fcc71349899a323aac4c3d4b711d23a4a4c0c30305ee3a524bdc2f70b86120c4bc830506063aac49ec93d1d29170e15c85c31cf6331a4bcc3031d310efe24f83be80db0c0c0368e9889b7194c8a4888c859b08a41d4852d199221b409084db06dd01b6154897b060a0c0c75582b112f2384c4c6803f15d642ac753852f00da006c6d7406d857a027465382a90a9a174c0368e831d4a0b3430c894901ad25ee1828303056225e41398ca71c2605845ef497986063a641568e8692df37a41568dbc92bb36d46f28e0f0e5237da4a9d36510b222843a093890cf254748ff494184f6365a164c5e1059102ee1a980ba927b23a4743449796ce125c8b6801700323bf209ac135279523f67c2841d11fa412c1f590249263049c31192de91fb51dca0f48db8a0a140c31c48d5824e188c4d341378dee144209ac137026a3232266c1cf099a252245ec8d501064a4230bc61722c91dbe10b876e80b30e3402c42cf859e3452451c1a71ac5224610e89ce90530884451471b821e1c6a3cac3430f291e0e4c58cde8f0321548518861072e1e14164816d24291d9e06581d88e5f1a0439146c783ce519a31dc5a506ae32fa31bc21923e915f64ef8085016e280a2b3c17d286914e6084878311b5145697a84e50a7a10fc23f8d09027d13ee028930125a50e9e11c827f25f2017c0318948865b005c04f8ffa84b737c4aa58c88838731ec65340a98c5a133201ec02901aa00a401e80a907de0fcc0e141cb8f2228720e1c57d01a502a601e80a90052034a0bdc17b065902a64998029060e0c0c17e81d1038a072c0b481c3074e346428a8099086225bc05482790d8e0a0429984cd0ace3d6c6d987811dc60994a1540a9838600a4499830705fa07440e281cb02d2346428a809912de096c29c84cd0151096e0e1801d00520c1c18182fd03a207140b48d19013e25bc12d87b9112202a224ec52f045e095a1d3c1d107ea3e3218dc66919fd070e01481cb12660714432815702be05a40e882fd06060c1c01e81c30636009c778809f0e4e1c842fc85f50b1e13ec1d384c71cfd0e9e68c863b0a8608bc2b3869511e9070e3ef91e929fe22f2054c5670e5d00a6115802881373d6c79a835d1e1901162fa80a88053026c01e82b9060608cc17e8045086a00a400d8f3d1b9212746b6409b807a0ae4181823305fa011421a802900360c1c04d81c3074e127447e8b6f203a0d146e38dbb06ba309a24ec30706060bf4022803d00520a042cb86150763128ca0543a7807a10d4014830b1e563d7c7b086230a9a0ec424183a70ca60a044479353023e48bc7ac43b1803600f4055954b02d63b0433f8ca922120dd21d3cf611ebe153479586230906194c447811f245e3d649a9849d074d070e01e830305fa011401481c30d021854269940a838700f415c830304660bf402284350052026c36e80ab02920ec45b781c31b1917f66c48ae2876326ec36e8637076246142fe44358ece24c44704029807a03140148c968763363c22986dd015618dc66a908300e22a4a022c233060e0ae418182fd1052011414084a31fa5011600d803d008a271479e8dc91e9e3bfc7a68f2911d2120c0b581371ac635b2022c2a9127a01141d89353208e10d44d684a316b910d621a86e91f2924f639784831fa50e9e00d91cd074e502c4e3848316de4074771482986060c1c0e8828110520b8e1718f5a905327147a447819e6e3e8478788e91f4510d67cb84851ede01147ce43759b963cf47ae8f6104ca1a645c88b7b14121d1c8e7878116a646145bf409b81360c0c115801b02d200a4835409b86060bf415c8307046608ac04d8c85074e1d3c00d803d1b6e0fbc41482cb128224f46919142813708ac00d830305fa0ae405591cd074e4be404c809b12a6461c21a91b927c252c44b1861108961cd4a18895d08a6147c42d907f06ea4abc683495d96663d224a9c053059524f64f0861492670c1c68d893300a633e42428d0f26a6342a499c053193e32c44998ced19ea33844748d1692670c1c68d492984fe0e641cd8ced19ea0c3456b8b589243436c67a41bb84c606ec6a346c38d860b7c92041d992f641249ad81d88c2f03c430b491ba046))) (q (q (ReplayFast.packedGroup 6 0x49c11481b3015e227410886dd043508467fc802d07be55542868fe51fea135c028883929e908361f594771fe1034e7af80d3036608341088e4d060a346424182f70126106a108c3eb041b01b45ad805d000601b47a8854d0c4600b41df87331dce1b9436f880705822022069c30500da3fcc02e8003005a034c2da82e704220d6c10683db1fa90d6e2a68623024e08a41fd8d1928ee120c364815b105e1e1c1ad92f31fc508461f7821086b70eac1d7896b1fc6125c7f042e787d608467a8820d80ba1ca403640d380ba01b4394806d000600b402e812701a6056c3c3811f261e0d6c1068211019251dc7274211a8ee3c5a106ce4901923c52069c06d060a0c0c24184891a323adc67c8e491e2a3f5c0a18bdf01260ae4298853309be1332001c05d1fe601b418280031c1e37b4069820d1b860d7498787d7101e1ccca3b8df6841b3fcc0018ded00da0bdc1828303042208344ae4211836606e40498daa841b51dc069cff31c16000e7f98dcb00ba3fcc036800301a6188c374821b041a08446d281b9056218c46de8df50fea2b2a108c6e90a9a3464a538483006236a2106c06d01a6017431186e90436000c7f9820d0366024c1088d19294e120c4748dc0842308446fa421b806a122c1df4211812636f44b788e911aa120c6a48dee841b034c374800300ba3fcc0368729041a33e4108821b1b7a25bc1ae88a6843700fc17b830502860ae404e8bdf0192024c298822f277a0ddc0e7906909be1c84219821b09a63252108cff31be90836248800281a73fcc1828dd6812700fc15c92a280073fcc17b83050606084425680d31c12000c6d684231bf251dc70640039fe60c14645806d00ba049c17b83370abe0b9c3ec883d259a000c6e281430b86156c701841d1bf1000e09382e70fa642343eb878d055a16d4001828902b2056caa38093041a13722afc05d1fe60c141ad835d01923712069c303060a3fcc256805d00da1534374803101a512b62418d191b61034e374854d060a3fcc17b821100ba01b44748653111e225c08f880f261e1ccc1ad80d31b4a51dc6d440d39fe603246de83eb1b7d032618280c8806300c40dc86c88193034c0a1405d9fe601b417b830500ba09d406484ad11160fbc79d8ddb006a122c6d19101077e2bac347852b04220aa440a841d1bc217fc2dd8ddc895b01741f784ad05ee3cb2256c06d05ee0c1479d80c900ba0cdc256855f07ca3484245802d0a9a0ef440387550afe3e9c02883c725a2179429485691dce349c1df455f80da0bdc1828f3b091600b4064854d077a201c41b84ad0f6e1d5402e82750dd244041df868f0a5614a42af92d11f5e108c71e8aeb0552205420e85ff1f5a3ec42ddd50725e9157e1f2805c895b12cc17b83051e7601b4245802d019215341de880d10da17a437487c505ee0c1479d806d09160efc30d80c900ba0fcc7dc8fb7091e4c5420e8fb481930bdc79c405d85ee0c147f9806d0b7601747df8de528ee3eac79d854909162234403883710221e3c406886d01923ef43aa848f116a12b409090d50c364c2477344ad8a8206cc46286b509a9032601684ac80bb16eca3b82f7060a3cec2f486e90b76157c7f9806d060601746f18d351f5200b431f868f019218042118e3e8c0334d479d86e90a9a00fca0f809f01a206cc30092351f7518fe8808fa880bb0bdc1828f3b0bd21ba42dd855f1fe601b4181805d1bb631cc6d1863f01921a3c880463f807e376c01a8c731e761ba42a6841d1bba027c06881b30c0248d46ef4601891e145202ec2f71e5a01b417b83051e7617a437491010d1e01742af8ff305ee0c141818ced019101762f482f7060a3cec036854d0dd24404347855f05ee0c1479d806d091600b41de88070eaa0f7c79792d31aa612cc217845500ba13522f4c2f71e5516ee17b8f348abf0bdc79a855f05ee51dc796455f85ee0c1479d806d0916417401a83b91fe60fec39988071022203441b878f10da12b479984c306d6399a256c129236253cc3da86dd09ae4b021b5c48f08f6008ca6d42c18e521cb4106811f261e065c9388623024e08a4245803507520b041b585b50f4e12b42dd855f0c7d12b6025809309590b0633c839502de049c114803507521fb43f787eb0fba22840f6886b18c6391c97f855f0c0216bc16085e8916b12cc26192d31f65229e662930e909b047c987477f84ce1dfa417cff720b21ba482b47f18c46459a3afc031005a00d46d245bbaa4e229c72345ad8e1e4caa2b5d0071e3222d472945579cae06e47ea453b837200c4093862306ba20bc0ad43d78c460efe3af80e8840b06e467a407580a201d206bc4e528e6155a036c30300da3aa2069c2b9132901b60698423060601b470940d381ae0fac06980d7008e156c1df83031d99035e1818e9a81a701b418189a500da0c0c069842107d63862069c3031d3d01b618283031d5625e417b820501a60c141818eab12f201b417b80d704ea155422088b907ae16d41ae86230dd215341668879111e534c32685ff0d1e16ac2ae853b1d3d0f5e746841d1d11035e069803f060a0c0c75589790dd201b42a682f711fa22e4114862307ae0ae404e8bdf25c6050c06b80830f7a14c40d98cc706b649e41c78b4512da2f543f885c7266d0f5e31186e90a9a15ac75e8e891ef20d74166853b10f2223c1eb94d28ad7) (ReplayFast.packedGroup 6 0x34e08c8cef00da09fc15480d31a36061c4be82fd19d9034e055811919de09fc1cc81f503fa0e6c17f830719da074c67a80d3061a2c141bd8b02830f02ac08c8cef00da15fc1cc81f503fa346c38e869903a6248206bc0ab03ea07f406b4119840633e2048c6790d3d01b66898cf5012209fc1cc839b023224cc6588c9f19c233b4036835d19de0c34603822b06122d5c1a386af1811024667a8399073a046496a8c9f18c2344c13f8399073601b46708ced012233ba08ccd7319f1035e0e9808501a70814653406d84ea01b2064c04f005e152c2b2902a81230c341ae8ba280db0e6c63a405d8dea1bdc11f405b8ae62072018c4c3141d004634c82651a85000e06482031ede017408c862301a601b437480c904360174069806d02320244447811f261e0d7c9388395112e1e343aa803104ea155402d85ff0022000c01681270452035c1f286b707e616ac884855d0422395c2ab8bd120023bd4210815507920eac18a818725fe20d2108d0af1e05035e048888f00da01740698119006209d42aa805b0bfe00442a686230452410c1d783e501ad0246036805d01a6046401882750aaa016c2ff801100061534374802d0afe188c0938229066e1f14329864d0906122c347873f1a3216aca8391090aba15c406b83f3042202442d785df17a21a3480042118a9a0d842d8877c8123035c2a686230452084463c87d50a5a16cc04880510452084463c87d70a4a1d741e492d1011210bc33b84171ace3492108c395268d035e1d583ad0123024478c40118dd2153431182ad06ba16d498782cd0fa6223c846864d05121a3c00885ab0aba1df202dc11901a6017402d82ad0b6a0b3411a405b80da017408c80d30dd2188c064821b00b503261f7803080b7016c7814091a00a3ffc3fa900280b700c422082f707ca0fcc6fe89751c0100c602e81190c46034c0368003005a00c402d854d0dd2024406b821b0422032436481b301263c0a108c6e90a9a188c156835d0b6a4c3c16687d310f2223c84685d70c9a0a242c080110ef9050e0418a7281930324048806d0232017431180d300b61ba410d8f02819301b408c848909060244001805d0c46034c02d86e901ae086c67c803105ee0c14181809317be032415c814301061ef411081a324f24d34218852f01f6493c07882631292133430c8ef681af035c101c0d30232016c374805d0c46086c03640d79eda0246069811900b61ba42a6803100ba188c03682f7060a156c68c81430906194c447811f261e51dc04d405b8e06046402e806d1ede016c98787d7101e1cca02dc05d0232188c069806d04360e14394403180ba046431180d300da000c016812704520c141088edf0062016c0dc836b2052024429d815b1e461e1c3aa80d7200e0eac02885631aa632843d3842f08121d8c80940d7877e406a048c03100da017400180d3023208441828edf06d6016c093822905ee0c0c4c9891b0122401c17384c301ae37f2048cedf00b60dac4c9891b012240a4016812704520eac27d84b301ae406a048cc6b01221fd480940d78906246c4c9802d0dc6135481483df200e158c02883ab19f21a3c1a986b50d56263c46280d708ce404c10182cf01223be43ae887505810efe03680d303720464001802d00ba049c114853b0fe2056c791830b0f164bdc3bf90131df20eb4048804f0ead0dae02d81b9024e0d6e245854080b7188c01681271cbe122c2a083bd043606dc40386e70f3a2132018c0d302321ba418282111dbe0174036830300b60d6c0dc82b1006218c42108bed204233c479087f520210d6e37486230436397202dc0d302321ba418282111dbe0174311800300da0c0c02d835b0436388c28d836b11d20d7472a848312fe229c72d81b31a910dae711851b11a90d6e374802d024e06e41588d4f006218c45f684831e3a3c7c1ad84211e350d6e311822909ca0b9c2b5835b096611ec23c80230a7a10621adc563075613ec96980890f3223bc20c42e789860daa02dc0d302321ba418282111dbe0174036830300b600c41738eb51ad10b9e1088152846b21e4a69405b81a6046418282111dbe0174036800306060cdc02d8183891638aa02dc6e90c4600b409382290d9224c432984db00b6060c44788931936047c3f19271261e0d841c082351cb21fd472a83ad0b66534c3d38603208615842b28d56846b20dc3118229075e53cc96684d71ad239542d994d30f4e180c821856524b1084608c80d300da000c016805d1a32120c381854d0dd21b24a3b9132841b539488a850c82330c147d2821100da0174093830506063dc42a78f9f046a04642a08483128e346c20e84231f12145471d4119860a08447b8811901a601b40d981b91c7600fc068809f041908d61828f9284230c1411a4119860a084408c823587d63e4a108cd1b0f79046608c830507be3e4a08cc30518ca084411a82330a620c1408c8edf00ba01b418181271ee23e7c17381b30a82251c97a820c85cf465c1064211860a04647f98edf01a601747b88f7d1a363e8c2b18f9f0422050c8558f130ece0d742da841d19d23e247cc848f1a9108462118e3a8233020c7f9830504ea0f9435b950728aa0fcca6e8f71023239cc106c41d1f11034e1828f61041a034c10884231ea10b06131877684230834069800300ba01b47ed872901563f6c66e83a90c46)) (q (ReplayFast.packedGroup 6 0x42d214dc07f09ba1b3c0418b2514b62c1c3a3821706760e9449387fd05361f74178929f164d13765d98387161d136e9e283c281e703cc20cc22b173903ce079911b05ad03ce16b838917fe1064079835712e5106654a82d729462ff2079c57f01062fec16b80f317fe10649ca8afb04424d441db8bf488330b5c54a83490b522ff2079ca9505ae03cc1a4833b17fa2f6c2cc859f0d021062079c0d90afe0b5c0418bfb152a0edc5fa85a9089e03cc5fe43b58e721e7216bc2d718862fac1da84db186a2adc0418c410432560a26dcab70432020c62084db1802174c85c870f10b621fc303857f139630340b7869d089e30f4339928089b7020c6208c450ba2113c7c843b585ae310c5f580f1177a431c58c83b50bf646148e4827b184222c4a378c44876b0b5c6218beb01e22ef486388b1076a30d2224c5d129190ed60418c410bbe311455b82192acd03ce079808317f61cfc224953d07820ed45fc42d797d61a3c26d8c3d05ae1a545b98ab7010631042c4821926510b5e7f78083188203c44d589a90d1e2adc080825d05ae101610c81710cee1cfc85c84bf23d6216442a8051114220ac20242d7866e070c121937f1a7a0b5a202c1710cee086425f8c670e7e4a54994890b23d618842c2802d080a4da226dc0030106310434e8c35156e136c5b982190d89136e55b901f247a3032266c23f20da150c3e785c48977091c18444ad9d561a647534207840e3b22019c0330a291266019864e814300cc05040a9806602a2193c033064d076601981d8810f00cc043449780661aa2235c03308d50f4e01983d2886f00cc21b41618066058208bc033022d12260198ba4817b00cc05e44798066413a12ac03304a906c601981b088db00cc7f541c78066071a220c033146110d60198948886300cc360413d806604f2210c0331051106e01989b6883300cc48e44138066266a204c03308250fde01985bc877f00cc34143b3806634da1d7c033129d0e7601989d2873700cc4ec439980661f7a1cac03307650dde01984ee86eb00cc2c543738066144a09fc033027d0dc6019889484e300cc13841dd806607721b5c033115d0826019820883ef00cc0fb41578066055a151c19919a50a66019846c834f307c614837b187503be0d194e8819f00cc06782b9013a03bc13c8efb12760a8c12388ec81df033c15c809d192632ec66382a3045e08b40ff8371053209e2067c6af29c218a43158553199e32ec1b582b9013a331c9e7934d145607bc0d39125045a212c06780ef16110dae2a990ac86c30b6c1afc63d0292074a0e0c2131b32427c0e04309a99a0b5a11dcb0d010a2ee411d42b5856a032c061800304620c241af86810f5e1bbc30a82fd05fe268c2698d19296e419a1afc309056a08ac00d80cb057227141af89a305c60c1c17f86671a322d74a5a8dd11d4a3e6c04d863503120994535435f84560ad418489c506be032c4d1435f8d5e0b8a184c2b505a3000c2f342b58456032c0618003046221c418482b505a218543dc871f09a90b4601980c30456000c438823304620ae40658309056a0b4406c87af2776020c6c7801b01560bfc17585970f92218c032910904a250c43d885432172171442b83fd104e109c1dc83fb0ffe387a18ac7cf234d0c2615c82310466000c1748434856b020c6c780ab2862192c85c885b10fe0c242e78f5f056a181a184cfcd11965594ab18ceb18a10b4611880030502483c70e42518af20942014c27904fe0b2c06580cd018a02ac0148bdf00760dd4184831510e20b4427a8d40862b09fc13c8f4f1e9a1ba47e642d190e2363c22983490cfe08545be82d10ea6299a184cb9114ea2e542e78f4d05cb37540c48ea8859f00cc3284135806604d2166c65d0cd6150a160c74d2419061e13c86b1030d09fe0f081ba846b0aec9838152842300cc25d4205913e49fa0f0c25d003506ee0f081bb04ca097c77541e19b72374c13081bb800650aa077c37710ba07e40fd80ee82c729142e78a42829b0e5c4344139851a0dcc0fd8882821b15940dd40ef87ee4102076c0330272000c01f8821040207ec0f0855901de043407880ed03e654dc4ee956909320534a5c84c502c619c406c86f50ca9058e3318506829b00cc24c847709ce135465486ad125a053209cc003007e208409d813902be058c102822b1a32080407881f3021e353407980ed03f63d1491888712aa616fc70a84f8840b00fc410815f2805080e7c785631ee507f66ea8fa11f4a3e5c2398ea883eb3d341568efe83a7000c18441c383860b94551833d156d070e60c8ac6830f00cc3de8278823317c49aa40d78d323aaa069c90d15422b0a036c55b20c500ce019800319dd00ce0368d1307de00ca036c06d19da0bfc0368ced05fa329c9758d0b04fe09842b28d1b0d32188424480e480db034c183806c81a7035c13f406d84fe0c34069806d01af25f468d40d3994e09fc130857f066e034a036d2cb006709fc1cc839b023233bc0198c9f192233b4658830d19c201b467a835d045631845d1406d803600cc6488933194e09fc08c8cef193e33b4186806d04c215fc069c239073609e45348c6e806700cc68d830704fe046467780331a360bfc06980ab00da09840fa81fd03a6035c1158928806733e4019811919de01b42a5827f12fa3444676887525d60bf440781c30779) (q (ReplayFast.packedGroup 6 0x38c25c83df1c5e260c5ec9389152507ae0898f8c83af051c014866b20c507167a28ea10406373c7b992d1263a332a0a3c113105a00a2089c505005207143318d190006051c01d8112838b01fc014803b0dea073c0ce86f71a3e07145ef866b120207dc01f884b04224dbc4b384cb13c226420e2c0290cd601fc01d8d1f1202067437b86f503ee0dcc28190a917be48444f085c5099a1cac1848314833b00a403f87270e32067442f81c52136102422a83ef24610676014819d038b156432e8832833b4df40ce87190e4e140c2048060833b1c64393802900fe4df428192ed0812258cac04151aa5a52d207ace9b1d3e10747544029807600a205ec3bf09a900a614080bd03a203d40148147840e15b2014c0f5017a0a040e88505000600a43ed8113a2a2054c0a082970df103d602980bda78a0a0428280031a32074c46d89470dba06cc05e874b02263b7c07a81c31e7e3d3c74b8fc71e8d03d6140874b005208b42828d1903a601fc28189af07be03d2089c28100fe141468c8029045a0fcc07ad23126de050205ec00300521f6c05e8029045e0a0428286fb0d9603b642784d4817b01fc1408505000634640e988db128e352c1ba8d1f03864542033d18501e900ee001803a80c3054c1f58eb08053000c01d806702d2000c030802912e602f426a40cb87d2354205ec2fd0f7e021e3dc887122a1019e00180610052076c01c81d31c86141431c87bf128e165c4b982d90d2a3d12030c02900bf0fbc6bb4029807e000c03f803d005201fc0e9828129664f145ef8503039e3464908805f088212643a6853d2122067202fc28100fe080401d8488805301fc06581fb03e6080401f806100be074c0eb82eb0912141468c80f70c8a019c0438d7f114a00a202fc09903a233ec0a8805f10c5018601f80cb013207cc0fd807f00c207440af82f910ca054407b80bc80c30d4c01f80cb013207cc0fd81d303ae0bac2818505004e01844d740cb807e000c01d80cb02fe0a040e8850503a6135411b8555065607aa065c435050101fe11080ed023a032c08980c7021e051cab48d2f00fe54a40d280030502198c33686612a5a52d41ad81c52a6d0d6e0e18f48838b092442083e104f101fe001811d01da07141ce8221028e043c21b816909aa0fcc03f4147823a030406380ed021e10d4282814702f24b3a0a3c0ed023a074428280c1018e043c21a87af02f207241d281d3003e44fc4ac84d4823b3fbc0ec40ed8c66047414080ed0a0a346208ec0ed018e0b1a076c0cb023a031c41081fb06b60e8410080ed05fe051a1adcf67024206cc1ad8ea1074307447c6435b9f2615441ad411d84423fbc08e43398926283a16ac6b912961a0416a43158302125a16bc55306e6150a018c49300610b1e252952c850713140fb413583a2128c09a420989d20a620fec55101d241e440485290ed1021e0e781c904e2021a0ddd11b063903ce1638aca80cb0884041825d066e006c0798d6b0412031c06087bf15d61f4485587af037614bc2998617021e0e741d78435034a230c1d9806505c652dc3b284b1090231645e785d303f9082612e801b03b103ce12e801b1ad6097466b80cf0ba6006c6ea82652929033e04193d901060d1419c8aa480ff198c0a881ea804b01f45108a95042a01fc0678beb06760d145ed8b4f0d0200945fd80f30afe16642cf828317fe08242ec9154850703cc2bf802517f601f45108beb152a033c1a28b4f0506106214dc5cf0c0d0a0e28b84b481e72fac0678a9506762f6c03f89cb17fe0a0c5ce838901e50a0e54a80cf17d60d141158b4e81e7446c5f54025819e2a545f58345169e10645f5807f152a033c19d8bdb068a2d3c2d289cb17fe1cf43a7863b094e1aec19b8681004a18f403e8a21071212d43fd887d0baa1bb2067d0b517d501fe5f590b517fa2a541a48bea80fb0b5c041807d019e2a541a28bfb08b620047828747042e148203ec0cf00fe01f416b80f1003650b4079828311621682141c92705061d8c68c82b900063902141c0f1003650b4458869d09a903ce03f80f100fa006ca1682d701e62b241058a5a81e7033c68182d6819f01fc03e82d7169e03c400d942d019e2b7c538821701062e0c3a390b910ae218443e880307421a545ae88b1170e173c2c8860d17021b645b440cf95be369c1be840116d101fe03e82d700fe033c53880f3170e0a0c1bd8b690d9e2564a518b84850729c410b90fa81e729c410b8083170622ec4eb40cf819e01fc16b8c711a062b22067c28305ae01fc079829b066e35c41a280ce8537087c3a391ab29310a0e16b807d0d2a42d2079c08305ae340c56240cf8d0250443888aac80ff0b5c03e8b3b01062f343a38a8322ee1dba03ec2d701e608ac03e80031fde01fc12e81011b92033c7708d19009e3d341418f3e819f3fbc03f8247048609144838dc904ba04047a58d191e7e54640288f4107be394491b8f3d12a2137203fd11b1fde03c40679283209201fc26e86cf29d1033e47d8337038619643328663019e0c520ffc5c1072901f616b80f3045601f488d4161974e0cec541407d80fa0f0c26d85f90bea01fc0b081a303fd058603f80f126ba273203ec0f10472091c1218245053601f406089cc80fb088467d83a5086201f40b043a5844233ec46781d3027a009a14dc29b070e2e9c54182f18676) (ReplayFast.packedGroup 6 0x1dcc3d6804f87b63dca026cf8f1b9e06247988337024e05247b3922d0e5a121c2418f8d1f263e2c3168001061601340e284b3262a399a026c93f09864bf498a844680033cc40938f67245a3e340c484871f163d5c0168d05009605543c38789023e1dcc1708ccb000213647b9810105ce2f7c6fe404b831200b409381b7036a06e402587710eea047c3f282e1069e32bc1a6404b80ee0004025804d0f3d0026798812704ba0c340048dcf005a062402781ab0ee201da004c2771f1e3cc4004897d1f2500262bf8337047209e417d8f31061a09749658f6700120c0217dc5591f1a09a477482731e8a09dc12e92cb1ece121c7c583090d1e3fb4014822b05f50c267b38f8f0a963cc41868565061221bc2c64309a12620ec180c3e71ee50a5e05b80b90109095617681d28217020c12a40d382160a5c2ef80d285f705048cc923085f3173c9a186990b6d0b5e44891708583093429a42ab803e241a137c26f1bd50a867aa8f51083a3d7a14ed383173d01061f883eb0006010416383ef00a612447508f451f1e373c7c984731f150a5e37c8c01021509560f586f914a63054085417782ee321a0fbc935249907563d792e88357424c08f8cad24cd06961cd81a504a905ee53b85cf14e5059e10e8538822f4b5408b41658522405a0afc23b03564f3c2a1829d23f9054629e81f9040205e424c829d06f103b65e48a8106922eea02dc15f045603b401481d500b60c6c88d8a7e80b700a419b816503aa057c02d815111f603b4309945904f208e40b38349173605ec3e59183089a2eea0bdcf0526c9059e0418a1b15162f5c5e28b9f1aaa085439e90710ff2428c8c1844d179103b60bd80ed1ec2016c0bd81670d323d720bdc0ed00b6059c0af81510052075447d8083063607dc0bd82ab288e00f42568189052e1a646e983f51f1d0a5e6eb83f51f2508467d286991f4107de96a944718be0ac434c8fa482cf07540b2802903ee0c6c0b3896483ef07dc10842579d42373c7c98f8f1ee60624016854921a508460af805b01da0544185825d0bfe3d847ae8e990a4621d443b880f0fce1ccc1a78f5103120fc46e541f7866e05940a8816920b507560a8805b29624f720bdcf0f0d323c4a0a8c05b0c2611340b2808313d6034c071802902a21be405c851882a31d2438240ed82ca016c04180ed02a21be44f586130c221cd44dd844d01a602e48f092ae82a305440b48337060205949f5415180b64af40a8416787120dec1a48c3282a30cdc0af802902ca0bfc0bd822d0ab20cc419786152ae600e41258fed065a24aa076c0ed0cbe19bc3e340ed860e059c076815f02ca00a40e18559045a4bbc0a8416782be05942f5816681db17b42f585f102be059402d80290ab2150c7f6865f269a03b415086f90e42184c2b690611abd059e07685590f8d03b6299865f01d9059602d83371909057e19b805b190a006c19b805b10e2057c165816506660facaa24165866e21c40af801b059600a49b5805b04fe020c22982010d66299c07084d502d2127c0ea80ab02c9057e02d861307d6016c95e8167066e020c438802902be07dc01f809f0c2a205c17f83a705c6081c70d8fcc83ef016c0418453003600a415d83e9118222fc13280b91c7217547e6415f82a6016ca588167066e21c40af88c7010607dc01f8233018a094460541f7a156240424e416780b621c40af94b127ba4c1c30983eb010607da0afc871066e00a40af83e90f7e059c02d808329624f7486481f797be054a0b3c5f1010619d406d81f70ad905962298fcd0e7614620afc24d0be208cc1188535104a227c33a817702be0bac043c0871299016e01483370b4e006c1f782cb00b6168c4388165046608c40b385f1049a209444f853502ee0bac04382fb0ce9059e0b2808307de0cdc2d185a710e2006c165857304ae231c1088167057508462d3801b066e0b2c2b9823321ea42b438b4167874e3f9a0b2c5a7066e168c438801b07de0b2c2b981650be217ac46385550a8505962d3833700360fbc165857302ca095c00a90b282cb169c19b85a300360fbc165887102ca016c19483f30d1606cc26a8f8d0942360a0b2c5a70b46016c04181650cea036c0fb8166840f559453b834916f907de01481f70e92270a0fbc453015614620b2c5a70b4621c41f7816503ee4f7430790c9246105962d3801b066e168c438805b07de0b2c2b987150b820b5c4ea82a5002e42ca02dc5a3066e169c00d83ef059621c4a7b805b07e6244a02dc16502be169c41282fd00b507ee0b8939683e71bd437b81f682f709240bd41eb93062a3c97841d7a4661e820cec0b714ad051e7c782651b9d044e535833b16ad03be2d18003190902763a086a2810f2cf40e9407f8e8201c41a588b3251500ee0708518805301fc01d8029060a1f443df86630cda0bfc04384d480ff00a4336819d058200a4331807f06a2027418093ea813b0d44089920f03d600a203fc0030052198c04e803b0df2075c0a3811300fe00fc4d9409d8052027436780ee813b000c089920f0052027418381eb85fe55cc198409d8052198c01d809d22360dec85a81eb28f243fa0f5d4a32891027600181eb028e00a43318113007601fc0f9823903f631dc04e830705f635720fdc0ab021627ac3fb87450a32036c9ae89f083e7198c05589bd185a042c3fb87450a32))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc83f865684ef36a46c58e0a84eb0e6c13f426d843e087451f426b8f5a43445cb422581060354001803f01064dbc020822484af2e645d0837f1735089602d93aa840700547a141e18e7e3b0a0bec17d15e1032613180c88023152400841c58aaa0a7a054c493015106de3a3876e83570eac27d41a780060b02053c413014d06860d38bb081530804054419399862dba0c7c887218d062e74793fa81f323946cc81e711b2215a004c00901f2062a004c1a103562d0c5bd8009051a42d4a5088708013063c0048b91141203e47ee8ae2801306ac5a18b7b031e2e4407c8ae3042606840db8ee50ff2428c3fe884501b247245a985e100120b140e2823906b24e2ca5083250d12489c466400981b247245a987fd0fba20040db8b7b072229d413d90cb222a52840c982db16c20c5c0b78008838b0364162920504722dfc65c953b2a7a2d841e091d1171506de19b8871036b5044a5086890d0a23320d5c18f16262e4407c8ae3042606ac430851c8357200c8588b7a83432db45bd80f9225e2b8a0c7c1a10e9a03e45718a7516f606ac5c2913116da063c36788430cd642d443894a1052a27420d5cb7b0e921d3407c8ae3042611443368b8f031e147c3cb8b6c834303e45718b43225a2dea07ccb7b01f22d0c0148c71172903e65bd802903422d4c07c911a83432dec10f81a1172200a408d8b9481f3556c09c91f105de03e47e28fe883432dec02d90b483172b8c5bd820b172905661c682130ba21124386955c82ab34ec0e0414783460ba444d413b87d60002089c7cf27c103de29b84131c2d03a62e783b481cb0fd400040778cf645c2039c6952a062d72027cd531ed9013654e811316c9012e2f885ed0bde09b4a0e40318e861cfc5e14009857e07b2000c04b00020f9413b400180963d9c00083071f26000c7a280310012373c6828f73009a09ac774818b01ed01367b9804f1f1a123c00083071f26012c7b385510012373c0018f4502763e3c23184b308f64d4c6fe4001809e3e342478ea1006200240008f4500ee11f42618f730966373c0c4802d04ba06ac3b881c50eaa09ac43d8ee8800300c400482751f1e0004025c491009d00c67c6804b00620fbc02793530281012e01883ef1ece01cc241804f1d423e342458f930c5a1abc2a981b6806300c47c7800907b60002018c0311f1e00246e7804d060a012c1328f44809b3a840398f9303c2243a025c073006200246e78f8f1ee63a840168483009e341418285591e8a07140c487ad09661dd419c847d0f16048479881551eae06e4718804b20c60c340268ee88063000c7c783071f2615240398483009e00246e78f4500623dcc0728463044a3cc2018c0431f1e120c02780311f1903961838f930c463e3c34c80090a92373c7b9801110e621b43268f570dd23e42039c00900e63a840748f8f04ee000c1ed83071e8a080c7c982fd028e1a6407286231e6103a60048dcf00e63a841f78f67005e0c1c7c982fd1eae3cc47c886e907ad01ce0048dcf00e606240018f4480e706d43c580091b9e00b403982ff02b2049c79840738012373c0168f930292078407488110ef2201c3aa80011f1e0f947b9805100e6000c0d04225896611f20d0c04f1f263d9c0048dcf07ca3dcc02881b50f1621b401684571a0a3d142558005024a048c107822506de41e439b869103420f1c07180b70f3d068622b81a10979089602885290c3a4b441e484bd01c64c9a0f0cf9300120f6c00183ef1e8a3e3c0a3869904ad06d640687750012373c01681b51f2603a41ed80031ee63d143d681e081d303a47b341b58eea013c249862d0ab23e340da82770d5e06de33888eb08d506d61828f450012373c1f783db1f1e1eb47b9404f809e06d47c984a11f1906d631e804f001206dc0008f8f036a3a842518f8c836f31b4027c04f1f2606dc7508009044a3e2c7b3848500023e3c1818f451b9e00bc31083e51ee603a46f988071022047c3bc8923245e03da112c1b700a63a820dbc04f044a0fbc0da404f9f16013c1838ea1090e06da027c003009e3e2c0048dcf1e8a051c18386af07de3a847b3818905fe0c1c7508f451e621894659830b0681013e02783071d4109de00480011f1d08960048f8f1a320002027cf8b025200246e7802d00063d140c481590f121dcc1128f8f245a4c4c0278f66844b00241f281ab8356373a0f0c3ef1f1d06de68c8f6680133fcc1f88f45036e3a847b383f91f1e078479880091f261a6498d4009836e3a840f083f91f1e006c7b3803504ba0bec00441e183c20bfc7c941e19ece06dc75083f91f1e00d424581e1001106de0db83071f2506de1fc8f8f003608941398ee91e8a25f407bc2fd1e6100060008003036d00062bf83fb1ece120c0008ea100860c1c7c984851f1a3e2c0018031898604ec23d84951e623e4c2bf8f4512fa3ba449f80f707ba163c26a40018afe0fec6e78f670916121c7c98f8b060a00c47a28145028e3cc40268001061a3ba20dbc57f1e8a373c7b38147005e00267b381b71d42000c7a281fd1f260bfc7988127245a373c00d822500123ba20fec69903f906de7b3854b077a203443682fd060e3cc47c98623000631a47a241b587f23e4c0018f671f16121c0948dcf09563d120d5d3131ee501de12e80091dd209ac0268f8f1b9e06240168f31024e346424181590f12) (ReplayFast.packedGroup 6 0x4fe2e78bac822f0304063810f031e020c03c802903a210d40b681790f5e2eb42e7818f00ca06cc1f58fef022e29fc5428a7b1baa3dbc754867d2302054208bcfef05c901267f781d9014200a4032818f0106031c060813f022e01240508fef03420b940e88f9c83430fac7b78fef1baa04fc06080c7021e00a4032818f044206cc334934d086605e40d08ea903a21c6c81382a683430544241848708363e5a0a8c101133e0012024c0a1009204fe7af8029010606ea024c0c1018e00a4032818f0106012408bc0fb117a0c74a51833b0712542439785d31839012606080c7021e00a40328fef1f3a37540d981d1086a3aa417281790f5e19a46cb89970a0e24442418049064102860c780a1027e07d408b413f831e020c03c80291e9a04862e78adc822f00a41848f4c81e3020c169807907d640fc819844f1c820ff410c90b521724d8c5dd40a18142063c1108fef010600a407881170346076464c839d018e0f149ea932105d20544167875107ed03c601480a100ca063c7f7808301e24a0c7a680c101f623ec09083c31a7a25da090c0c7044209bc12282ab065902860c7822103660fac7f781a104f208b405080f1287609147a68f3f0e3634bc2a78e97024204fc6cf85408143063c1108fef022e068c0ec8399021e3264210869b014106860c7806500520d647a641879c8a245a032c18f0006019404180291e9a42d418e9348819327141bf804c80eb0b447f780631ad6134c288807506a63d241f582b51d9101d61688fef00c635ac269851107be113c115868f000601d41a88f490666271203ac51128620fac7f78083020202546e88f6b1e9200bc4e28a6f16ba173c8bf83bb00ea40da031c68f07d63fbc08083df00c637547b7802f06b5018e0c380c9023a0304087844f04420fac0318cfb0341018e0318399086a429c15341a185a203240c383090106192c45e82190a422154851811d0182031c08784d109a6113c110823907d6227c6978ca9027a04fc0e995290cca1ac432c86ad0d4e141c2338237065e03dc7fd81a10aee12ec8c18257069a4eac2e985d512b50c26041830886b73e846ea8f7b182e01d419cc33900063d320c3c2d10d1e0fac7f7810107be134c0b885111f363dac7ce8f770a8e00bc03a826500063d22064c2d10d1e0fac7f7810104fe061c0648359810603ea064cfa11baa3bb40648f6e86a33fbc4d18fcf20ae0994705434d97e617445f743418106297c52b83b714b10ce67d082651ba90c260dd830900f10826104847e81db0a740ae80ec80631d1c0188bc48667173c0674331a7321dac03a432f8812104c20b899106e10cb6322889f02ad05ae0b59443207a13520cac13103290cae34886970d322202179c08f05e50c968cf925d22e10c560418079165a0e1c627430b81c245ea184c5cf22362f1a180cb9b17822eec9098bae85470cec58541ed83da1f2c164427d8b9e462a0fdcd0716e102d61f9800080fb02d46208c5700fa02541a390b4816b07ec5928c41223642d41c583370bce316203ec30118b207ec592807d148608ac03c80b518820a8c62a86cd12b209f2180c1fb164a01f4521822b01f201e213ecc5703f62c9403e8a43045601e462083870e8652ec4008f0500fa290c0fd8b25041e147a0fdcac500fa290c10a8029188231648fa830b10c20e8c03c407d8612310418a822100fa0c040fd89a100f24d4413e80eb18a50c565628309061601e462089a1068a0d2404a8c570b52272c4d1950b1f390c2e1808309a16a310213ecac50692315c10b833705ce00a46158c5906f609f44eb87f921461fa4161836704720b6c4d84303a6c21f3a180cc41158a0d1417dc22b012907ee03281fa821b173408642f38b9e166c1444283889a00020b8c5111ba1050e52b8bcb14990256141809500f231c45bc4095812a446c5bc40cd819a0314654409585e62b841418b7906fe2dac0b8814705d22d444cb827b0286281c070828314e618dc85a8855066e428c04a88e085e70bcc141cb79172600a45708a7305062e0c898912d216a2dac5a08337036a2d7a179c20b16f1050e5bc814317060a0ea1c84d31b1d05c65af94388287050c3a490b5066e2d7c0fd8ae1226244345b5885910aa4e7c422884902e22e220fdc029172631c40c78b4082e3050c0b88749226207ec8b18b6b171a1b645af424d802a0074126886282eb34b414140bd81b219b405e407980f206cc0ba40799786021485a802917aa01e45e9833715120d145a0833b17520b9cab68bb485cf238417493dd049641a436b88e680f302141738a89095221844018079178505d65e1911b02ea42d2177d1e11cc10b9e0148bd482eb2f0c4c2817505ce4e342a242e783f22a241a4833b17a61bbc5d440e9841e02dc07442bf857e021459b911b216a0df40fb8b351d02335a170c73b0d8e49d215fc0850426143415f8a0301062d0485c886110062cdc85a91ad066e0fa466b8b350d02504215fc2bf0a110b162f181e922f50b060f485e283f70ffc38581fa857f0404042857d057e1d2459b42bf82022cfc10989371272147c42d907f020e041495780db01be038406e800716722cc42fd8001057e0ff42268a00857f084c28f8857104e215442481991152120c02b8427085604a42a782f28307384c0c18e3a853f435423e8914852b365448b903f01c2)) (q (ReplayFast.packedGroup 6 0x28410840cf889e018c02c828101a613fc63f848f0092165c16883df019e03c2080c44f00c6016414080d309fe31fc24780490b2e0b441ef80cf007e03c606586a100c6020c02c82d107e60fac7f78d8f0ba61b8420f9421134a11cc56540d3809201642cb806305a20f7c14080cf03a6113c1f58d5b0e2a034c01f80cb01e254fc0a940f189aa0f7c16c8d39119221c43b182d281a70124284844f00c608dc298853301a6043c08a92891a6239cc104803681a7018c02c82d1019615b422783eb1c95033e02184a302d5032e04183f307d601e41f481870195027627482d880c70fcc03140658ba618ba031cfef00c6000c13c406380b20b441f58049089e018c0498e4a80c70164031822f00ca027400187b909aa0a0425181d2813b0164a50824b0f6223ec116822b089e036402482ed0652150c39185c5232e10442b680850602446c85a90db0692520a032c22d0456000c024809d0216019422783eb012603063b18e40813b016422780d900920fac493954d1c95019622783eb01e24eac0878115096d018e116822b0006012402c9431089e097406c863d0cda198c17f830709aa1ee403189272a9a1d8c22783eb0106034c720406380b201247f780830202042c97e80631d2e4454a958f411e96372463b8a7d176a2edc5d78585005a0cc2031cd9b21ae4dd40f790490a6e24ba02cc0590456012404e806301820194024809d00c62b94a1880c100b204745b78ad900eb1afca1e406595ca50c408d8ad480c701942bf806280cb01d403240638006027403180492862030402c80cf16de04740e68b54819f0274031806516fa030402c8fef0b722d540678681049a05dc40c80bb05d61f240d382ba80c7082c6cc885b10fe01940608745013a113c5b885df0b9e018c302406580920274060811700122df456d813f00ca29b49b28855109250c42278b710bbe3c9417c8b770db22dba032c00914da4d9442b887d02a21c2c33b8b75099e2dcc2e7806482a329b44a18945286204046c38b73080a4ffa09fca6d26ca2164450887116b21f8433c93a905b60d7c34f4117813a3f3404e80090092446c1c594a31499033e4e2839e8183020c02c82fb013b01640248fef010602740608117189e2af458f8d9910b221543ee87e9019e04fc611828d02724d1416d82e904720c5c607413f82aa51ba067c25d01060cdc0678d8f0d0209340bb88190dde0b6c1b48c22822f04fc0608083013a192c024943100b23fbc28f839f10aa1fa408b413f8182016404e804901062c4408ed1c9051a1b4c11987ce822f09740418337019e363c1a28681049a297c567817710321bbc16d8aae8183020c04e864b009250c402c844f0182045c85a911b22aa04744b441178a3e455442d85df10fe0a6c61d40c180923fbc06090b5022e0994269817081833fbc2bf83390182018c075c5cf18a10306041809d0c960164024868f0b12030407581170696295c6cc885b10fe173c3068605155604762ec91c881d703042c48049286203ac2d6915481d750c42278341272a45542ef8ab481830124ab28589286242d48aa85ad1581027602480c101d6047485a87452862147c42c885b114221fc09f809d02362fc204ec589013a1c3c383413f98a207845f9411d80920304075811728621d1428f885b10fe04741a5900b0236314208eca9303c22afa08bc347068a3b4488d40eb809204740758345022e2a6c1058a5081d704740249431018204fc2f081512ace178419b94310e8a09744e28b23184e1a040cb844f187603ac3c0851e82a304fc08e83370182097402c804902b22714340815082b350c408d413f823a0cdc0249431018201641f58fef15f22fcc549833f17b21a0409f8be102a30a4c17482310c2904fe6cc885710fa42741c2860d03821afc0cb84391332417c2e580ab0a7e1d7c433411d818242d422780492862045c5f98b2917d1045e0608745009250c428f885b10fe018c84a40c18182031e1f980748183113c041825d00920fac6c780c1018e045c5f78b1f186e211c1fe800311ea3f0c36a81c11845045e9ca94a31655031e62794a318b903060418a5f159e4e5455e40638afe01d202cc063023a01240419431018e05641c68d99022e215c8968c230f86030494c80591282311a063d431010631c458f95670bbe04fa031c06300920544063816d14c6340c59140c78106031c627416d809250c408e80830c96148443088032162020c2278c3b063a1c220a8c1f722362df208ec063023a2d145e38d031519047602480851b3221844018ed50426020c03c95670bbe054208bc60d1b32215c84e919b055e51ba031c04900c6045c08e943102da062c896948d216a17845d688fb1741062e024943100c6045c08e816d14c6528c5978357031643cc580418b94c623ec1518f4c82db05b40428389031505b61c5818a823b020c32594310a3e523442b870d0bbe21f408e813f0de205462278bba827f113c58b411d889e30ea08bc08300f201240638b1f189e366442b87c3056d031e041807918e2045a031c0490106018c03c80c1018e045e18a911a818f020c2ea80788183020c18e40638ba6173c45e8bc729464a4c2d480628093000c02440a18ba6032a032c6470dd501260508049023a031c06081171f3a063c04180790052019445e80fb027e1cbc94985cf09d9) (ReplayFast.packedGroup 6 0x1db40238ea900aa37540c4802d07b63dec989877910ee00441638fa480ab006c1f88f6f1d520fe47d08c17014e3e9401a827304d23d3477683f507ce3dec02a87b3101e030c1de405580aa0bfc79c40a78e6620243ad801b04e609a47a68d111dd900ce01980b51f4100ce00580a701863dbc01981531d920f7c7bd810b00a210bc429881b0ef2032c0e38f97090a0c1c7d240cb9d524f7c3d683051e9900ce0058483005e0ea401e82371d524f7c7ce8f11090e0f7c1138f9702163dec01982ff085e01447c38f391aa6025c09393008187120c7b781411cce3e3401e803f1d520a1424380291f2e139428340a780163dbc034800107be0fcc25780a3885e042a02dc231046609442a1401d88ee13141bb400b803a002c02d82eb0e2d016e30983eb003a002c0a9401d8506000c00e876300160aea025c3171955007605a801d0f7e0394165804b0c22028c005874f00b64542051c0a3001615b2051c2830ec5028606f81088017002c1fa861307f2002e001800a80c7072c11081b106fe0702005c0ef0015016e00e83e8801702d402082cb0472018c24185ff0506028402d8dc91e7e3d347a58f410a9e0124403880b08521d543f1822505720aa477f8f3d083a16d400594d32a560bfc7a7405ba57a52c406c80ab003a016c10980a30c221cd411d8193037e446c0fd40a3803a41ca031c04100c603642888063054e024e01f828480c7016c7a480c300b637241418f3f005e3d340d980d904b63a5c79e93ab1ce600cc65d8f4705f63d3a00ec01d0456089200ec15d003a0a0c0318763116e099c8a8801d0506018c3b188b70486099c0ae814b0b4e550c95e94b100b6246406580fe80c705740a9401d8006471404989f9014e169c95e94b1238a0a0c07680290e9a164c155823f0812018c00e80a320da08240ab817f09aa1d340ee86fe81db47141f583210e9e0a0c3b183fd13f2029c11c9151045615b4076432182ba454402d89f90b4e029ca5891c505061844a0e801d20da028c00b92bd00c610241908209064e08bc2d38611115620c423843219a323c9a142c09f01a105761f591c4801716d4142828902ba002c4294317a0ca09da18ac5f30b890c4e8f384bc862316248ce90b90e1e13ca187c677097e07a416c41dd83ba196a186d22501290a7e86c829e861303cc79e405584c20152060c20f0181018e20980628603154480740318bfe00c2173c35505cd080e00e8202815307c405442d78fee0b5a039c33700e50bee2a68ab285f30aa4a84420d932e0832176c48b095503de29880f685d702d41f5861285d3122c48f41ff83fe23b2172c5cf157907b61cb8311062607b216cd57d025d05be45481e70a3102469b2885911421f743a0834302de35140488361256d0b4e31586d70a850b3e2ff85cf02163e4206bc0d71d2d0ade1cb80e10f09064e4388a2b0325071e2728d2b093614f42638d651b26071c1d840838052035200fc01f0105096e00f825a84db007c1364295803e0a520b1c01f02c5046600f8118856b007c1d3403d803e00f20e5c01f03950abe00f8f748557007c1e942a3803e26ea14dc01f20390a4e00f8b4c8503007c1ec426f803e27f212cc01f1435094e00f89f4848b007c1c14241803e365211dc01f08a508de00f8bde8447007c9b74221803e1e42109c01f25f1084600f8c8c81a3007c06840d5803e0352104c01f044507de00f89ee83eb007c46f41ef803e23720ecc01f1409074600f8a16839b007c4f441c1803e284a0ddc01f146506c600f8a10835b007c51741a1803e28d20c7c01f1419062e00f8a26830f007c50f417d803e27ca0bbc01f148905c600f8a3882db007c51e416b803e28920b2c01f1415056600f8a4a82ab007c5144151803e27ea0a1c01f13fd04fe00f89e4826b007c523411d803e292208dc01f1445045e00f89ec822b007c51d410f803e28fa085c01f08a9040600f8a4081e73d741328dca81e3514c5f74055861a015412040d9816a258a069c345229d033e1ca84a109d5032e11d8783145636145d540c782862c542fe40c3816a184a060c0b7244502f60708713217e1f341878884814f169c13c40a187ce0f6c9d382ca813b08b43914083945a290419d89f2803f007c0004063814e3bba02ec0291641016647b870d2acd012601783bc803f000c02c80830cc619b43358063003e13548559539019621c4350401f80b2020c336866309aa113c03180d92a7221c4024801f04a6096429b805d299e027200fc04901060164336866309aa54e4118865d0cd6018c00f80c10dea1bdc05e8165197902761f588f480930164041866d0cc613541ef8fef0ace016404183df0cda198c26a83f301b21a1c166866b04620bfc04e80490142016404186630cda1354a9c80c180b2018c0418663201102864df86f70a1211e40d684c9098a13f4a788d7c813b0c1c041409387d6054a041c00307d6020c2278093013a030415d409d87d601642cb8083018e0a04049844f046201247f7810f022a030c09a81d3027a009c04e84d509fe10549d5409d899e05f40bc8509013a0e62049c44f0106031c03182b507e60fac7f780931cde1b8407986990011024e1f58e6f2841020e031808300b20b441f980d900920fac227828101a613fc63f8101046e14bc06781150126553494488ff036209fc04a80092756))) (q (q (ReplayFast.packedGroup 6 0x10e014810d0552035428486cd00523b04154856d05fa010ca7294432539043601482a90106035400883eb010f060c1588dfe810700a415480d500db04ec0a040638552020a00fc029003e3144014801f068a0024008816d04562f5a00fc01f00c6021c0148337011204d410a801100da2df48b891f317e603340a1803680db00a403640878052018c4e2806d802208ac0a18bc680c70d1419d833700c601b40088029138a08ac2e98bac80db018c00f87490022021c2e9806c810f00a4115895512ae03345aa82d7010d033610180cd05760a4414781a7046608c466d4087857a00ec09d80ab046901b600f82150e92148442d907f10aa428c88d801100522d1417388fb04ae0384a898805021a0b22031c029012a021c173806d04561c4403c401f805205640148101216a00a4080801f22360d140b2822b05ce018a0bcc13b1d91036601480d882ef173c008404d809a0002033cd6900cd002e005830c81e3002c078407d801601f204ac00b012901e6005807882db002c17c4163801605ea0aec00b038903ee00580fa82af002ca85414b80160a4a0a2c00b0501050e005831c827b002c6c7413780164dc209ac00b0c95049600593408247002c3a8411d801607da08dc00b17dd042e0058a9681eb002c61b40ef80162b32076c00b02d90366005814281a3002c58f40cb8016303a062c00b1899030e0058c46814f002c09a40a38016047204fc00b0235026e0058afc8133002c5ee409780162af2049c00b159d02260058c4e810f002c60e406d801630c202ac00b18050136005810b0052024c02a804d03e601b429b856f199a02242b682bb010d022602a86f529d23f7a043c27f00520afc001920080db156401486f7009a0dcc2a1840d0e61015637b86f5047e19b4166802900162a7c085404d801610f4085403780164d22012c23718c90016002803f004a19b49e2802901a20264142800b0082015201ac00b055d00161158004804f002c1728ac0801b002c08540058082013401282b9007e00f400280f5001a3a92002c037009a004401282b9007e021c0028f71083a3e24006c0a70001001601f804d002200dc00686e90006009c15482b9004a0014062809f010e00d4286400581a206cc2418f3f040e149c44b878d000a062400d8dcc806b002c7818f65012e00442da8cf70dd2120c26b9231021610bc2058823103e204c3e0886d10f20a246bc852729a60d942f0832b00d9009e0088037009a0034374854d05520ae40128087090600fc01a809b083a000405180a71a02009c28080d101120ef440a821b2202201c30f84291af2000c2f0832b2755009e01f82b9004a013401b800d010e004400080a7083a00d401380c50a19009e00580d1036607240e7810b05f63e040a28d9d004e05e413882b509ed029e04f9535050a4a1428081cf087e424409e84350a7a1ebc17a40a39e0e027ca9a8285250a06cc28082fb087e3c2c0ea8434813714ac10d40878016006c2418fe71ed63e341ef80a307a901b617b8f3e801b004401282b905523d840368f5d07de000c79e8f01007a3a6424183f91ea233cc0558dcb0312153402482ed05d2201c007800d024604942148d7905ba038410781d680db004415c8f011ec200f474c802500823d44399880700023d6c2478f5907be1eec2b18f52809b00dc01e81d2806f00dc012803f050a128425282a6806f009401f865f0cce0bfc1828559057200f401b84a10099014e0058d8f0b9e081c568404d8cce002c00882a31e92363c11d85cf2172192c1038fcd23e6402a01bd017202a067c1008086804b0ae402980250052156401f80011a320a14065402580da014c01292ed2462002c029802500da0bfc2ac82b9007e00dc06289970392073c08585070db6461417f80b507be1ac435686a70c2a15641158659034a20cc23c402580a6009415c803d1a320bfc2ac804c80db014c17f80250022156415c803f007a0aa48b7806d009b52d418280a90c6a4bbca81822b013601347a4406d813e141c10680d109ca06cc7e080a7018601b41ae80d8814f029c78140d9801602ac61881bb0e76000428c906101b6038433a8be281870364796406d80da029c061835d01b33ccc2438e94818702ac2e781a100020b6466a906101b619d45f340a79e16121c743406d9e063cb47b4835d032a1f4c3f985cf071d00960368011057202ac012406d80da00fc014828480db01b400882b90156029a036c0c300da014c2ac82b9007e032e15380378016144428481370dea042c1088213006e0c54507862d10660efa061c06d2461029e014802580160092029c00b00220ae405580530052029c012c07d02c60004085918519aa0092053c00b00a634640628029057200fc01e94b7128e141c6968eb52462042c18a823303a6000c41f934f04a20c8a029cd1900a60ae405380c305c605dc564822b188a006c5c3800301a5030e15c8053014e00fc142850f1db60a82053c03f278a01b40558211050a084c77888ff05420094005807d19aa09ba029c00b007e014c9e2806d01a20a1404c8055855e48c2029cd19007a3582027c00b07be042c7b1842f07e6013a023c0110846054c0e38e32802300cc6ea83f1002200f40a0803307ea3752019c01100a600ca008c00300aa37547a6801104ca3e841f78032802301546ea8f4d0066) (ReplayFast.packedGroup 6 0x20402283ed07820f341e78233014a0b3412a8542805b250c04a81d9128a40e45a5807516ca45c442a884924f60ff4352819710b641fc42b909d10b22114032873f018255ec04181bd08062dc401680df02520fb423283c1079a32d203ac08100ee0102034c081012a076410e804100ee2d9403a8081008201a403bc0810552250c4a281d9012a0a3403b8b4a8103005459b4075805201d45be406996ca02540ec8745091a2b6a032c00900ae0b445be405782ee0252017c02f0de501361518a6d06222afa018c25922e23c1412c86f900f200c447d80eb0539012667e8302800f001c00c402f83be2222003c0f3000e02e401781771519001e00a80f3043a23e40178a8d0b9e47d43a9885910ae29e44228827085a10ac1fe8049085e0fb41e083cd150a49cc02c956703d2037406f85510e1e17742ed84c12106001c0434049805e0b3c546402f80521d14079829701aa0004006802f00ae173c2e685d3151a0214543903911ae29e442b80fd104e0b4454580f907fa109c02480d501e60a5c04284cf15060194026847509e2082414c404d890e26e40268e7680cb05bc07940498772003421d842f09aa120c27f8e6301ca0fcc13b8e7d201a012202bc0f3052e000400680e700ae021453c88d7023203f442b882708560ff401a405781e6015c85b806880af000400680f301ce2944478842f043a1d148b88065210a55e428c885910ae1c3c2ee85db03d2037406f8007108a209c216842b0a960ff404383ed07820f342608a5c805f03cc14b821d0e8a45c442a885710b62124413907f10fe015c04288f111e6174c03290850c12041c216854b005e1c342ee85db03ce037406f808109c1015e079917110ae209c14b8cd50e8a066445480110b9e174c5468a7905a22a2c07c83fd00ae109a07cc5d301e60a5c000800d043a0fb41e083cd061e2a1202bc5cd22e22154424841d2802015a079c11701e603e407f40f381e60b440be40ff822e08ec85a40f981f204fc896822b039903e6079802902f903ce0bb811c803f528c00f40eb8bc21f2c44488850c1608e42bf80e981ca09e201fd0b910aa428c78288610bc252348aa874519aa0c2c8f990bd110a0bcc1b18365056e053401f81850d260d3c7388d46817b09ec02040a180d60282041c0b70a3101ce22c81e480d31d1410e91712af2462c05c908510b2215442b886124061c3c38685df0bba176c28c87e910921f0c41381e703d2037406f8007085610b41d6854b0106021c270840b12be208c11e80690f460b7c36180730c4d021e1d680810816257c409823d100e1e8c23083bc8107089c159408188d2201c1de845f08ba4332039c54b075a01cc03482b3044e0d7400980810816207c409886d100e0c04399813281031384234888f060101ce411889908160c0427040698f820a2c15940638e8e1784040888504ca1eaa02fc0e51b91010e00d8dc88083001415d401d8082314408780c5003a2c84021927717e1010e0208c51021e031400e8b2101f22f140748d29184900760208c5104da031407590b910ae216c413887d10fe238c5f8801d0a0241340068043015610ac1fe81a907da46bc1e88c251f8a110c5e24043985e0076062810f0082314413690b910b621fc4718bf110ae209c07581230e8a310c0218c3901fa17ec46883fd081e41dc8288bc51a52309435f88f70916121426a801d20a611b4769405d91a610aa021c0c5008209b485c885b10fe03ac3a2859c8083017406280411886043c81c8bf1008634a4612810f016e031413690b910ae42740cb948b157d010e08780b7018a09b485c885b20fe215c413874509ae26d45e28107210603040b785750ba6037406f802d029e176c4af842a808313fc392403f8bc203841cb81ed0179006600a8078802f36040e940158032005c01e81790946005c17e8337060e04ec01e80150022018c26a87b90385005e00b801980061a8411b8c76802f02d40088019055a005c01f82a90082088c11b8f03083a3c1a00cc01900223a647a980e51eba151c6e580f300d100661ef8000802f004400c801707be01b200cc0110086017c00c8073056239946d040738032372c1f880fe8033004400c808300e63d72041c0190022317c039c54700d3174c13540439d320ac4709401980d2279c07940179c5a0ac47a9401581ca010c15480110ada0bfc35886a10ab20c1c05a80870f7e54dc00a8017003201cc13f85d3012901ce32c8667016a0aa46b7811303fe14dc2bd8319054a539433084d10106060403982b11f81021e021856d060e02d4358825d04f2021c7848124810f15b402186b10d4202d4347801103fe15ec04182b1205e3d746e58e991ea6151c9704043808604ec008806309a6055a041c04305fe389409d83071c2638a42b68559016a38dc2a38e2b1b2238d40418e33090e0ef409388071022047c3c781950702056a041c4a1015218b438084d1141e1b8c14f8023115a0e52031c063010e2144242804702f1018e71d82b11ec1010e0418d1900862fdc001804300c60aa42b6810d219239a2086c04300521b3c9078971226a1a845158a5281071c94021c0290552020c06a80110086120c33684ff0006134c1f584a307e636442e9915102a6319409e8d6904ba306c0fe88be8087004408680430ba601f2086c029055203540268d1902a5)) (q (ReplayFast.packedGroup 6 0xf40198c1709460bf4608822901ca011c21186251b4238b42b180510d1a171c2da807d1c421214183802480673db42118e36805f05845de402d836a29aa013c13b22a1007e09e800b0052004402985cf003d00760a58010801f03ec008400b80160b4400e400b8016134c00e400b809a04d401394310a3a216c83f802d001e2c8c622800b1581003e013800f026a50c428e885b20fe00b4026802f163a30fc0058aba805f013409a80272862003c28e885b20fe00b40198b1900760ff401b802e80771af427181e728d2295a01bd4310a3a03448f98af907da0f0403983cd163500ce09a802728621474026885b20fe21643c9802d006601f455b807128d2420c0f4818d0372173c94c4033826a009ca18851d10aa212483a83fd28fe013442d907f105600b48c8845f0016025c48191f300662ae455a8a93079a0fb2019d2af266a328c6688407016206aa005c071058a0b040054027804e00cc0804027804e003c016801522e2215442d882b109241fc0198bc70076312c0b98c3b11a6087409a927b184e51ec56086bb28d2079c271403382ee009e00781350112030c01383fd01da00b40199087012d00ce0558060804f03b410e91f510b641fc42a88492366079c0058096801f009c02d800f01da173c019400f801e009c09a821d00ba00cc290885b20fe00dc097405d804e00b4038805b001e04d40df8097156a45c442b88270b9e017202dc027005a04040388ac0806f0384078400f805a003c01b803b826a02240808bf31d6645c201bc027006600dc2e780ec806f009c0078033005a01c404b8135043a14848f980f0801f003c013802d009a01c40ce400f804e00ac0168015006e0a8c07981c1020234a40d686bf01da07bc0fa81b301564edc2e7956710aa2184a4a88f70bb617743f48587185e05c432190430f4a1dec3ec80bf001e022c046808f2a4e31e41b64037857a00ac0558135043a01c403581030a42215442d87e910fe2b0404b8903120a29fc6948aab07261afc2e79567015a181c47b85db0bba161c6178ab70c861e943e08013050e066c3b0812b06d9009e09a801d005a0054013804d043a4cd401d8067006e01e404480f501fa4edc42c885b0f2641fc084810503d202ac034840f081a025c0c6819102920cdc19f8039019602ec9dd805a806f0074026917110b641fc08280ab10fe21643c9917b01be07a406d802d007604d499a821d016600dc02f8001001a01a41fe840f063e173c560801d03220cdc6098681049a08c440b405f8156108ca46805f0c0e1764006858700d210ec03a88530eaa201c1de800d01ca01940678e0a80cf04d499a821d01a22c5c591892522e245ec07e885b01be21fc03385cf2ace420c02c85870b06017c2ed80ab016601a41fe843b063e01bc03ac0e51bf501be429868d0eaa190c3ac403b809a004409a80e501e204eca12803a80cb039446883eb1c161394647405f81ca3812013c027009b04040bb80ec804f04d4032401d804e017c01680150e8a013410c90b910b2215442d88a10fd221fc00e8589069601fc4a9859503c24ca435181c102e205543238187022a1c2c0808029008210040a8827b035a415416d80030f71013602f8745004e00b41518abf01e6240c4828ab722e2162442d919d00f641fc2ed85dd0c82191c32480a10f4a2b040148a57010655ec05b80dd00de05bc0a78012804f0074151805f005a009c2c4834b00fe4ca42678114804f007402f802d0b1203cc8c584cf004e017c2e385cd120a240c079801d0e8200b42c482a3157245c48aa804d00f619dc42c885b0bba00a4063884520fe020cabd80b7014207a406e806f062605ba00ec2a300be00b400a810f178a2afc038801d18921d1408791712af621548f9908322f62c844248bf10156036c0f380e3187201a41fe91b324f6314490d8c2480d317ec22383ed028a0f8c56540678c0e173c080957b1645019610e82ee80bf0314076802d026e025c038800300bd01160d78d290db209d2017c0d116462c5c0178b1c806f005401b8010805b00b456d8029008a01d45be809503b245c442d887f11c602040338b4a808b076404a807507fa0c945b88b7d008a00b456d917110b621fc42b8827043a019434785cf11c610ac2128ed71d9e02ac21d8ec714da11143ca8c5b16b2057403480031db2141c25080d680eb2df403a8b77012a07648b8885b10fe2154415817311c601dc5b8407596fa01d4040cb7d005a2b6c04a81d922e2216c43f821d010201942e788e3169634a45b286bf02d2327447b4075808a02540ec917110b621fc471807500ef23445a540758b9e0034767404594da0194347807702462df4022809503b245c442d887f10ae209c42c884500ea173c47192bb16962dd407e85fb079a112c81b83fd099e05d42128b73090e40d203bc02d00522b6a03ac3c1008a10bc0328149005a2b6c04a81d922e2216c43f8857104e2df42e788e3169611141f6938907fa2d6421580ab1fa201a60ed80650d1e0cd4272949e808b0034000402d812a07648b8885b20fe00b40608b70805b01d45b28197012a07648b88857213a06f40a49039169606cc0168b7700d22dbc42c884500ca0114206807716b20244536407781fa020403b80870bee08cc2a1408780ee03f4040843b07e608cc2a1824f022101de32e8254808b) (q (ReplayFast.packedGroup 5 0x4e40144025834e00a2010c8fb0051007e15e836a803b091c014401b8536372c4b48dc880270a8c31e848300f2091437c82d10cca13441ca9171175a1aec36882d310c2496c40180130041006600180190016002400d80f30546002c45d81b6803700a400c85e105460024070801b025a526402182630ff2428c164401b81c21784031825f04c2059a00cc01d0052002400c801b0016000c00f802501e642d41688093005a4edc42d907f100900b6168809301e6038412f93b710aa428c05e82c2804b340c004401f814e034c077401d854600243a0852110c2200ca8a800a801f09fc004c01f0016085c04a802d21722154851911b001e00245b78253008209ec14690bd0051002600a801f0016085c0d9802d006e0d2488d8095003a00fc014800906760cdc01d80cd004900ee04a934d0346051c146947b11362d8c45186bb0e2a173c13e88f70afe18f416a401d805a007201bc095217221844019499001500b600f82d10012528c005401f803e0b4401b401f80760054532800b216a0cdc00f8871149a0e2c1be802d14ed00ee88d800a806f058c008403384ba00a400584d300fa1d1410f9137216a47cc1a280f28057078c0754029806600ac02780370052013201bc2d1002a00cc015803704562e8201bc05105a200f400a8033005600ec3cd86fd008e021401b82e7079500f601e805505a200f40148054807b014c04d810b0dba0054019802b007600f417382f10131014e1c582e1013d00ee0238257223600ea026c053007a3012014c0290099013e115803a8053015c027802915fe42d419b81eb036a44bc5f240578052528c5288051294600dc085911b0dfa0df419b8a8f036a2a42029c03d17e6528c54d403d807a01460238015031d013e00a8b9e807b00f45f880330056446c1c4822b173d00f601e810b2946046a01ec03d009b00ec023c033045600aa01ec21d0b9e09f485a869900b100ee00a8b9a806f005453c403384ba002c0158033006e0d140854037a16a002a019c0110b9e00dc005803300561bf41a28a9a806f0b44005802b153242d2019c00b0056027c00885cf031642d419b83470bce05aa015c033001600ac004805716aa00a456a911b216a0df419b833d169206d45a3402b801600dc56a8011012a00a4015403784160b445aa4033802a2cc2015c5cf16a9009600580c92235004e009831a804300845de401388de0cec5d1400d807a05e401e806d0946346417e803d01ca004405a8061182200340e383df045210bc4848033182e00946e68e2b009e3da47b1802b10361e6431281310ac6014400987a9015a02bc2e385c901b2028a012c0b50022) (ReplayFast.packedGroup 4 0x603940008009000a000400a800b01a60d140064005800a001a006c0050481000600180b5000200347a283eb001e008400a8018801f001400a8011292200da006c2d1000a005403c812100210006002801500f200c400280e9002a134c000800d004200740148013001d003600280010d4e0bfc16884d3045a08bc00680e900360924125809d2a06005c0f883eb040a057c7ab401b800a005400f8078802f005c35686a705fe0034125950311da07e405480f70a0e52d200bc005002a01e43a2801a80031344269801500020084007813b001a005a000c00505a2005403c8001003f09145d687390055000609d894b0b1e1344269800d01d21a04124824b013a129c0118735003652dc4a3847d08f6000400f82010069006e002801500f200ac0e84019800a40cc48b80912061003e0178005816a003401d802705a2000c26980e5000a08ac004800b0612134400d8039001e005c17f91512a06032400c802c801f009c115800b0012000c269800f008200cc85a802516b9006e013800301ca08ac004830900160014269803b05a2082400d80450a16012a01dc961004f009c1158018804f009c19b800f00762462007c0e9001d00ee0128040804f000c0028026805301240144019857a0062019c2bd006500de15e8294805b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32009 : (runProg 6 (evenMask 217) (s32009,get4 s32009 0) p32009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h46 h48 h76 h82 h88 h90 h94 h96 h100 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7734 u40 40),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4767,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1874 38),Z5506,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2860,(R Z6861 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z179,Z3826,Z179,Z179⟩,⟨Z1032,(R Z4944 u76 76),Z1032,Z1032⟩,⟨Z2135,Z6000,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z7036 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,(R Z4076 u76 76),Z353,Z353⟩,⟨(R u90 Z1324 90),Z5101,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2381,(R (R Z6369 u24 24) u88 88),Z2381,Z2381⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7400 u24 24) u88 88) u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4364,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1508,Z5293,Z1508,Z1508⟩,⟨Z2652,Z6598,Z2652,Z2652⟩,⟨Z3397,(R (R Z7540 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,Z7756,(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4806,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),(R Z5656 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u81 81),(R Z4983 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2174 108),Z6098,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3095 u44 44),(R (R (R Z7088 u24 24) u40 40) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,⟨Z1375,(R Z5146 u96 96),Z1375,Z1375⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6405 u94 94),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z7450,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4504,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5326,Z1629,Z1629⟩,⟨(R u100 Z2689 100),(R (R Z6717 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3462,(R (R (R Z7564 u24 24) u88 88) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7802 u40 40),(R u65 Z68 65)⟩,⟨Z941,(R Z4858 u96 96),Z941,Z941⟩,⟨Z2016,(R Z5735 u96 96),Z2016,Z2016⟩,⟨Z2968,Z6972,Z2968,Z2968⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨Z1148,(R (R Z5011 u76 76) u96 96),Z1148,Z1148⟩,⟨(R Z2215 u47 47),(R Z6154 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3136 63),(R Z7133 u46 46),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4208,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z5205,Z1403,Z1403⟩,⟨(R u113 Z2537 113),Z6456,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7503 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4640,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1765,(R Z5368 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6789 u46 46),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R (R Z7641 u94 94) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R Z4919 u76 76),Z979,Z979⟩,⟨Z2093,(R (R Z5898 u24 24) u88 88),Z2093,Z2093⟩,⟨Z3002,Z7000,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z4008 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),Z5070,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6294 u24 24) u88 88),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3184,(R (R Z7308 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨Z492,Z4284,Z492,Z492⟩,⟨Z1454,Z5245,Z1454,Z1454⟩,⟨(R u49 Z2596 49),(R Z6532 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1850 100),(R Z5443 u96 96),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2815 63),(R Z6814 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3579,(R Z7699 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7740,(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z4782,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1887,Z5596,Z1887,Z1887⟩,⟨(R (R Z2883 u24 24) u40 40),Z6873,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z1048,(R Z4949 u76 76),Z1048,Z1048⟩,⟨Z2146,(R Z6024 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7072,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4092 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5125,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z6376 u24 24) u40 40) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3234 63),(R (R (R Z7404 u24 24) u40 40) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,Z4440,Z579,Z579⟩,⟨Z1515,Z5300,Z1515,Z1515⟩,⟨Z2665,(R Z6632 u40 40),Z2665,Z2665⟩,⟨Z3413,(R (R Z7545 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7766 u118 118),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4827 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5686,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R Z4990 u76 76),Z1076,Z1076⟩,⟨(R u108 Z2178 108),(R (R Z6116 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3105 108),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6416,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4525 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5349,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2693 100),(R Z6727 u46 46),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3467,Z7594,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7817 u118 118),Z88⟩,⟨Z951,Z4902,Z951,Z951⟩,⟨Z2028,(R Z5745 u96 96),Z2028,Z2028⟩,⟨Z2979,(R Z6982 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z285,Z3946,Z285,Z285⟩,⟨(R Z1154 u24 24),(R Z5041 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2225 108),(R (R Z6238 u24 24) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),(R Z7145 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R u49 Z2543 49),(R Z6468 u40 40),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7508 u24 24) u46 46) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z706,Z4656,Z706,Z706⟩,⟨(R Z1788 u36 36),Z5395,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2761 38),(R (R Z6794 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3538,(R Z7650 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨(R u82 Z999 82),(R Z4924 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2102,Z5958,Z2102,Z2102⟩,⟨Z3008,(R Z7012 u46 46),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z318 15),Z4032,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1262 90),Z5075,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2328,(R Z6344 u118 118),Z2328,Z2328⟩,⟨Z3195,(R (R (R Z7313 u24 24) u40 40) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z504 90),Z4304,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1470,Z5251,Z1470,Z1470⟩,⟨(R u49 Z2608 49),Z6538,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3331,(R (R Z7525 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z735 15),(R Z4735 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),(R Z5456 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2829,(R Z6829 u94 94),Z2829,Z2829⟩,⟨Z3589,(R (R Z7708 u46 46) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z7745,(R u1 Z14 1)⟩,⟨(R u15 Z761 15),Z4787,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,(R Z5606 u96 96),Z1917,Z1917⟩,⟨(R (R Z2907 u88 88) u118 118),Z6885,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3843,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1053,(R Z4954 u76 76),Z1053,Z1053⟩,⟨(R u108 Z2164 108),(R (R Z6046 u24 24) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3075,Z7076,Z3075,Z3075⟩⟩,⟨⟨Z390,(R Z4112 u76 76),Z390,Z390⟩,⟨Z1350,Z5135,Z1350,Z1350⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z6388 u24 24) u46 46) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3243 63),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4460,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5310,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2673 u36 36),(R Z6668 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3432,(R (R (R (R Z7550 u24 24) u40 40) u88 88) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7772 u46 46),(R u1 Z40 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4842,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1989,Z5706,Z1989,Z1989⟩,⟨(R u113 Z2952 113),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨Z1096,(R Z5000 u76 76),Z1096,Z1096⟩,⟨Z2187,(R Z6126 u94 94),Z2187,Z2187⟩,⟨(R u108 Z3113 108),(R Z7116 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5193,Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6426,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z669,(R Z4536 u96 96),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5355,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),Z6738,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3503,(R Z7601 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R (R Z7832 u40 40) u118 118),(R u1 Z92 1)⟩,⟨Z963,(R Z4906 u76 76),Z963,Z963⟩,⟨Z2066,(R Z5752 u96 96),Z2066,Z2066⟩,⟨(R Z2989 u26 26),(R (R Z6990 u94 94) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),Z3980,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R Z5056 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6256,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3162 127),Z7160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z470,Z4244,Z470,Z470⟩,⟨(R u90 Z1422 90),Z5219,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2549 49),(R Z6480 u46 46),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R u100 Z1798 100),Z5410,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2768,(R (R (R Z6802 u24 24) u46 46) u88 88),Z2768,Z2768⟩,⟨Z3555,(R Z7685 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨Z1006,(R Z4930 u76 76),Z1006,Z1006⟩,⟨Z2115,(R (R Z5976 u24 24) u88 88),Z2115,Z2115⟩,⟨Z3012,(R Z7019 u40 40),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z334 79),(R Z4049 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1268 90),Z5081,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2339,(R (R Z6356 u24 24) u88 88),Z2339,Z2339⟩,⟨(R Z3201 u46 46),(R Z7343 u94 94),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R Z5260 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2623 113),(R Z6564 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R (R Z7530 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z4749 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5462 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2841 127),(R Z6841 u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3598,(R (R (R Z7714 u40 40) u46 46) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7750 u40 40) u46 46),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4794,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1922 u102 102),Z5636,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6894 u40 40),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R Z4964 u76 76),Z1063,Z1063⟩,⟨Z2168,Z6056,Z2168,Z2168⟩,⟨Z3086,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R Z402 u88 88),Z4125,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1364,(R Z5141 u96 96),Z1364,Z1364⟩,⟨(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R (R (R Z6396 u24 24) u88 88) u118 118),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48)⟩,⟨(R u127 Z3250 127),Z7444,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5315,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2682,(R Z6700 u46 46),Z2682,Z2682⟩,⟨Z3455,(R (R Z7556 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3703,(R Z7797 u40 40),(R u82 (R u65 Z64 65) 82)⟩,⟨Z917,(R Z4852 u96 96),Z917,Z917⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5730 u96 96),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3881,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u82 Z1108 82),(R (R Z5006 u76 76) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6136,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3119,(R (R Z7126 u94 94) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z440 65),Z4191,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z5200,Z1399,Z1399⟩,⟨(R u113 Z2531 113),Z6446,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R Z4552 u96 96),Z688,Z688⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,(R (R Z7614 u40 40) u46 46),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R Z7850 u46 46),(R u65 Z116 65)⟩,⟨(R Z967 u81 81),(R Z4913 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2084,Z5851,Z2084,Z2084⟩,⟨(R u90 Z2995 90),Z6995,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z299 u102 102),Z4000,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2312,(R Z6280 u46 46),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R Z7170 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4252,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5236 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6496 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3320,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u94 94),Z4700,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1845 100),(R Z5432 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2806,(R Z6807 u94 94),Z2806,Z2806⟩,⟨Z3561,(R (R Z7693 u46 46) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3810,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1021 u88 88),(R Z4937 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2130,(R Z5988 u94 94),Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z7025 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4057 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),(R Z5091 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,(R (R Z6362 u24 24) u88 88),Z2344,Z2344⟩,⟨(R Z3224 u118 118),(R Z7360 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4344,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5265 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2635 113),Z6580,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,(R (R Z7536 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),Z4756,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5488,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2850 127),Z6847,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3614,(R (R (R Z7728 u46 46) u94 94) u118 118),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7735,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4768,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1880 38),Z5507,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2870,Z6862,Z2870,Z2870⟩⟩,⟨⟨(R u100 Z180 100),Z3827,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1037,(R Z4945 u76 76),Z1037,Z1037⟩,⟨Z2136,(R Z6004 u40 40),Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z354,(R (R Z4077 u76 76) u96 96),Z354,Z354⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5115,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2384,(R (R Z6372 u24 24) u88 88),Z2384,Z2384⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7401 u24 24) u88 88),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z567,Z4368,Z567,Z567⟩,⟨Z1509,Z5295,Z1509,Z1509⟩,⟨Z2654,Z6600,Z2654,Z2654⟩,⟨Z3399,(R (R (R Z7542 u24 24) u46 46) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7757 u118 118),(R u65 Z28 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4810,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1943 38),(R Z5660 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2921 49),Z6936,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u81 81),(R Z4984 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2175 108),Z6108,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3096 u44 44),(R (R Z7089 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R Z5147 u96 96),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z6408 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7451 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5340,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2690 100),Z6718,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3463,(R (R Z7565 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3718,(R Z7804 u46 46),(R u82 (R u65 Z69 65) 82)⟩,⟨Z948,Z4886,Z948,Z948⟩,⟨Z2024,(R Z5736 u96 96),Z2024,Z2024⟩,⟨Z2971,Z6974,Z2971,Z2971⟩⟩,⟨⟨Z276,Z3894,Z276,Z276⟩,⟨(R Z1150 u24 24),(R Z5034 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2217 108),(R Z6164 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),Z7134,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4209 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,Z5206,Z1404,Z1404⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6458,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3271 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z697 u46 46),Z4644,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1782,(R Z5370 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2745 113),(R Z6791 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,Z7644,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R Z4920 u76 76),Z980,Z980⟩,⟨Z2095,Z5918,Z2095,Z2095⟩,⟨(R u90 Z3004 90),(R Z7005 u46 46),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1257 u26 26),Z5071,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6298,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3186,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u90 Z495 90),Z4288,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1455,Z5246,Z1455,Z1455⟩,⟨(R u49 Z2597 49),Z6534,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R (R Z7522 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),Z4732,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1851 100),Z5451,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2820 63),Z6815,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3581,(R (R Z7701 u46 46) u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7741 u40 40),(R u1 Z8 1)⟩,⟨Z758,Z4783,Z758,Z758⟩,⟨Z1897,(R Z5600 u96 96),Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6879 u46 46) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1049,(R Z4950 u76 76),Z1049,Z1049⟩,⟨Z2156,Z6025,Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z7073,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4096 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,Z5126,Z1341,Z1341⟩,⟨(R Z2397 u112 112),(R (R Z6378 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z582,Z4444,Z582,Z582⟩,⟨Z1516,Z5301,Z1516,Z1516⟩,⟨(R Z2670 u36 36),(R (R Z6638 u40 40) u46 46),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3417,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7767,(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z901 82) 90),Z4836,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5690,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u113 Z2943 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1084,(R (R Z4991 u76 76) u96 96),Z1084,Z1084⟩,⟨Z2179,Z6118,Z2179,Z2179⟩,⟨(R u108 Z3107 108),(R (R Z7094 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z420 1),Z4164,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1383,Z5190,Z1383,Z1383⟩,⟨(R u49 Z2518 49),Z6418,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4527 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5350,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2695,(R Z6729 u118 118),Z2695,Z2695⟩,⟨Z3498,(R Z7595 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R (R Z7827 u40 40) u46 46),(R u1 Z89 1)⟩,⟨Z952,Z4903,Z952,Z952⟩,⟨Z2029,(R Z5746 u96 96),Z2029,Z2029⟩,⟨Z2982,(R Z6984 u94 94),Z2982,Z2982⟩⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,⟨Z1155,(R Z5048 u76 76),Z1155,Z1155⟩,⟨Z2235,(R (R Z6240 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z7150 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,Z4228,Z460,Z460⟩,⟨Z1414,(R Z5211 u96 96),Z1414,Z1414⟩,⟨(R u49 Z2544 49),Z6470,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,Z4664,Z708,Z708⟩,⟨(R Z1789 u36 36),Z5396,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2764,Z2764⟩,⟨Z3542,(R Z7663 u46 46),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z147,Z3773,Z147,Z147⟩,⟨(R u82 Z1000 82),(R Z4925 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2107,Z5960,Z2107,Z2107⟩,⟨(R u90 Z3009 90),(R Z7014 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),Z5076,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2329,Z6346,Z2329,Z2329⟩,⟨(R Z3198 u46 46),(R (R Z7317 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z507 u76 76),Z4308,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1471,Z5255,Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R Z6544 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3333,(R (R (R Z7527 u24 24) u46 46) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z738 15),(R Z4738 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5457 u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2834 127),(R Z6831 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,(R Z7709 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7746 u118 118),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4788 u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1918 u102 102),(R Z5607 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6887 u24 24) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3845,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1057,(R (R Z4955 u76 76) u96 96),Z1057,Z1057⟩,⟨(R u108 Z2165 108),(R (R Z6048 u24 24) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3080,(R Z7078 u46 46),Z3080,Z3080⟩⟩,⟨⟨Z392,(R Z4116 u76 76),Z392,Z392⟩,⟨Z1351,Z5136,Z1351,Z1351⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6390 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7410 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5311,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,Z6670,Z2678,Z2678⟩,⟨Z3434,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R (R Z7780 u40 40) u118 118),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4846,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1990,Z5707,Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3878,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5001 u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R u108 Z3114 108),(R Z7118 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z429,Z4184,Z429,Z429⟩,⟨Z1392,Z5195,Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6428,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4544 u96 96),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5356,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6742,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z7603 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R (R Z7838 u46 46) u118 118),(R u1 Z101 1)⟩,⟨(R Z964 u81 81),(R Z4908 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z2075 100),Z5820,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2990 u26 26),Z6992,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z296 u102 102),Z3984,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),Z5057,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6260,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3163 127),(R Z7161 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,Z4248,Z472,Z472⟩,⟨(R u90 Z1424 90),Z5220,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2569 113),Z6490,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u94 94),Z4684,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1799 100),Z5415,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u38 Z2769 38),(R (R Z6803 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3557,(R Z7689 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3797,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z1010 82),(R Z4934 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2116,Z5978,Z2116,Z2116⟩,⟨Z3018,(R (R Z7020 u40 40) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R Z4051 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,Z5085,Z1277,Z1277⟩,⟨Z2341,(R (R (R Z6357 u24 24) u88 88) u94 94),Z2341,Z2341⟩,⟨(R Z3203 u46 46),(R Z7345 u94 94),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z524 15),Z4324,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1494 u94 94),(R Z5261 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2624 113),Z6566,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z4750 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5463 u96 96),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2846 127),Z6842,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3601,(R (R (R Z7716 u40 40) u94 94) u118 118),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7752 u40 40) u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4797,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨Z2912,Z6895,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R Z4965 u76 76),Z1064,Z1064⟩,⟨Z2169,Z6061,Z2169,Z2169⟩,⟨Z3089,(R (R Z7085 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R Z403 u88 88),Z4127,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1366,(R Z5142 u96 96),Z1366,Z1366⟩,⟨(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R (R Z6398 u24 24) u88 88),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48)⟩,⟨(R u127 Z3251 127),Z7445,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4488,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5316 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2685 100),(R Z6702 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3456,(R (R (R Z7561 u24 24) u46 46) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R (R Z7799 u40 40) u46 46),(R u65 Z65 65)⟩,⟨Z934,(R Z4853 u96 96),Z934,Z934⟩,⟨Z2004,(R Z5731 u96 96),Z2004,Z2004⟩,⟨Z2961,(R (R Z6958 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z265 38),Z3882,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5007 u76 76) u96 96),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6138,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3124,Z7128,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4192,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5201,Z1400,Z1400⟩,⟨(R u113 Z2532 113),(R Z6450 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7500 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z692,Z4624,Z692,Z692⟩,⟨(R u38 Z1729 38),(R Z5365 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2738 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z7620,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R (R Z7851 u46 46) u118 118),(R u65 Z117 65)⟩,⟨(R Z969 u81 81),(R Z4914 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2087,Z5866,Z2087,Z2087⟩,⟨Z2997,(R Z6997 u46 46),Z2997,Z2997⟩⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,⟨Z1235,(R Z5062 u96 96),Z1235,Z1235⟩,⟨Z2313,Z6284,Z2313,Z2313⟩,⟨Z3175,Z7171,Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),Z4264,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,Z5239,Z1447,Z1447⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6498 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3322,(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z722 u94 94),Z4704,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5436,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2808 63),Z6808,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,(R (R Z7695 u94 94) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3813,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,(R Z4939 u76 76),Z1023,Z1023⟩,⟨Z2131,Z5990,Z2131,Z2131⟩,⟨(R u63 Z3031 63),Z7026,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4060 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1318 90),Z5095,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2345,(R (R Z6364 u24 24) u88 88),Z2345,Z2345⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7363 u40 40),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,(R Z5266 u96 96),Z1502,Z1502⟩,⟨(R u113 Z2636 113),(R Z6586 u46 46),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,(R (R (R Z7537 u24 24) u88 88) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),(R Z4757 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1867 100),Z5491,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2852 127),(R Z6854 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3615,(R (R Z7729 u46 46) u94 94),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7737 u46 46),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4773 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z5508,Z1885,Z1885⟩,⟨(R Z2880 u40 40),(R (R Z6867 u40 40) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u100 Z186 100),Z3829,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1045,(R Z4946 u76 76),Z1045,Z1045⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z7066 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4079 u76 76) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5116 u96 96),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2393,(R (R (R Z6373 u24 24) u40 40) u88 88),Z2393,Z2393⟩,⟨(R u63 Z3232 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z573,Z4424,Z573,Z573⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨Z2658,Z6608,Z2658,Z2658⟩,⟨Z3410,(R (R Z7543 u24 24) u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7763 u46 46),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4811,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5661 u96 96),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u49 Z2932 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u81 81),(R Z4988 u76 76),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2176 108),Z6110,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z7091 u24 24) u46 46) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4145 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1377,Z5175,Z1377,Z1377⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z7468 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R Z5341 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2691,Z6721,Z2691,Z2691⟩,⟨Z3464,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7806 u118 118),(R u65 Z70 65)⟩,⟨Z949,Z4888,Z949,Z949⟩,⟨Z2025,(R Z5737 u96 96),Z2025,Z2025⟩,⟨Z2976,Z6979,Z2976,Z2976⟩⟩,⟨⟨Z281,(R Z3898 u76 76),Z281,Z281⟩,⟨(R Z1151 u24 24),(R Z5039 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2218 108),Z6166,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3138 63),(R Z7135 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4211 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z5207,Z1411,Z1411⟩,⟨Z2541,Z6460,Z2541,Z2541⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z702,Z4648,Z702,Z702⟩,⟨Z1783,(R Z5371 u96 96),Z1783,Z1783⟩,⟨(R Z2750 u118 118),Z6792,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3531,(R Z7648 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R Z4921 u76 76),Z990,Z990⟩,⟨Z2096,(R Z5926 u40 40),Z2096,Z2096⟩,⟨(R u90 Z3006 90),Z7006,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4024,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),Z5072,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2326,Z6302,Z2326,Z2326⟩,⟨Z3188,(R (R Z7310 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z502 90),Z4292,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1456,(R Z5247 u96 96),Z1456,Z1456⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R (R Z7523 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),(R Z4733 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5452,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2823 63),(R Z6816 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3585,(R (R Z7703 u94 94) u118 118),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7742,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4784,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z5601 u96 96),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6880 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z199 1),Z3837,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1051,(R Z4951 u76 76),Z1051,Z1051⟩,⟨(R (R Z2162 u44 44) u46 46),Z6026,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3068,Z7074,Z3068,Z3068⟩⟩,⟨⟨Z380,(R Z4100 u76 76),Z380,Z380⟩,⟨Z1343,(R Z5127 u96 96),Z1343,Z1343⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6380 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3238 63),(R (R (R Z7407 u24 24) u46 46) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4448,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1520,Z5304,Z1520,Z1520⟩,⟨(R Z2671 u36 36),(R Z6652 u40 40),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3418,(R (R (R (R Z7548 u24 24) u40 40) u46 46) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R Z7768 u118 118),(R u1 Z37 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4837,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5692,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u113 Z2946 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3873,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1085,(R Z4995 u76 76),Z1085,Z1085⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨(R u108 Z3109 108),Z7097,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4168,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,Z5191,Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4528 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5351,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6730,Z2700,Z2700⟩,⟨Z3500,Z7597,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R (R (R Z7828 u40 40) u46 46) u118 118),(R u1 Z90 1)⟩,⟨Z960,(R Z4904 u76 76),Z960,Z960⟩,⟨(R u100 Z2062 100),(R Z5750 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2987 u26 26),(R (R Z6985 u40 40) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z290,Z3970,Z290,Z290⟩,⟨Z1167,(R Z5054 u76 76),Z1167,Z1167⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R Z7154 u40 40) u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z463,Z4232,Z463,Z463⟩,⟨(R Z1415 u26 26),Z5214,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2546 49),Z6472,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z710,Z4668,Z710,Z710⟩,⟨(R u100 Z1796 100),Z5400,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u38 Z2765 38),(R (R Z6796 u24 24) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3543,(R Z7665 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z152,Z3774,Z152,Z152⟩,⟨Z1004,(R (R Z4926 u76 76) u96 96),Z1004,Z1004⟩,⟨Z2108,Z5968,Z2108,Z2108⟩,⟨(R u90 Z3010 90),Z7015,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R Z5077 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2330,(R (R Z6350 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3199,(R (R (R Z7318 u24 24) u88 88) u118 118),Z3199,Z3199⟩⟩,⟨⟨Z512,Z4311,Z512,Z512⟩,⟨Z1473,Z5256,Z1473,Z1473⟩,⟨(R u113 Z2621 113),Z6548,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3335,(R (R Z7528 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4740 u76 76) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1856 100),(R Z5458 u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2837 127),(R (R Z6837 u94 94) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,(R (R Z7710 u94 94) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7747,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4791,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),Z5630,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6891,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1058,(R Z4959 u76 76),Z1058,Z1058⟩,⟨(R u108 Z2166 108),Z6052,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3082,(R (R Z7082 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z394,(R Z4120 u76 76),Z394,Z394⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6392 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7434 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4468,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5312,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2679 100),Z6672,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3437,(R (R (R Z7553 u24 24) u46 46) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7785 u118 118),(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4848,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5725 u96 96),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R Z1100 u24 24),(R (R Z5004 u76 76) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨(R u108 Z3116 108),(R Z7120 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5196,Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z6438,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R (R (R Z7497 u24 24) u46 46) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z677,(R Z4545 u96 96),Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5360,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6746 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R Z7605 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7841,(R u1 Z104 1)⟩,⟨(R Z965 u81 81),(R Z4909 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5844,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z2991 u26 26),Z6993,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z297 u102 102),Z3988,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),Z5058,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6268 u40 40),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u127 Z3164 127),(R Z7167 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4249,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1429,Z5221,Z1429,Z1429⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6492,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3318,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨(R u100 Z1800 100),Z5416,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u38 Z2773 38),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3559,(R (R Z7690 u40 40) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z1011 82),(R Z4935 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2121,Z5982,Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R Z7021 u40 40),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4052 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1287 u81 81),Z5086,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2342,Z2342⟩,⟨Z3209,(R Z7355 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),(R Z4328 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5262 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2632 113),Z6568,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R (R Z7533 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),Z4751,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5481,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2847 127),(R Z6844 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3602,(R (R Z7721 u94 94) u118 118),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7753 u40 40),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4798,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u38 Z1930 38),Z5651,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2914 49),(R Z6899 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1069,(R Z4979 u76 76),Z1069,Z1069⟩,⟨Z2171,Z6064,Z2171,Z2171⟩,⟨(R Z3092 u44 44),(R (R Z7086 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z404 u88 88),Z4128,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1369,(R Z5143 u96 96),Z1369,Z1369⟩,⟨(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R (R Z6400 u24 24) u88 88),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48)⟩,⟨(R u127 Z3252 127),Z7447,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5320,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2687 100),(R Z6710 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3458,(R (R (R (R Z7562 u24 24) u46 46) u88 88) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R Z7800 u40 40),(R u65 Z66 65)⟩,⟨Z938,(R Z4856 u96 96),Z938,Z938⟩,⟨Z2006,(R Z5732 u96 96),Z2006,Z2006⟩,⟨Z2965,Z6962,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z267 38),Z3883,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1129,(R (R Z5009 u76 76) u96 96),Z1129,Z1129⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6144 u40 40),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3127 63),Z7129,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5202,Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R Z6452 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4628,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5366 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R Z7621 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7852 u118 118),(R u65 Z118 65)⟩,⟨Z970,(R Z4915 u76 76),Z970,Z970⟩,⟨Z2089,Z5872,Z2089,Z2089⟩,⟨(R u90 Z2998 90),Z6998,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4005 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1247,Z5065,Z1247,Z1247⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6288 u118 118),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3177,(R (R Z7293 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z485 u26 26),Z4268,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1452,Z5240,Z1452,Z1452⟩,⟨Z2594,(R Z6500 u94 94),Z2594,Z2594⟩,⟨Z3323,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z723 u94 94),Z4708,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1847 100),Z5440,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2811 63),Z6810,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3575,(R Z7696 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,Z3820,Z173,Z173⟩,⟨Z1025,(R Z4940 u76 76),Z1025,Z1025⟩,⟨Z2133,Z5992,Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R Z7031 u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4064 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5099,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2347,(R (R Z6366 u24 24) u88 88),Z2347,Z2347⟩,⟨(R Z3226 u94 94),(R (R Z7398 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4352,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R Z5267 u96 96),Z1503,Z1503⟩,⟨Z2645,(R Z6594 u118 118),Z2645,Z2645⟩,⟨Z3392,(R (R Z7538 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),Z4761,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨Z2855,(R Z6856 u40 40),Z2855,Z2855⟩,⟨Z3616,(R (R Z7730 u94 94) u118 118),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z7739 u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),Z4781,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R Z5587 u96 96),Z1886,Z1886⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6872 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,(R Z4947 u76 76),Z1046,Z1046⟩,⟨Z2145,(R Z6016 u46 46),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4080 u76 76) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5120,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z6374 u24 24) u40 40) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z576,(R Z4428 u96 96),Z576,Z576⟩,⟨Z1514,Z5297,Z1514,Z1514⟩,⟨Z2660,Z6626,Z2660,Z2660⟩,⟨Z3412,(R (R (R Z7544 u24 24) u88 88) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3672,(R (R Z7764 u46 46) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4812,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z5662 u96 96),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z2935,(R (R Z6947 u24 24) u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),(R Z4989 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2177 108),(R (R Z6114 u24 24) u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3100 108),(R (R Z7092 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4148 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5176,Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z6414,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z7470 u40 40) u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4524 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨(R u100 Z2692 100),Z6723,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3465,(R Z7579 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3722,(R Z7812 u46 46),(R u82 (R u65 Z71 65) 82)⟩,⟨Z950,Z4901,Z950,Z950⟩,⟨Z2027,(R Z5744 u96 96),Z2027,Z2027⟩,⟨Z2977,(R Z6980 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z284,(R Z3930 u96 96),Z284,Z284⟩,⟨(R Z1153 u24 24),(R Z5040 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2219 108),Z6168,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),(R Z7143 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4212 u96 96),Z455,Z455⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨(R u49 Z2542 49),Z6462,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z704,Z4652,Z704,Z704⟩,⟨(R Z1787 u36 36),(R Z5372 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2756 38),(R (R Z6793 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3536,Z7649,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨(R u82 Z998 82),(R Z4922 u76 76),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2099,Z5956,Z2099,Z2099⟩,⟨(R u90 Z3007 90),(R Z7009 u40 40),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z315 15),Z4028,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),Z5073,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2327,Z6310,Z2327,Z2327⟩,⟨Z3190,(R (R Z7311 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨Z503,Z4296,Z503,Z503⟩,⟨Z1469,Z5250,Z1469,Z1469⟩,⟨(R u49 Z2606 49),Z6537,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3328,(R (R (R Z7524 u24 24) u40 40) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R Z4734 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5453,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2826 63),Z6817,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3587,(R Z7706 u94 94),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7744 u46 46),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4786,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z5605 u96 96),Z1912,Z1912⟩,⟨Z2902,(R Z6883 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1052,(R Z4953 u76 76),Z1052,Z1052⟩,⟨(R u108 Z2163 108),Z6028,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3071,(R Z7075 u40 40),Z3071,Z3071⟩⟩,⟨⟨Z383,(R Z4104 u76 76),Z383,Z383⟩,⟨Z1349,Z5131,Z1349,Z1349⟩,⟨(R Z2399 u102 102),(R (R (R Z6386 u24 24) u46 46) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3241 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4452,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1525 u26 26),Z5305,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2672 u36 36),(R Z6660 u46 46),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3420,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R Z7769 u40 40),(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4838 u96 96),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3874,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1086,(R Z4999 u76 76),Z1086,Z1086⟩,⟨Z2182,Z6124,Z2182,Z2182⟩,⟨(R u108 Z3111 108),Z7099,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4172,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R Z6424 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4532 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3501,Z7599,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R (R Z7829 u40 40) u46 46),(R u1 Z91 1)⟩,⟨Z961,(R Z4905 u76 76),Z961,Z961⟩,⟨(R u100 Z2063 100),(R Z5751 u96 96),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2988 u26 26),(R (R Z6988 u46 46) u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z294,(R Z3976 u76 76),Z294,Z294⟩,⟨Z1168,(R Z5055 u76 76),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6248,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3154 127),(R (R Z7156 u40 40) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z466,Z4236,Z466,Z466⟩,⟨(R Z1418 u26 26),Z5215,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2547 49),(R Z6478 u46 46),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z712,Z4672,Z712,Z712⟩,⟨(R u100 Z1797 100),Z5402,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u38 Z2767 38),(R (R (R Z6799 u24 24) u40 40) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3553,(R (R Z7683 u46 46) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z153,Z3793,Z153,Z153⟩,⟨Z1005,(R Z4929 u76 76),Z1005,Z1005⟩,⟨Z2109,(R (R Z5974 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u90 Z3011 90),(R Z7016 u40 40),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4048,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),Z5080,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,(R (R Z6354 u24 24) u88 88),Z2338,Z2338⟩,⟨(R Z3200 u46 46),(R (R Z7319 u24 24) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),Z4312,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,Z5257,Z1490,Z1490⟩,⟨(R u113 Z2622 113),Z6558,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3341,(R (R (R Z7529 u24 24) u88 88) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z742 79),(R Z4748 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5461 u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2840 127),Z6840,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R Z7711 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7748 u40 40),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4792,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),Z5635,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2910 u88 88),Z6893,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1059,(R Z4963 u76 76),Z1059,Z1059⟩,⟨Z2167,Z6054,Z2167,Z2167⟩,⟨Z3084,(R (R Z7083 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R Z400 u88 88),Z4124,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,(R Z5140 u96 96),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7440 u46 46) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4472 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5314,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2681 100),(R Z6698 u46 46),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3452,(R (R (R Z7555 u24 24) u88 88) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R (R Z7792 u46 46) u118 118),(R u65 Z62 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z4851 u96 96),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5729 u96 96),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3880,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5005 u76 76) u96 96),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨(R u108 Z3117 108),(R (R Z7124 u46 46) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4189,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z5197 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R Z6444 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z683,(R Z4548 u96 96),Z683,Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5361,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),Z6747,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3517,(R Z7612 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R (R Z7849 u46 46) u118 118),(R u65 Z115 65)⟩,⟨(R Z966 u81 81),(R (R Z4910 u76 76) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2083,Z5850,Z2083,Z2083⟩,⟨Z2992,(R Z6994 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R Z298 u102 102),Z3992,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),Z5060,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7168 u46 46) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4251,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1435 90),Z5235,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2575 113),(R Z6494 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u94 94),Z4692,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,Z5417,Z1817,Z1817⟩,⟨Z2775,(R (R Z6805 u24 24) u88 88),Z2775,Z2775⟩,⟨Z3560,(R Z7691 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3800,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z1012 82),(R Z4936 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2122,Z5984,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z7023 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4056 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5087,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2343,(R (R Z6361 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3215,Z7356,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R Z5263 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6576 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R (R (R Z7535 u24 24) u46 46) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),Z4752,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1863 100),Z5487,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2849 127),(R Z6846 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3613,(R (R Z7727 u46 46) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R Z7755 u46 46),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4802 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u38 Z1931 38),(R Z5655 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2917 49),Z6900,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u81 81),(R (R Z4980 u76 76) u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2173 108),Z6066,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3094 u44 44),(R (R Z7087 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z405 u88 88),Z4132,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1370,(R Z5145 u96 96),Z1370,Z1370⟩,⟨(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),Z6402,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48)⟩,⟨(R u127 Z3253 127),(R Z7449 u46 46),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z5325,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2688,(R Z6712 u118 118),Z2688,Z2688⟩,⟨Z3460,(R (R (R Z7563 u24 24) u46 46) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3710,(R (R Z7801 u40 40) u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,(R Z4857 u96 96),Z940,Z940⟩,⟨Z2007,(R Z5733 u96 96),Z2007,Z2007⟩,⟨Z2966,Z6968,Z2966,Z2966⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨Z1141,(R (R Z5010 u76 76) u96 96),Z1141,Z1141⟩,⟨(R (R Z2214 u44 44) u47 47),Z6146,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4204,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5203,Z1402,Z1402⟩,⟨(R u113 Z2535 113),Z6454,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4632,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1763 u102 102),(R Z5367 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6786 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7630 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z978,(R Z4918 u76 76),Z978,Z978⟩,⟨Z2090,Z5890,Z2090,Z2090⟩,⟨(R u90 Z3001 90),(R Z6999 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4007 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨(R (R Z2317 u46 46) u47 47),Z6292,(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,⟨Z3182,(R (R Z7307 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),(R Z4272 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1453,Z5244,Z1453,Z1453⟩,⟨(R u49 Z2595 49),(R Z6530 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R (R (R (R Z7520 u24 24) u88 88) u94 94) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5441,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2814 63),Z6812,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,(R Z7697 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3823,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1027,(R (R Z4941 u76 76) u96 96),Z1027,Z1027⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R (R Z7032 u46 46) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,(R Z4072 u76 76),Z349,Z349⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5100,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2380,(R (R Z6368 u24 24) u88 88),Z2380,Z2380⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7399 u24 24) u88 88),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨Z2647,(R Z6596 u118 118),Z2647,Z2647⟩,⟨Z3395,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1873 38),Z5493,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,(R Z6859 u46 46),Z2859,Z2859⟩,⟨Z3617,Z7733,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32009 ok32009)
