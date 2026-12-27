import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s34289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8117315080136474017828) (lf 57349)) (node (lf 778273) (lf 1135017068199903304) (lf 778273) (lf 778273)) (node (lf 5167980613) (lf 113261912113206) (lf 5167980613) (lf 5167980613)) (node (lf 1826911) (lf 122609103372362) (lf 1826911) (lf 1826911))) (node (node (lf 40134926082057) (lf 3391821) (lf 91264834371622) (lf 40134926082057)) (node (lf 819750800901554310) (lf 102264245534736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 8265123228703135580212) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175112393) (lf 765686708812726280) (lf 16175112393) (lf 16175112393))) (node (node (lf 11745239183) (lf 3375485) (lf 7969903268128231079992) (lf 11745239183)) (node (lf 33538661834773) (lf 983064) (lf 33538661834773) (lf 33538661834773)) (node (lf 102158438020456222074355730) (lf 8855446079352376918102) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1126035163082014898) (lf 6936723446222775697420) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13745439023113) (lf 107214597963816) (lf 990910672525819992) (lf 13745439023113)) (node (lf 94300641405253634983526424) (lf 9298140883638609985564) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769369) (lf 1004403882979688484) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105595) (lf 6789167512429386874900) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3424553) (lf 7748461263454904713252) (lf 1597575)) (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 123158724870216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 123709890961569) (lf 120953527591004) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2885804043) (lf 3490135) (lf 828755794488393770) (lf 2885804043)) (node (lf 102816082649227) (lf 8264979093723850162192) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344237589254090412032012) (lf 8855365006862502707272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 846751501300236296) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512712200) (lf 878297594512916496) (lf 103361341325372) (lf 10035389081661512712200)) (node (lf 101716973740181) (lf 963882476215304216) (lf 101716973740181) (lf 101716973740181)) (node (lf 680005) (lf 909801897895477256) (lf 680005) (lf 680005)) (node (lf 16577781943) (lf 846753700323491852) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 14362632278) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 900815587817930792) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 91266713640998) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 8117369114535909539860) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 891802891542118436) (lf 4630683653)) (node (lf 15100813457) (lf 1080987066810892384) (lf 15100813457) (lf 15100813457)) (node (lf 12101460473106039095304) (lf 138552290541646) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876131) (lf 6936642379230459625480) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559947) (lf 3514795) (lf 828760192534904882) (lf 15944059559947)) (node (lf 11745419407) (lf 8043744265628499492880) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717199) (lf 8855365009061525962828) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 909801896888844296) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 107214061027352) (lf 990902974870536260) (lf 12013707411)) (node (lf 31339772796951) (lf 10469310492) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 76972189941772) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 909804097791148044) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 1080976068271767592) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 1004418178241675324) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178761) (lf 8117414150532183326740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 765703201487142950) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 702640709391581200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129206509478091) (lf 9298059828740921819182) (lf 129206509478091) (lf 129206509478091)) (node (lf 827429) (lf 738665111048454152) (lf 827429) (lf 827429))) (node (node (lf 702640716170477700) (lf 3457393) (lf 945853783786258482) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 109955994943512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 8265105228598277226574) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 6567707499954620760076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 85771907383428) (lf 10940022812) (lf 108858899562566) (lf 85771907383428)) (node (lf 1107986675685277862) (lf 123155772080156) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510288983) (lf 122605479165972) (lf 6510288983) (lf 6510288983)) (node (lf 140754468946140) (lf 7453223277486374420500) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 103914654638229) (lf 1008913531129298998) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 113261375242286) (lf 516151) (lf 516151)) (node (lf 123709890977997) (lf 7248535620) (lf 123709890977997) (lf 123709890977997)) (node (lf 3277077) (lf 945837291111841812) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 765702101170208804) (lf 155655)) (node (lf 778267) (lf 981896879892283468) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 12214796342) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 778319) (lf 122610042732624) (lf 778319) (lf 778319))) (node (node (lf 79791760605869319544422404) (lf 3490127) (lf 891803991053746214) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 8265069186607118663734) (lf 59929625469003) (lf 59929625469003)) (node (lf 15436906696) (lf 801715505026449416) (lf 15436906696) (lf 15436906696))) (node (node (lf 11745222791) (lf 3383707) (lf 990893079265935416) (lf 11745222791)) (node (lf 3557187605) (lf 981883680853491736) (lf 3557187605) (lf 3557187605)) (node (lf 1089990970954113218) (lf 1008926171352268890) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389599285) (lf 747674511205515276) (lf 8389599285) (lf 8389599285))) (node (node (lf 31337759285257) (lf 138551552344104) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 12080021544) (lf 33539064487979) (lf 33539064487979)) (node (lf 123159866687688) (lf 909817291058266148) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 7453250299084138692628) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3244331) (lf 846766894463025188) (lf 1335443)) (node (lf 999887088542466190) (lf 1135020368882270286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466157489704943750) (lf 113263388508236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564909216) (lf 6936606350433440595976) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 5033517067) (lf 3440987) (lf 846770193803214890) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8855337954478412857360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758972044) (lf 8265105225299742343240) (lf 13758972044) (lf 13758972044)) (node (lf 68727060930637) (lf 7969840191345168711688) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940489) (lf 927848735286345744) (lf 990895278289190972) (lf 9731940489)) (node (lf 103916265447589) (lf 1008919572671741976) (lf 103916265447589) (lf 103916265447589)) (node (lf 761945) (lf 1004418174752014344) (lf 761945) (lf 761945)) (node (lf 8658034745) (lf 891789696731480076) (lf 8658034745) (lf 8658034745))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 1135006070465789992) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 93465736896554) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 7305739396888977145876) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 909817291930681380) (lf 11074084997)) (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 14362280022) (lf 13490512009) (lf 13490512009)) (node (lf 1892515) (lf 666607517010395144) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3228003) (lf 846774591044419634) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 8265123208911926280208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770998018190) (lf 8265105227498765598796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 945830694042075144) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 109964249595928) (lf 120952453726276) (lf 12013756563)) (node (lf 30239992635415) (lf 927827290380107804) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 76973062479884) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 76973062357004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 878304193998700596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107381) (lf 1080977167783411752) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 111055641018431) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 81369229721620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 6936804525309719674918) (lf 11208417415)) (node (lf 125355399856260) (lf 8264843985735028801552) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 7600959377255090946100) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798663) (lf 6272640657369000624136) (lf 7986798663) (lf 7986798663))) (node (node (lf 918820095354028164) (lf 3178869) (lf 7969840217733447778360) (lf 918820095354028164)) (node (lf 102816485367955) (lf 131948911853592) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 981897976518230094) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974511) (lf 7453151215494289850380) (lf 1974511) (lf 1974511))) (node (node (lf 98966516703364) (lf 900827138327379996) (lf 111057922818122) (lf 98966516703364)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1004413777510744084) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104999932092) (lf 8117306064141126238228) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 103914386137229) (lf 927848738104918074) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105533) (lf 100067638165556) (lf 2105533) (lf 2105533)) (node (lf 121510733389981) (lf 945864779774967878) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408153) (lf 7969939277134040809492) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 801730898189238308) (lf 1106053)) (node (lf 778255) (lf 1080976071694614604) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 113262180548666) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827023) (lf 972892974609006674) (lf 1827023) (lf 1827023))) (node (node (lf 900799099506311300) (lf 3244369) (lf 945847186716491814) (lf 900799099506311300)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 9298077849736501100602) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 828737102790721544) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3506559) (lf 972878681830260792) (lf 1187857)) (node (lf 3825639461) (lf 927841584031383576) (lf 3825639461) (lf 3825639461)) (node (lf 8929206034056095482002) (lf 1135039055815180400) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172049240116) (lf 801717704049704972) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 48932092846089) (lf 12080144436) (lf 48932092846089) (lf 48932092846089)) (node (lf 67624059232299) (lf 13690830888) (lf 67624059232299) (lf 67624059232299)) (node (lf 15034163400) (lf 1004418176631062564) (lf 15034163400) (lf 15034163400)) (node (lf 1958111) (lf 6789203541226405904404) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3359023) (lf 8117414159328276348964) (lf 872488965)) (node (lf 6509830173) (lf 1080981571400237142) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 131955086458956) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 7969624018563054534664) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3277149) (lf 945849385739649066) (lf 13624254603)) (node (lf 25841409253391) (lf 8265060158517142978576) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 981894677983346760) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 909801896486141960) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 108857020432452) (lf 1204243)) (node (lf 6936804533563976614036) (lf 117655797940248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761925) (lf 74774039224328) (lf 761925) (lf 761925)) (node (lf 8389615707) (lf 972854491232108556) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1597560) (lf 14698111123) (lf 14698111123)) (node (lf 1126003273486450858) (lf 900822184887795752) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956933029675210) (lf 1004406083345154104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 7969822183543728963604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 738671712145571973) (lf 3522875) (lf 90167201890340) (lf 738671712145571973)) (node (lf 1368227) (lf 138551552344184) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 138553095848026) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 666607518889443336) (lf 1990851) (lf 1990851))) (node (node (lf 9887797112474236461060) (lf 3178861) (lf 846774593728774194) (lf 9887797112474236461060)) (node (lf 1974417) (lf 9298167898639304491024) (lf 1974417) (lf 1974417)) (node (lf 62127843434573) (lf 981896877006602316) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 7969939270536971042824) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 117658683621400) (lf 115455969345604) (lf 29139004497941)) (node (lf 101717107957911) (lf 98966515908636) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 1004393986301149204) (lf 135804116164759) (lf 135804116164759)) (node (lf 8658067517) (lf 990868891083964428) (lf 8658067517) (lf 8658067517))) (node (node (lf 85837127663781805736230924) (lf 1008905283517022260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021045) (lf 1135026961187029032) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321693) (lf 6375997508) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 81371108769812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3342663) (lf 828753598149492774) (lf 1122313)) (node (lf 25841275035655) (lf 819734300642836496) (lf 25841275035655) (lf 25841275035655)) (node (lf 8043708269824413548682) (lf 7600977391653600460852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892551) (lf 747672309497905160) (lf 1892551) (lf 1892551))) (node (node (lf 3154255887) (lf 3252619) (lf 101160439021624) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 12080021528) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843385361) (lf 9298167932724164952142) (lf 62127843385361) (lf 62127843385361)) (node (lf 942131) (lf 666609717912698892) (lf 942131) (lf 942131))) (node (node (lf 5838659603) (lf 981891931620196380) (lf 972892974139195472) (lf 5838659603)) (node (lf 31339772715033) (lf 900805695434719260) (lf 31339772715033) (lf 31339772715033)) (node (lf 66526426882073) (lf 1004418175557320724) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056879) (lf 6789149498030877360148) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 1008913531397734458) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 139103322218653) (lf 108858899685446) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522841) (lf 972858890620960788) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 828752495953510436) (lf 1597573)) (node (lf 1319055) (lf 1135019269370642508) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 138550948364346) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194929471084095537184) (lf 115455969452114) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 109960827576452) (lf 3342675) (lf 6936777505910978658346) (lf 109960827576452)) (node (lf 58827831894059) (lf 8264952072126085890064) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625468997) (lf 8265060189303468556360) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266891) (lf 7748461248061741924360) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035172900632860393480) (lf 107212047581200) (lf 103359462277180) (lf 10035172900632860393480)) (node (lf 4094074901) (lf 963880277192015896) (lf 4094074901) (lf 4094074901)) (node (lf 5973368853) (lf 74771354607624) (lf 5973368853) (lf 5973368853)) (node (lf 7986667575) (lf 828739302619283468) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 13423370312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 15033172008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 90167202013220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 7453286327881157722132) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 945846087204765732) (lf 1409392645)) (node (lf 10805813393) (lf 1008926176385433690) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 119860592590926) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 6124985639985762959368) (lf 1892581) (lf 1892581))) (node (node (lf 13624369291) (lf 3408225) (lf 945849385739747370) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 8265069165716397735952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465358) (lf 9298167929425630068808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 990866690986770440) (lf 7584211051) (lf 7584211051))) (node (node (lf 3422773267) (lf 107212852920344) (lf 108858899480644) (lf 3422773267)) (node (lf 846776247694688404) (lf 1080987063388209176) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 76972189843468) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 909804095912099852) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 927848737299611694) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 109959216431144) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1004421476508172344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 7305757411287486660628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 972867686713983012) (lf 4764852231)) (node (lf 55528894308389) (lf 918813493921251344) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 16107110512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893029) (lf 6936714436824497684488) (lf 893029) (lf 893029))) (node (node (lf 86321394720901) (lf 3342701) (lf 972875381953036338) (lf 86321394720901)) (node (lf 63225878454323) (lf 900805692213133336) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535523123217) (lf 9298167931624653324364) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 990866692060708872) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 123158389325848) (lf 7748542346939895201862) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 112160655638556) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1004403881905946644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 6789140490831622602772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 918841538581725238) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 131949449314344) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 118753631862852) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 909808493958610964) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209157) (lf 3244363) (lf 7969840207837843128358) (lf 40133852209157)) (node (lf 88859811084653856798556166) (lf 1080943082922639376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 8265069185507607035956) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 747672312182259720) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3473785) (lf 101162318069816) (lf 5301723143)) (node (lf 1482805) (lf 13825064984) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 8265123247394833252438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577880243) (lf 738667309266403340) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 107212853674012) (lf 118754504278096) (lf 12282159239)) (node (lf 66524279119913) (lf 8855364982673246896156) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 1004423673115541524) (lf 8120901705) (lf 8120901705)) (node (lf 974943) (lf 747678907372978196) (lf 974943) (lf 974943))) (node (node (lf 8117414155484147122316) (lf 1008916278633300040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 12080578612) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 972888576562495562) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473693) (lf 747687702660694052) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 747687705345048612) (lf 90117)) (node (lf 221207) (lf 1135017070347386952) (lf 221207) (lf 221207)) (node (lf 97926681079912863791333380) (lf 117659958689846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 115455096930384) (lf 794719) (lf 794719))) (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 945847186716393510) (lf 79790579942186610048679940)) (node (lf 1035927981531652258) (lf 109960827043856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688581) (lf 8855446060660679245876) (lf 51132458688581) (lf 51132458688581)) (node (lf 131956832239816) (lf 7969759126551875895304) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 13892722831) (lf 3416479) (lf 909828287046959160) (lf 13892722831)) (node (lf 4094074931) (lf 16912449560) (lf 4094074931) (lf 4094074931)) (node (lf 133605361377491) (lf 1008923972329013334) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389599347) (lf 747674508521160716) (lf 8389599347) (lf 8389599347))) (node (node (lf 48929945346069) (lf 107214866432040) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 8855446047466539712540) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 90166329376804) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105591) (lf 6936741465019331723284) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3457321) (lf 7969822192339821985828) (lf 1204363)) (node (lf 1237135) (lf 1080977173353726030) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 131954818023496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714764448) (lf 5460866824533992112136) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5033287691) (lf 3539287) (lf 828755795293700138) (lf 5033287691)) (node (lf 129205167055019) (lf 7527172381168909221904) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 927851482454802504) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250155) (lf 7305757404690416893960) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 878300893047848976) (lf 891816085681651772) (lf 9731956877)) (node (lf 103915996995749) (lf 1008918473160097816) (lf 103915996995749) (lf 103915996995749)) (node (lf 5570600981) (lf 74773166686216) (lf 5570600981) (lf 5570600981)) (node (lf 16577650871) (lf 846753701128798220) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 14631067738) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 819754091852234792) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 93464864260138) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050849) (lf 801722104780570644) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7969885242734605287460) (lf 4630814725)) (node (lf 1843361) (lf 1080987068958376032) (lf 1843361) (lf 1843361)) (node (lf 12101460473106039078920) (lf 119861129461846) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925351) (lf 666607516205088776) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559941) (lf 3539297) (lf 828760193340211250) (lf 15944059559941)) (node (lf 16040452263) (lf 8265105194513416765456) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 927853681478058060) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449731119) (lf 7748542312855034740744) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 107214463729688) (lf 111057922768964) (lf 14161191059)) (node (lf 65424767508531) (lf 819740897712603164) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415315) (lf 945832893937762316) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 945832893065330700) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 1080971124630487086) (lf 51129237020685) (lf 51129237020685)) (node (lf 1423205656064114740) (lf 112158239719464) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 53332555816989) (lf 1004421476776607804) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211529) (lf 846758101054357524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 6936777503711955402790) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 85771570872336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813212455051) (lf 8265123225404600696878) (lf 113813212455051) (lf 113813212455051)) (node (lf 6778560549) (lf 7969732104954111623176) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 972875381953134642) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 112155286634520) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843418185) (lf 963883578008715342) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323242064) (lf 6789068428839538032652) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 98966516703378) (lf 878297595318222876) (lf 945866977925791818) (lf 98966516703378)) (node (lf 1107986675685277846) (lf 131951865233436) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8120901719) (lf 891794096455729172) (lf 8120901719) (lf 8120901719)) (node (lf 140754468946108) (lf 738671708118220820) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 121506840682645) (lf 1080971125167358006) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 123156980039726) (lf 516143) (lf 516143)) (node (lf 139103322218715) (lf 14966161476) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293461) (lf 972858889278717972) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 765702101975515172) (lf 155659)) (node (lf 188431) (lf 981896882039767116) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 138550679928886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843423) (lf 120952655151184) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499207) (lf 3539279) (lf 909818389563260966) (lf 110510650499207)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 8265123229802647207990) (lf 59928551710733) (lf 59928551710733)) (node (lf 16108011720) (lf 801715505831755784) (lf 16108011720) (lf 16108011720))) (node (node (lf 13892706439) (lf 3408255) (lf 101162318168120) (lf 13892706439)) (node (lf 33538930286629) (lf 1008905279020367896) (lf 33538930286629) (lf 33538930286629)) (node (lf 981902380672499858) (lf 9298167939321234718810) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 991333) (lf 765688907030675468) (lf 991333) (lf 991333))) (node (node (lf 48929945329673) (lf 11678277678) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487963) (lf 12214255656) (lf 33539064487963) (lf 33539064487963)) (node (lf 15034163414) (lf 90165322702884) (lf 15034163414) (lf 15034163414)) (node (lf 2056431) (lf 765693305882492948) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3260715) (lf 7453331372673524531236) (lf 1597587)) (node (lf 1318945) (lf 981902379597906006) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 876645) (lf 630578719186059272) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3473755) (lf 891806189405896746) (lf 9597722763)) (node (lf 1053944578863022218) (lf 900799098364952592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027404) (lf 963880279473832008) (lf 120960038027404) (lf 120960038027404)) (node (lf 110016824881924623630630988) (lf 8117414143935113560072) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805715085) (lf 963877532305375248) (lf 103361341423676) (lf 10805715085)) (node (lf 103916265447573) (lf 1080977167783411736) (lf 103916265447573) (lf 103916265447573)) (node (lf 729157) (lf 972852292678778888) (lf 729157) (lf 729157)) (node (lf 8120901689) (lf 909804095509397516) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550643867) (lf 16107462768) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 900819985864507432) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 97862910771250) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105569) (lf 7453313349478921994260) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 945846087204864036) (lf 10000375941)) (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 14564270217) (lf 123159932829786) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 7748299118475156291592) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3260771) (lf 7453331380370105925682) (lf 9887797105876965343236)) (node (lf 1433745) (lf 9298140877041540218896) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 963882478497087564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 972852292208951304) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 112161125400600) (lf 7248412740) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1008892084880736284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 122604942622732) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 7969939272735994298380) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 918833290969448500) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 117655797940264) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605853) (lf 111057050353732) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178765) (lf 945837291111743508) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 828753595465138214) (lf 13355901063)) (node (lf 1026919682161262724) (lf 8855139796094808195088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416439435) (lf 8265042163909842763828) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 6567788562548890320904) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095555379332) (lf 3228021) (lf 8117414170323392626744) (lf 918820095555379332)) (node (lf 133603213615283) (lf 8053391384) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418129) (lf 9298140911126400680014) (lf 62127843418129) (lf 62127843418129)) (node (lf 2105585) (lf 666609716033650700) (lf 2105585) (lf 2105585))) (node (node (lf 1237015) (lf 918841536836894748) (lf 7969939306820854759498) (lf 1237015)) (node (lf 31339772813353) (lf 7379517370382741323804) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 81369229680660) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754468700348) (lf 738671709997269012) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121506572181645) (lf 963877535123947578) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515681) (lf 109963242962996) (lf 1515681) (lf 1515681)) (node (lf 139103053766813) (lf 972886377539240006) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424537) (lf 8117513229723985657876) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 801730898994544676) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 1080976073842098252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 123157785346106) (lf 118211393167559) (lf 118211393167559)) (node (lf 1843297) (lf 1004421478253002834) (lf 1843297) (lf 1843297))) (node (node (lf 900799099506311300) (lf 3342673) (lf 972868784883367974) (lf 900799099506311300)) (node (lf 1333096278779019272) (lf 7379508356586416799760) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59929625501773) (lf 8855446063959214129210) (lf 59929625501773) (lf 59929625501773)) (node (lf 8255283307) (lf 7305739390291907379208) (lf 8255283307) (lf 8255283307))) (node (node (lf 9346855575561) (lf 3539327) (lf 990893080339775544) (lf 9346855575561)) (node (lf 3825639445) (lf 1008906378532012056) (lf 3825639445) (lf 3825639445)) (node (lf 6241853523) (lf 666607518017028104) (lf 6241853523) (lf 6241853523)) (node (lf 2023543) (lf 801717704855011340) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 12215148598) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 13825065000) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 972867685841567780) (lf 1794139) (lf 1794139)) (node (lf 1153058960071049438) (lf 6936777493816350752788) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 891802890871013412) (lf 1409359877)) (node (lf 2214797329) (lf 117660831383638) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852103) (lf 13691191372) (lf 48933703852103) (lf 48933703852103)) (node (lf 942187) (lf 8117197971152999383048) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3293533) (lf 972870983906525226) (lf 11476787339)) (node (lf 61026049810447) (lf 8855355968876922372112) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523139655) (lf 9298140907827865796680) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590604) (lf 74772159954952) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 945864778902454340) (lf 3422724115)) (node (lf 846777897163571364) (lf 1135024762163740696) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241689621) (lf 1004384090159480844) (lf 6241689621) (lf 6241689621)) (node (lf 8389615675) (lf 990868890010025996) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 16912769148) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450842) (lf 918844280247222312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8191345281055680184474) (lf 101161445654584) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 8117396136133673811988) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3178813) (lf 7969939285930133831716) (lf 1105927)) (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 131956428636256) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990819) (lf 6272631650169745866760) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3244397) (lf 909824986230325298) (lf 86321394720907)) (node (lf 16107552912) (lf 1080943083460100112) (lf 16107552912) (lf 16107552912)) (node (lf 44535523155985) (lf 9298140910026889052236) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 8117513223126915891208) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946361877) (lf 117660831105048) (lf 990910671452045380) (lf 1946361877)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 1004396185324437524) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389501021) (lf 6125057704176870785044) (lf 8389501021) (lf 8389501021))) (node (node (lf 86322065875085) (lf 1008913530995081268) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 1080987063388209192) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057741) (lf 14965932100) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375377) (lf 891794095449096212) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 846767993974652966) (lf 13745036271623)) (node (lf 56628003282983) (lf 918813493921382416) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 8265060178308352278580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892519) (lf 747672310303211528) (lf 1892519) (lf 1892519))) (node (node (lf 5301739535) (lf 3375481) (lf 945857082321043512) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 12214255640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 1080977168320561230) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 6125057699778824273932) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838921751) (lf 1008895937198424092) (lf 990907372917112912) (lf 5838921751)) (node (lf 66524279136297) (lf 918820093944234012) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288969) (lf 972858889748545556) (lf 6510288969) (lf 6510288969)) (node (lf 1056863) (lf 6936723450620822208532) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 1135014320964337722) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 119858847760436) (lf 565315) (lf 565315)) (node (lf 139103053652125) (lf 111057050402890) (lf 139103053652125) (lf 139103053652125)) (node (lf 3375389) (lf 6272640672762163413028) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 7305739405685070168100) (lf 1138823)) (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 112163608428616) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194929471084095471648) (lf 990910671653404760) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1138699) (lf 3359063) (lf 801734196724121642) (lf 1138699)) (node (lf 10994736881380318601250) (lf 8855247882485865283600) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132458639373) (lf 8855355999663247949896) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 7969822176946659196936) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389073414974177288) (lf 878287698908119056) (lf 945859281344299068) (lf 10035389073414974177288)) (node (lf 3557072917) (lf 1008916274136809496) (lf 3557072917) (lf 3557072917)) (node (lf 6241804357) (lf 74773166587912) (lf 6241804357) (lf 6241804357)) (node (lf 16577880279) (lf 7969822179145682452492) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107194376) (lf 13691543628) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399648939) (lf 16107044904) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 91265841004582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 801722102901522452) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 972867685371641892) (lf 2483134469)) (node (lf 1319069) (lf 1080983770423492698) (lf 1319069) (lf 1319069)) (node (lf 44535120437257) (lf 123159127523406) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 6272559592575707807752) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3440993) (lf 972870983906623530) (lf 13624500363)) (node (lf 11745452199) (lf 8855364976076177129488) (lf 11745452199) (lf 11745452199)) (node (lf 100949364644900102929432590) (lf 1135017065582624840) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 74774039003144) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570453523) (lf 13086556184) (lf 111056043720772) (lf 5570453523)) (node (lf 846777897163456660) (lf 123153356161048) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 103367511432038939215151174) (lf 122604942295052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599003) (lf 7748542315054057996300) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 1135017065582231592) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 103360468910140) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 7453331363877431509012) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 6789167522324991524902) (lf 4765048839)) (node (lf 10773132748219717271556) (lf 927820693310210064) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99740291179273090748661770) (lf 138554572243056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693637) (lf 738665110243147784) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3285391) (lf 97863783186482) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 327704) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192783) (lf 1080976068808933452) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 6051198665889813790732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626131) (lf 13087211544) (lf 945864778902536262) (lf 99516339626131)) (node (lf 135801968418983) (lf 113260167282716) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 846758098034458644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 6936714443421567451156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 927848737836482614) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 138546787581992) (lf 139100905971869) (lf 139100905971869)) (node (lf 6241755165) (lf 122610042732612) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 7748542319452104507412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 8117414160427787976742) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 95667175669776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 8855364995867386429492) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 6789167505832317108232) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3506553) (lf 891813886658396216) (lf 5301985295)) (node (lf 31339638579237) (lf 14630469656) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461164236816) (lf 8855419057754612645974) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16846315731) (lf 738667310071709708) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 120953527566416) (lf 14429642887)) (node (lf 66524279119897) (lf 8043744272225569259548) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 81371108728852) (lf 8120901657) (lf 8120901657)) (node (lf 909407) (lf 7748380189865518874644) (lf 909407) (lf 909407))) (node (node (lf 8117414157133615890572) (lf 1008916280780783688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 9298167940976811278492) (lf 1004421477716131914) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 6789167521225479897124) (lf 155653)) (node (lf 221199) (lf 927853686511222860) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 778331) (lf 122609640030288) (lf 778331) (lf 778331))) (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 972868784883269670) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 112159850332176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 9298059833138968330294) (lf 59928551710789) (lf 59928551710789)) (node (lf 16108011748) (lf 6789203534629336137736) (lf 16108011748) (lf 16108011748))) (node (node (lf 11745222795) (lf 3539325) (lf 945857082321141816) (lf 11745222795)) (node (lf 29140480991253) (lf 819754091852234776) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953375891) (lf 9298167937122211463254) (lf 120410953375891) (lf 120410953375891)) (node (lf 991347) (lf 7453232280287582666764) (lf 991347) (lf 991347))) (node (node (lf 31337759301641) (lf 112161125400616) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416630964) (lf 9298167905236374257692) (lf 12416630964) (lf 12416630964)) (node (lf 123709622509769) (lf 122606552907812) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105583) (lf 765693305077186580) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3522857) (lf 8117396144929766834212) (lf 1335435)) (node (lf 1826967) (lf 113260637388878) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 13422755912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191840) (lf 6051162634893771505672) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2885902347) (lf 3359067) (lf 7969822195638356869162) (lf 2885902347)) (node (lf 837765199679471754) (lf 7600959357463881646096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14765629642) (lf 9298086864632337252424) (lf 14765629642) (lf 14765629642)) (node (lf 15772246187) (lf 846751502105542664) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 878301992559493136) (lf 945859281344397372) (lf 9731956873)) (node (lf 103915996995733) (lf 112158239719448) (lf 103915996995733) (lf 103915996995733)) (node (lf 679957) (lf 122604673957896) (lf 679957) (lf 679957)) (node (lf 1112522164304265398) (lf 7969840193544191967244) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107389979) (lf 14631329882) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 927840484519739432) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733373595) (lf 122606955561002) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 6936804515414115024916) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 909817290051633188) (lf 9463472261)) (node (lf 1335331) (lf 123156242038880) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 123159664394326) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 7305577260705321746440) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3162467) (lf 7969822200036403380274) (lf 42333143965709)) (node (lf 96218744414351) (lf 963849493148254224) (lf 96218744414351) (lf 96218744414351)) (node (lf 999912930287337614) (lf 9298086866831360507980) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 7969903241739952013320) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 107214597963800) (lf 115454224498756) (lf 12013723795)) (node (lf 31339772698647) (lf 900805692213231644) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1004418175020449804) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 972854491232206860) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 1135014320159031342) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227950108) (lf 1135019264605519912) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6241869901) (lf 108858027065412) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 891794094777991188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 801731997700866086) (lf 11208351879)) (node (lf 98967120789636) (lf 7379400270195359711248) (lf 98967120789636) (lf 98967120789636)) (node (lf 129207314784459) (lf 7527109350565335220276) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876133) (lf 8117306057544056471560) (lf 1876133) (lf 1876133))) (node (node (lf 918813498284261508) (lf 3506545) (lf 97863783284786) (lf 918813498284261508)) (node (lf 100617462112403) (lf 117653515862040) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 9298122896727891165262) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657395039200723024) (lf 6936642381429482881036) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 98966046916740) (lf 878301993364799516) (lf 972888576092667978) (lf 98966046916740)) (node (lf 1107986675685179542) (lf 10469965852) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401625) (lf 1004411578487455764) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 7748371182666264117268) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638221) (lf 1135014320695902262) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548473) (lf 131953073193006) (lf 1548473) (lf 1548473)) (node (lf 123709890977949) (lf 909835982755938374) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326229) (lf 990873288056635412) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 6789203550022498926628) (lf 548875)) (node (lf 516119) (lf 1008918477656555596) (lf 516119) (lf 516119)) (node (lf 98531217785703672605851654) (lf 109963645616186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827035) (lf 7248535632) (lf 1827035) (lf 1827035))) (node (node (lf 110510650499205) (lf 3178833) (lf 7748542329347709157414) (lf 110510650499205)) (node (lf 22542605918217) (lf 131951059927056) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 8265042167208377647162) (lf 51132727140421) (lf 51132727140421)) (node (lf 16107995336) (lf 7969795155348894924808) (lf 16107995336) (lf 16107995336))) (node (node (lf 13892968591) (lf 3441023) (lf 7969939296925250109496) (lf 13892968591)) (node (lf 4094107701) (lf 1135006070465789976) (lf 4094107701) (lf 4094107701)) (node (lf 1089988771729391762) (lf 1080987063925211232) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 991285) (lf 765688907835981836) (lf 991285) (lf 991285))) (node (node (lf 48932092846101) (lf 13087653934) (lf 48932092846101) (lf 48932092846101)) (node (lf 67624059232307) (lf 12482723880) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564376776) (lf 90166329475108) (lf 14564376776) (lf 14564376776)) (node (lf 2056415) (lf 7748398204264028389396) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 846766895268331556) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 1008923975214694486) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453701) (lf 119860458373196) (lf 44535120453701) (lf 44535120453701)) (node (lf 827459) (lf 7453115184498247565320) (lf 827459) (lf 827459))) (node (node (lf 10403029131) (lf 3490139) (lf 909820588183814186) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 9298059812248247402512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960038027404) (lf 9298122893429356281928) (lf 120960038027404) (lf 120960038027404)) (node (lf 13429788193594314408036) (lf 846751503984590856) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10805715081) (lf 981891930814890000) (lf 8117540273311982485564) (lf 10805715081)) (node (lf 101716973625493) (lf 981902372551442456) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973254165) (lf 1004421473286946824) (lf 5973254165) (lf 5973254165)) (node (lf 13872528070710259286072) (lf 76971183210508) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 1080963973643681832) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 122607492431922) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 828743700665794580) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 972867685371740196) (lf 11074117765)) (node (lf 417827) (lf 131954482544752) (lf 417827) (lf 417827)) (node (lf 118760746303624) (lf 131956025983066) (lf 118760746303624) (lf 118760746303624)) (node (lf 1925315) (lf 7969660047360073564168) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474236461066) (lf 3309923) (lf 846774591849726002) (lf 9887797112474236461066)) (node (lf 1974447) (lf 8855446040869469945872) (lf 1974447) (lf 1974447)) (node (lf 44535523156041) (lf 9298122895628379537484) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 990866690986868744) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 112163272884248) (lf 972892974139195460) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1080949679992406044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 738671709124853780) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615725) (lf 8117540246923703418892) (lf 8389615725) (lf 8389615725))) (node (node (lf 85837127663781805736280084) (lf 918841538447507508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 1135024762163740712) (lf 16980091067) (lf 16980091067)) (node (lf 6510321741) (lf 122609103093828) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 972858889278619668) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 828753596270444582) (lf 13356032135)) (node (lf 1368103) (lf 9664004112) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 8855337974269622157364) (lf 129207314768011) (lf 129207314768011)) (node (lf 1958119) (lf 6789149491433807593480) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 3277173) (lf 891813885987291192) (lf 1171471)) (node (lf 102816619585683) (lf 138546786926616) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192777) (lf 8855446074954330406990) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 7748299120674179547148) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 8117513259410799607882) (lf 3691192343)) (node (lf 31339772813337) (lf 7527109337371195686940) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882121) (lf 81370236452884) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056891) (lf 6272640663966070390804) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 981891933633462330) (lf 121508719730837) (lf 121508719730837)) (node (lf 2105529) (lf 112162266251316) (lf 2105529) (lf 2105529)) (node (lf 139103322218701) (lf 1004421477447696454) (lf 139103322218701) (lf 139103322218701)) (node (lf 3473689) (lf 945837292856688660) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 7969795170742057713700) (lf 1204357)) (node (lf 1319067) (lf 112161125761100) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 131953878499386) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194929471084095537232) (lf 990907373118521426) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 109960357789828) (lf 3162451) (lf 91266713518118) (lf 109960357789828)) (node (lf 1333096278779002888) (lf 7527082309176361648144) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 51132727140365) (lf 7600977402648716738632) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742795) (lf 7453313342881852227592) (lf 7315742795) (lf 7315742795))) (node (node (lf 18143082815497) (lf 1335363) (lf 891816085010546748) (lf 18143082815497)) (node (lf 33538661720085) (lf 100063611633688) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973368901) (lf 1004384089891045384) (lf 5973368901) (lf 5973368901)) (node (lf 8121147479) (lf 801717706734059532) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 12483584058) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 14362001448) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694859) (lf 1004421475165995044) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 801722102096216084) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 909817289648930852) (lf 2483101701)) (node (lf 6509830169) (lf 1135024766928781398) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453641) (lf 138552156323916) (lf 44535120453641) (lf 44535120453641)) (node (lf 876611) (lf 630578721870413832) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3318163) (lf 990885382684442666) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 918813496874467344) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028331806791) (lf 8855446071655795523656) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788193594314358860) (lf 945830694041976840) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570207763) (lf 107212048367632) (lf 972886377069330500) (lf 5570207763)) (node (lf 846777897163571348) (lf 1008926169741606936) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 761877) (lf 738667311078342668) (lf 761877) (lf 761877)) (node (lf 8255135803) (lf 76973062258700) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 14698111115) (lf 14698111115)) (node (lf 1126003273486385306) (lf 927851479636181032) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029675162) (lf 122607895085112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 828743702544842772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 8117513238520078680100) (lf 2617319431)) (node (lf 1466531) (lf 9663873040) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 15033368672) (lf 58829979639883) (lf 58829979639883)) (node (lf 8929278100447367282850) (lf 6567779555349635563528) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 3260781) (lf 97861904138290) (lf 112709673787531)) (node (lf 1466419) (lf 9298239956233342550032) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 8855446073854818779212) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040714415) (lf 8117540244724680163336) (lf 16040714415) (lf 16040714415))) (node (node (lf 3556974613) (lf 119859854393368) (lf 118754504278084) (lf 3556974613)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1004400583371014164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389500989) (lf 6272631656766815633428) (lf 8389500989) (lf 8389500989))) (node (node (lf 103914386186389) (lf 1135014320561684532) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058205) (lf 123153356161064) (lf 12685058205) (lf 12685058205)) (node (lf 53332555702301) (lf 115455096930372) (lf 53332555702301) (lf 53332555702301)) (node (lf 3408145) (lf 7748524305053594992660) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541129293831) (lf 3162443) (lf 7453331373773036159014) (lf 22541129293831)) (node (lf 56628540203047) (lf 927820693310341136) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 8855355988668131672116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911047) (lf 7969741112153366380552) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 3424633) (lf 972878680487919672) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 13422362648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 101553901350691461298487368) (lf 9298239990318203011150) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7718199347) (lf 6789140486433576091660) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 1008913529384468508) (lf 115455969345616) (lf 12282159251)) (node (lf 66524279136281) (lf 9298077833243826683932) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967257) (lf 1004421474092253204) (lf 8120967257) (lf 8120967257)) (node (lf 1007735) (lf 747678906567671828) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 918844288233209928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 123157382692916) (lf 581699) (lf 581699)) (node (lf 1135030266232520908) (lf 122609103142986) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3391773) (lf 6789149506826970382372) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7453313358275015016484) (lf 1204359)) (node (lf 1269911) (lf 981897981551394894) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 113263120072776) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194929471083827036192) (lf 118754504335448) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 2885787659) (lf 3408215) (lf 801734197529428010) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 9297969740255699828752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551661581) (lf 7896134315027861192776) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8117396129536604045320) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 10939924496) (lf 972880879511175228) (lf 10035389081661512728588)) (node (lf 103916265447603) (lf 109959216431128) (lf 103916265447603) (lf 103916265447603)) (node (lf 761939) (lf 122604673859592) (lf 761939) (lf 761939)) (node (lf 16577880247) (lf 8117396131735627300876) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 983080) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 122606687125542) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 7748434233061047418900) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 990882084149559332) (lf 4630618117)) (node (lf 15100813469) (lf 119859854639194) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 131955220676686) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 6567707497755597504520) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 93465736773674) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 927820696129224720) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 8043708269816829296716) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 891787498379329544) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 1335320) (lf 945866977925742660) (lf 10134659219)) (node (lf 1499191) (lf 131949449314328) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 891789698409218060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 7969903243938975268876) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 981891932828155950) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 927853678659469352) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321755) (lf 122608163520572) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 846758099175309332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 6936741474914936373286) (lf 9597689991)) (node (lf 10773348927599102173218) (lf 1008885487810838544) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99740291233316286277107722) (lf 16912449656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315693605) (lf 7305649318299359805448) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479126669) (lf 3375473) (lf 891810588123512882) (lf 112710479126669)) (node (lf 92487031319406406334308386) (lf 98959536488472) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412305) (lf 1135019264605880396) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186193) (lf 6124985642184786214924) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339626117) (lf 138551552344088) (lf 972886377069412422) (lf 99516339626117)) (node (lf 135801968418967) (lf 117658213859356) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 846758100181942292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 738671707312914452) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730843) (lf 981891933365026870) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135011022429913244) (lf 109962840309806) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8389369885) (lf 120952655151172) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 7969903248337021779988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 846767996659007526) (lf 40133852274697)) (node (lf 100617059360903) (lf 98965710602256) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140427) (lf 8043744285419708792884) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 6936741458422261956616) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3187075) (lf 7969885253729721565240) (lf 9731956875)) (node (lf 3825639475) (lf 15033171992) (lf 3825639475) (lf 3825639475)) (node (lf 1728595) (lf 981902374564741206) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 738667311950757900) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 1335336) (lf 8117540285406610391122) (lf 14429905047)) (node (lf 66524279021593) (lf 963856090218020892) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526963769417) (lf 81371108990996) (lf 66526963769417) (lf 66526963769417)) (node (lf 909375) (lf 7969741118750436147220) (lf 909375) (lf 909375))) (node (node (lf 270359) (lf 109962102505544) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 1135028616763637916) (lf 990902975072010314) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522845) (lf 747687703466000420) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 6936741473815424745508) (lf 90119)) (node (lf 516123) (lf 963882483530252364) (lf 516123) (lf 516123)) (node (lf 56630687948871) (lf 131953610063926) (lf 56630687948871) (lf 56630687948871)) (node (lf 778327) (lf 118753631862864) (lf 778327) (lf 778327))) (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 91266713419814) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 113259361976336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 918834387595395126) (lf 42336231399437) (lf 42336231399437)) (node (lf 131956832239816) (lf 6936777487219280986120) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 13892706443) (lf 3359103) (lf 972878680488017976) (lf 13892706443)) (node (lf 3557187621) (lf 963869282075574296) (lf 3557187621) (lf 3557187621)) (node (lf 133605092909203) (lf 8855446081551400173658) (lf 133605092909203) (lf 133605092909203)) (node (lf 1024121) (lf 747674509326467084) (lf 1024121) (lf 1024121))) (node (node (lf 18143619751945) (lf 112163272884264) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 11677319208) (lf 1531963) (lf 1531963)) (node (lf 123159866687688) (lf 891802892548751396) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105567) (lf 7305676346494193844244) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3162411) (lf 828752498637864996) (lf 1597579)) (node (lf 1826959) (lf 113262784872526) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 138551887888456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564941984) (lf 6789032397843495747592) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5033385995) (lf 3391835) (lf 846770192997908522) (lf 5033385995)) (node (lf 1053944579064422562) (lf 8265042144118633463824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960038027404) (lf 8043744296414825070664) (lf 120960038027404) (lf 120960038027404)) (node (lf 1126030764498567338) (lf 7748479262460251439112) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 88520417976457) (lf 918841536031588368) (lf 972880879511273532) (lf 88520417976457)) (node (lf 99517816152213) (lf 1135019264605519896) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241853509) (lf 945830694914506760) (lf 6241853509) (lf 6241853509)) (node (lf 8121147449) (lf 846753703007846412) (lf 8121147449) (lf 8121147449))) (node (node (lf 10537361555) (lf 15033720928) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 1008905279020367912) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 93464864358442) (lf 138003542139035) (lf 138003542139035)) (node (lf 17248952545) (lf 828743699860488212) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 7969903257133114802212) (lf 10000343173)) (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 119310502125705) (lf 131955757547606) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892547) (lf 7453151213295266594824) (lf 1892547) (lf 1892547))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 8117396152626348228658) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 9298122862643030704144) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 8043744298613848326220) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 909801898767892488) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 107214866432024) (lf 118753162035268) (lf 14161207443)) (node (lf 65424767508503) (lf 918820090991149084) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 990868890211549196) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 990868890010124300) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 878301994975412276) (lf 51131384569869) (lf 51131384569869)) (node (lf 1423205656064065564) (lf 1008919572671741992) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 8389369947) (lf 122608834625604) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 909808493555908628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 801731998506172454) (lf 13355835527)) (node (lf 125356406513826) (lf 7600761199080276983824) (lf 125356406513826) (lf 125356406513826)) (node (lf 120410282221707) (lf 7527172400960118521908) (lf 120410282221707) (lf 120410282221707)) (node (lf 1892455) (lf 738665112927502344) (lf 1892455) (lf 1892455))) (node (node (lf 918820095555379338) (lf 3539313) (lf 846777890384609336) (lf 918820095555379338)) (node (lf 133602945179827) (lf 123151745089560) (lf 133602945179827) (lf 133602945179827)) (node (lf 62128917192781) (lf 8265123242996786741326) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657395039200706640) (lf 666609715228344332) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 810733704834072708) (lf 878304192388087836) (lf 990902974870585418) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 138548935098396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348809) (lf 909808494965243924) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609606779068) (lf 7969732111551181389844) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682637) (lf 918841538850160698) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548449) (lf 138550143057966) (lf 1548449) (lf 1548449)) (node (lf 139103053766861) (lf 108858027147334) (lf 139103053766861) (lf 139103053766861)) (node (lf 3375385) (lf 81371108868116) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 6936777502612443775012) (lf 77978150488493595035746308)) (node (lf 778263) (lf 1008918479804039244) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 112162668904506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827031) (lf 14966161488) (lf 1827031) (lf 1827031))) (node (node (lf 79174032212100) (lf 3211601) (lf 909818391442309158) (lf 79174032212100)) (node (lf 31338833174537) (lf 9664659472) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 918836586618650682) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 6936804508817045258248) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 8117540271112959230008) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 900819985864507416) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089990970752647314) (lf 9298240000213807661152) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1024053) (lf 6936777489418304241676) (lf 1024053) (lf 1024053))) (node (node (lf 31338296188937) (lf 12080930868) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064422427) (lf 13422362664) (lf 33539064422427) (lf 33539064422427)) (node (lf 123159866687688) (lf 945846088077295652) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023663) (lf 8117333085738890510356) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3326251) (lf 7969840206738331500580) (lf 1089541)) (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964805) (lf 123158993305676) (lf 48933166964805) (lf 48933166964805)) (node (lf 876647) (lf 630578719991365640) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3539291) (lf 93463857627178) (lf 11476770955)) (node (lf 1433647) (lf 7600977371862391160848) (lf 1433647) (lf 1433647)) (node (lf 14765629580) (lf 8265123239698251857992) (lf 14765629580) (lf 14765629580)) (node (lf 13429734148749317144652) (lf 891787497708224520) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 720655664502898824) (lf 1008895936393117712) (lf 909835981346619460) (lf 720655664502898824)) (node (lf 103915996881045) (lf 1008923970718318616) (lf 103915996881045) (lf 103915996881045)) (node (lf 729109) (lf 990866691188293640) (lf 729109) (lf 729109)) (node (lf 2056315) (lf 945832893065232396) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1335416) (lf 12550627475) (lf 12550627475)) (node (lf 846779546229620890) (lf 100063611633704) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138003407790235) (lf 97862910869554) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 7748461254658811691028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 990882084149657636) (lf 11074183301)) (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 14630715482) (lf 1663051) (lf 1663051)) (node (lf 1925283) (lf 8117233999950018412552) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3342691) (lf 7969840214434912895026) (lf 9887797112474035109892)) (node (lf 16174669969) (lf 1008885489422041104) (lf 16174669969) (lf 16174669969)) (node (lf 53331750412365) (lf 8265123241897275113548) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 74774039101448) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 113262784528408) (lf 990907372917112900) (lf 1220629)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1004392886789505044) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615677) (lf 972854492574449676) (lf 8389615677) (lf 8389615677))) (node (node (lf 85837127663781805736280076) (lf 927848737702264884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399665309) (lf 1008926169741606952) (lf 103916399665309) (lf 103916399665309)) (node (lf 8389402717) (lf 5369266239) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 990873288056537108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 7969822193439333613606) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 810727101253877776) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 9298059832039456702516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2023655) (lf 6936723444023752441864) (lf 2023655) (lf 2023655))) (node (node (lf 1140973579) (lf 3309941) (lf 909828284765208632) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 11677319192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750363153) (lf 1008919574282502222) (lf 53331750363153) (lf 53331750363153)) (node (lf 942163) (lf 7969660049559096819724) (lf 942163) (lf 942163))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 990902975944425546) (lf 5838675991)) (node (lf 66524279136309) (lf 8265042150715703230492) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106505241) (lf 945837291984273428) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056887) (lf 6567788569145960087572) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 1008908582051905594) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750106329248) (lf 113261777895476) (lf 140750106329248) (lf 140750106329248)) (node (lf 123709890863261) (lf 990900776048754758) (lf 123709890863261) (lf 123709890863261)) (node (lf 3490073) (lf 8117540251321749930004) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 6936804524210208047140) (lf 1335429)) (node (lf 1319063) (lf 112163273244748) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 12483231802) (lf 113812943986823) (lf 113812943986823)) (node (lf 106389051217826615441096736) (lf 1004423677276291154) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 109960827576454) (lf 3277139) (lf 7969939287029645459494) (lf 109960827576454)) (node (lf 1400875) (lf 7600869285471334072336) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8043699260418551283784) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 828737103596027912) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 123156241842243) (lf 909830483788464188) (lf 44531361882121)) (node (lf 4094074917) (lf 918844280247222296) (lf 4094074917) (lf 4094074917)) (node (lf 729171) (lf 738665112055087112) (lf 729171) (lf 729171)) (node (lf 8121147447) (lf 828739301813977100) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 14630469672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 990882084351082532) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067569) (lf 7305712375291212873748) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 90165322743844) (lf 4630585349)) (node (lf 6509830161) (lf 1008926174237950042) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964745) (lf 117661569302606) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 6051198663690790535176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3375457) (lf 93465736675370) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 9298077826646756917264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028197556295) (lf 1008916275747618888) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 972852292208853000) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 1135014318145765392) (lf 990900775847247940) (lf 3422740499)) (node (lf 828761849185206420) (lf 1135026961187029016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 565269) (lf 76970377863180) (lf 565269) (lf 565269)) (node (lf 16980599027) (lf 891789697402585100) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 918841538044854318) (lf 14698373275) (lf 14698373275)) (node (lf 1126002723126591642) (lf 1008916274136809512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 1004418177973239864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 846758098370002964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 8117540260117842952228) (lf 4764803079)) (node (lf 1351717) (lf 819734300642705424) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 138553498501216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3309933) (lf 945853783786160178) (lf 112710479093899)) (node (lf 32439150206995) (lf 10469212184) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843434569) (lf 1008918474770874444) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 972852293551194120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3557007381) (lf 123156241842200) (lf 120953527566404) (lf 3557007381)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 828743701672427540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389369917) (lf 6567779561946705330196) (lf 8389369917) (lf 8389369917))) (node (node (lf 121506572230805) (lf 878304194132918326) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091061) (lf 1135030259721961512) (lf 16980091061) (lf 16980091061)) (node (lf 68725987057693) (lf 122609640030276) (lf 68725987057693) (lf 68725987057693)) (node (lf 3440913) (lf 891794097328144404) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 846767994779959334) (lf 13745036271621)) (node (lf 56628540137479) (lf 1008885487810969616) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 9298077846437966217268) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 8117315064743311228936) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3449251) (lf 990893079265837112) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 13690830872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 101553310987325458780586000) (lf 1135020364117508174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577880275) (lf 6936714439023520940044) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 1080971123422527516) (lf 990910671452045392) (lf 14429642899)) (node (lf 31339638497305) (lf 8265069172313467502620) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288921) (lf 990873288258060308) (lf 6510288921) (lf 6510288921)) (node (lf 974959) (lf 7453232284685629177876) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 927851487487967304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 131953475846196) (lf 614467) (lf 614467)) (node (lf 1008927827197264028) (lf 945866978798223434) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440925) (lf 6936723459416915230756) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 828752496758816804) (lf 1335431)) (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 119860189937736) (lf 118211393151111) (lf 118211393151111)) (node (lf 141302345474265) (lf 122610042896472) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5033271307) (lf 3424599) (lf 7748434245155675324458) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 7379517363785671557136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625468941) (lf 8265069196502723313736) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 828737105475076104) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661512728584) (lf 13087408144) (lf 990895278289092668) (lf 10035389081661512728584)) (node (lf 101716973740197) (lf 1135017065582231576) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241804309) (lf 891787499385962504) (lf 6241804309) (lf 6241804309)) (node (lf 16577781975) (lf 828739304498331660) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 13826023502) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 16912449576) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 972868785353195558) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969249) (lf 7969795161945964691476) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 90167201792036) (lf 2483200005)) (node (lf 1319057) (lf 1135026965952036954) (lf 1319057) (lf 1319057)) (node (lf 48933703852041) (lf 13825409102) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3490145) (lf 6936804531906789441586) (lf 1155085)) (node (lf 16040452267) (lf 9298086833846011674640) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 8265069198701746569292) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 7969885227341442498568) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 1597464) (lf 972888576092618820) (lf 10403094675)) (node (lf 31339772796967) (lf 138546787581976) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 909804096918732812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 8117477196528920117260) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477269) (lf 1008901984982138926) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1008918473160097832) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 103360469008444) (lf 53332555817037) (lf 53332555817037)) (node (lf 3383707) (lf 7969840197942238478356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 765703200681836582) (lf 10134560903)) (node (lf 10773348921001831055364) (lf 1080943082922508304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416455883) (lf 7527082325669036064814) (lf 120410416455883) (lf 120410416455883)) (node (lf 827461) (lf 7453223270889304653832) (lf 827461) (lf 827461))) (node (node (lf 112710479093893) (lf 3441009) (lf 909824988512075826) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 100059182333976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434513) (lf 8043744299713359953998) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657395039200723052) (lf 6272559594774731063308) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 810733704834072708) (lf 107212853018652) (lf 990900775847329862) (lf 810733704834072708)) (node (lf 828762948696850582) (lf 119857237147676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777753) (lf 81370236354580) (lf 1777753) (lf 1777753)) (node (lf 141304224522429) (lf 7305649324896429572116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521223348365) (lf 1008906383028650038) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 112161863598126) (lf 516155) (lf 516155)) (node (lf 105181121531399715726917660) (lf 122610311200836) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3178773) (lf 909808495837659156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3342667) (lf 909818389160558630) (lf 40134926016521)) (node (lf 127005875364007) (lf 100065222246416) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 8265105214304626065460) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175128777) (lf 765686708007419912) (lf 16175128777) (lf 16175128777))) (node (node (lf 9731956871) (lf 3219847) (lf 909828285167910968) (lf 9731956871)) (node (lf 33538661834789) (lf 16107044888) (lf 33538661834789) (lf 33538661834789)) (node (lf 6107619411) (lf 9298140915524447191126) (lf 6107619411) (lf 6107619411)) (node (lf 16309182643) (lf 6789149493632830849036) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 107214463729704) (lf 972892975481421906) (lf 963870385950048390)) (node (lf 11511308765289750364200) (lf 8265123215508996046876) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287234073) (lf 1004400584444756004) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138689183988937637950) (lf 747678909252026388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 109964249989192) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 112162400469046) (lf 1728707) (lf 1728707)) (node (lf 1135030266232406172) (lf 111057922941002) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3359007) (lf 7969741127546529169444) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p34289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c054829e90c722d443147e3916a1f8a94cc6eb0dd21e4a132c04d04c91f9642b87e4a52f3b4c2908eb8a52b126424d8e34a527190c3228748a52318ec31e87488f7f19f43df528f82ae0732946c22305914a2e2ba8618a5131eac12183eea50f1eac31352858f4a1d9a941c4f30f3e1afc940c8bd11c62384372527f8c061e7c279861aa4fb0fcc247865b080549ee2488117156149e632c8035242d49de04e9220a4eb19643aa86b2a4e7197434b824b013a487414e8897101549ae3d5926a90fb1a6c0548661007621f490b88b5102549be16480b5021a11ca43ec3f70f9e21f4937527181520a72937c45b09be032a41bc8fd106d49b661786a918ad49ae30582430c5149a6081812ea4cf499c148828f1ff1499e835828d203149963308659207d498e32c865f229549860a6851086970f841a5525f806e100c04287b98f72217292ec03708050a16128806d05860a1292dc34f0f7d49668a3849922ed495e8a3849d1e8949560588470a4a706b40d48470a4a3183c8d8802d034e08a2927c4f309b62aba418c90910614936301861b0396492e45c87f592061fd2924c58123c1491e3cf86030d7a12ec37291cda39a220a075c7390e6e1952073c0e7002603aa922c2510509490e05884728f7f09443df5241a47e452c91b913aa47f48fc24384851e9148fe8b4849d1e7148f61469050a4773acc76784851d8148e639d85eb0ecd48de24584851e59131e308810d098d48d60588474a4673acc767849d1c5d48be917914b09363d22917c499093e3cb2916cf4722f612748a448bf918222fa909c66523ff013413451fb8e8a443e3628792a21b18343a3879283f71bfc0a682f283f307e410a81fa91a719ac02d840e90eb0a34413c25f101b021c3e1c80d0f7323fc3e147af8cae199481190f5048e010c3d7922d04c51ece094808e8f5f43d488891ff10261ee443187b321d2209c86286f1245a202c3d78875106e43d4332911107e6408c02182470cae190431f863d0c76100c90991fb0a42443c88691010a1e1a542c9845d001602a417090a5070e0aaa3d9c80f0f66234c87a91110cae1d5491786b3221e48c634a9100a45f43d48888485221e4402413d0f50cca44444138f1b0a6e3ec4192804b03d2484c0b3522da1ea199488888271e36408c17c831b062e0c1c7d890e9218a050402581e902bd48ae39e8792a4531e843b05227a40e203a912c73b0ec147e644d89090fcd443e29b85310a423ec4887910d028647e2911c753093e1aca910c031092e045c065521f90ce216a8fcc63f0c7a14848fc521d848e00ec131521b8d2a1aba90cc0450252039290bc247242b0c5c13152138a6e3ec429081432219484634b86aea41f1d54315520d81c2074c0ef8228a417100c359920990be481e47888d2a40b1b64169520382520382093c1e5024e0382900c6410c760aa28fdc42b23f547fe2479106904f408c01d82470cae190431e849d240247fc8f88263218a3ec417c831702820bd487483870736429404e8697053e209c3d788d10e1e1aca900c49d07e618fc31e880b0f5e21d429b85310a423ec4887910d0286143c2c9859d2202027c34a845ca3ff093432b866520460c1c13151fd8e4605f41b151fb8a6e14c42908fb1221e44348fd90fd085a441a8fdc0270c7a008c28781b50a1a18e400d80131b7210942a781070452078c0b051f9a21a167428751f790ea23f442d51f58036004c04951f383d605828f8c6610636098a8f7c72302fa15628f6c231042618643ff8909116d1f8640888db0fc147ae0b7871523d306648f3c72d23cb1fbc46088faa3c7112c04b51e187c205b438b834d23bf1cb4420890911e5477639d85b482d31994133416382d200540b14099815e038204bc0990022025a8ecc60b0c511ad61fe91d88d6319cc1aa8069050d18ae35a862b0d61476e8e9815ea3b31a9405d8472a3af02bc15d82a8a3ab057c01191d3025603828e9c13f027a08a2263c6d5098d1dae30886d509951da63b487810ed5474630884c690df22d443751c3a386209a8e7c77f0dca241c8e6c90911b9472e47e887490cf1ebc433489791fa209a434c7b110ed1ed63da889690771ed441d47b18f6221a28e4c24f065a09928e3c6b3238b21d48e1c8fd11a147063cb86e4903323fc40c51bf8282059a8dec7b910f909a61278268902f23f440b51bb849e199413451b9907220a6478882884d7093c13551b7849e199413551b5824246ce45e87d991c61f628d8c17702f600b28d7c17902ea00b28d6c73b035a16d28d5c0f1023d1efe03682868f7b1afc273879f0c0a03c411b861b116e22f43df87bd114a1f64470859b023a122c37151a981660af415651a78642050417951a58aee15d42b08b30a347126476651a1842e08740fb4cd7964a335c2b58ccaa33f06a40d68474a33b1e1c3c283fb07fa132a8cdc49d222d464e10c821f03ed464618b902484bf091c12f50bfa322464c85f4f0f9e1e0c1c77b5191861a46428ccc4ff140d465e3c0919583560eca8c9c2fd0622403a85fd0bf23230c0c18b900ca17f405c18390bea31f32642798aa2a31b32d42748aa8a317138427284cd1571462627184e709a2327a8c3c06500d208a28c2c04b02cd149e28a85271fd5460e8c19185006200d476d5185a30638dc01d8e22a30700cc01c803f1c49) (ReplayFast.packedGroup 6 0x4bf693f92fba366047a979c0dd03e54b8e11e91d8a5bf013c8db52d1895e12a422f85f8a55b232c45b528b8f7622da943c05d00be08a2938c7b7100d46d627991b524fd49be10988ce8fbb1f74473525f8d92132292ec04501c2493600d808ea493104c2ad524781e6047a91bc049236d48be2eb8616a45b053437f82f4a447004400e8166836709540d951d580964752906c04b241947b630191eca4170fcc90547bd8b7e1ef290bc25125e5485638a92e2a3e308c492651eb87e6497a8f0c3fd24dd21d601a8874a3af15c48f5510f8f3a4a2a489c37523c1244632c9222921f0dd4924490da45e48b2484c4db248d240e30292de91ff1ce488748fd84a24b4247bc3e3255923c6305928691db0fcc92e48e38d3649c2460c03f23e122d63309216915b11fc91b4127808a049a42cc25323ad0b6e12682da84b7091c12d42b787c60ada14dc24b05350a7e125829e853b092c14e461b8c06186a204c3f50811103e1fa840e869b0f841a6427b849209ea13cc24904f10ae61f182b8856b0f8c15a445b87ee116a130c24704c10976123825c84c7091c13142e1849a0b8216ec24d05b9100e1f9840288170fd4205440d87ea1032208c3f5082114061fc85008b2f18142cb459b8c0a166a25cc6090971200e42c880290a32164428484790b2211a41ac8591069209642c88248fe321643f847dd90b21f72109c8c104251fee46087fa911323044444857918222b23edc8c10fb51fbe46087ee801f215c007481590ae20523e8c8570fa11f2642b87c8907f215c41f47b7916a1eda459c8b511651f3e45a87ce91c3238c470488791c6221a411c8e31045227e47b889e90e723dc43948a79206229a440c90311012136481884c9197242446547bb92121eea452c9091149226e484889a91072424441484b9212212a420c9091081236e46d88ec9163236c458485591b62152424c8db10912246478889090f323c443c47cd91e21f32447c8ff111d231647e88c48f5b23f43d6489591fa22523bfc90f0efd242e489877e920f242c3bf48cf92221dfa466c90d0efd232e483877e8c6f232c31b48c9919218da463c8c70c6d231646286369013233c31b4807919a18da109c8070425201640282129007202410947ff9006084a3ddc7ff0425003e3dd800e8f6f1edc00747ad8f5a003a30cc2470cb248521cbc3df072d0e661ef83988b3318142cc453b8c0e14ea29ec6070a7914fe303853e8977182425d445987ee116222ec3f708b9115e1fb84568c2f180c30c46158c061852296c6030c2d149e2968526a5e3094c97851dd8c1a4772314c60b0c514af612892bca593094c96452ab81ba4aaa961c3ff2585496e33e925a84cb093c132527f846e49fa94dc69b2535494e1fe9252a4ab0ff492a52618dfe498291ac3fd2469487632e921c82d3093c0b4524387fa490a469c3f511a546b62f591aca393013c8e44267849e099a265c61109950a9612982a48553094c15442a784a60a9a2d8c60d0b6111de1fe847688e30ff4238446f87fa11ba8d3c255234d131630884c48987184426144c98c221322284c3ff0a110a1e128828685070944141428984a20a22155c253055546a612991a885df095417742f384aa0bca288c3ff0a21142e1ff850a85030944140442787f6109a2aec60f0ab9156e307855a8ab3183c2ac42f784aa0bda178c25505e10bd612a82f4855b094c156442987f610a2212c3fb084910861fd842088470fec211447387fa11ca23ac3fd08e9143e1ff850e8aab183c2aa45578c1e155a312c60b0c4916e630685b88b6b18342da45b38c1a16ca2dbc60d0b6d467e1fe919e8c47182c31146278c16189a952c253254947be30791ee83f709540fd46b184a21ac297cc1ed02c54bde0ca92f591761fae47b87eaa5e719cc14342858cfa0a12400c8010425208647b882091432304450484391ee210a978c2bd01660aa240fc831103d0426084810500594bbe00c863f04d14bb632380212489493e273924ea107420c975c5170a5e14ac7e55083a10614942908fcca1073fa429b914c8a1b0ffc2864f7da106421429b8f7ca10714bc2958f749ef74bac7bd853721054bae29285211ee94ba612786732376004414352e7833e0732972c525229d4b8e3ce860725be13fc45288a71212240c45b889d251607f429e52e18f3a15d42e892d70462230c0e687fd90b21ff296fc1a50e6a13fc2cc52dd8e7a0ec230ec6030c394b6e33986888d8f15ec2ba8563165d1b1636386c50ca94b6645d88f591ee23d296bc6030462174430c52d58ce61a12969c047011d4b4615d82a6a59f20dc42d52cd8f061e243b0450d8dfe053428652cb963a01ec55552c987fa1a9432a52c780960262962cb3b17aa01ec567482f90ae20ba961c1430a1d4b060238161257f007404742a18c1e182c2c541b385ee00b415081b307694af60308286a57719ec33b879285bf093416f4c49989213fc62752b987fe050c28652b78e7a0eca887c7a1221d4ad63d283eea5670ffc28647c7916a1f1a958c04701294abe128867305054ab607882b8a55708e41e985f3254d4aa639e83b4a54f06ac0fb52a58d4a02ec15546cf8da61b3c32a52a38496027414f46298f4e18a2950c583195115be2b8856b0ade32da94fd29f0322062c771529f9e360624777529d892a12442409140a537)) (q (ReplayFast.packedGroup 6 0x233aa47c4850d2a1acaa46c00b05c151662519458a9170b8441f8808a91320dc42954878b3a11c2a42c04b2907050c0b05481902e09e2a3fc44b0b1951f600a802301c951ee00d80e4a8f301540c48082a8ef18f43228688a3e7012c8f949118d2e2442a3ad2270d5d228e40188a31551510e1c4944290d321a422d547384c24d5c201547190de201aa37c01104d151b642187fea8d704ec3d654698b3a1422a33c0570111504e01f81890522504aa32c011003a0592a31c057031202229f6c09d01952c8e35280bb05592c865918cc927da2c8266bc69b08b52c8e29c8cd70ad215c4591536fa6de21123e1c7c304bd518630480fb04254f769ee918b193e134c553545f8036038aa2ec0630129516e4058813101e472c3e7920708b6032c26f86aea8b3167491a54578a825156031842688bb02a434d845ca8a7027c9105451908a1fbc0ca544f9022236c388544d829a1bfc17b544ba40e1acaa24d2070d59511e12d9445a866032aa21c003000a0a7c8dc82e0a88316742fe543f906a242aa1ec2a7054a18ec0098268a877013c8dd5439813a033aa1bc389286b1a5c95154338f9a203aa18c0af054950be02b840ea85b150495c542b8a821114a14c671084d4fe60238ca182860592554c57127f12a965548aa5193e137c5534aa589e6136c5524aa99552328426e8cb4a84f4d5c12f46f98dfa1be2a12c7330eb5508e7d6831b203d50863d39318a83f1afc27886e4a83b08648e8541ba7c611da9b9c0fb26e5506605a80ab09514f4e11b80f327a61872a0bc0dd047207daa0ac035052219841889413811250463e18260a81f1c540b7879d046a50368f38194a81706dc3a385b4a81303f407f802ca7331e8c9cc5407833e1ccc1cb5405848623c2a01c5bf08a2133c8b35401847a18929ffc24123b14e4611b84dd27214ff611b84ef0c394fee38c817306994fe60b787150a794fc616a8338a647136c57c4847908e230a950c8e10ff12cbe11881a10b864c8c30b4b1d86ea4fc22b7c37502da1c5c1a6456d8ade2cec58d856d165d15be2b792a11a052c6662a8c210b062bf22b9c5750ae62c722b3c56716314fde0e281c71ddd17062e08c510b862d9a2e0c5c10bae2d7a2b3c57f0acd4fd60be855ca7e708d40cc4b19a7e632ac2c08b18a7e715a42b58b1c8acf15f42b38b30980705b40b78c02a7e305b49ad53ef834e07c29f6c58119ad051e0a5814704514fae58186a915fd4d6e3ce82350b024d6a9f4c1ab079e07c29f3c1ab04514f960d583b4a73f06b423285b6a70f01f49c34acf85521b349cf4abd957a343456984dd19e52af655e84f309be33ba55ecacf09b62af29f1c6d5021a13229f0d3e118b14f260b993c8a7c331542798a8ea5530f4c95453df8e6a4d229eec4cf09d2138455253db83564ada346c21f25e20ed2345c68b0c721a328d9d1b302392016402811c830708dc301811f0fa61f643dd88bd030618729ecc04501c14a2e301856b02de4a2c30e53d782a208b40e653bfa77e07329eac17506bd4f4e25c93d1910e22f29e7c17d0ab54f361ff83fd0b654f2e105811ea7931c641a553c788be4f0a9e2d3bd0331222e401888aa7871e043c285b72783087c8e853bf8ff6213a9dec7eb0ffd4eee40081cca773012c07053b7834216629dac21f0b6d4ece06593ad8fa22192416c7b7105907e60fc919303ee4eb409753b1847a4d8a9d7c06325614eb6023808b27114eae8e98164a753011c943802ca74f3efc29b911ca74b011c9d1d287011d4e86755907b051a40c29cfc6a523a14cce39d9332a6ff08c42bb815326fe4b5a900d1b704ce004c900539d913e22ea9cdc73905554e662f68626a72f054c0e5504f8522413a9cac8a711714e4e11e85ef26c54e46079811ca6271e8c989538f913622dc30e538d8cca1a229c5c0d924a10e660cf8398a713069c0d4802c87330efc1cc538782da06629c2c1ad03ed4e0e1148359059120163ec8804910b229c44252a983564aa29c0c61d26ff4bd40cd47bd834a1cd43de537d8f061e243b3537b8d664de63e888d8a6ef1c6c3c9537588a24dce36184b88df31be43c953718d860ada370d27f117a2384370536f917e18728ded1bd100d4db601e80cea6d71d141da53698e76178c3b353678bae4d963cc861a87331ccc1cc53638f4e189a9b0c40122754d7e03e811ea6bb4c54371535b8c3a4bd40cc53598f4617b498c5357902a21929aac73508a2166a9a9d1af06c94d4607d84baa69f1d1c2dc534d82a606529a5c71902e614fa990c6bd2641241602580e290031fd440047fd8ffa24129a4c1a50b354d1e1028118a68b19cc9a1c06124894d063399244a67f05bc0cc5317a62e064a99ec1ad0b6d4cee2929144a67319f42135337843e04ba99ac1a10b961cc42cd533388be16da998d21d244e1aca997c45f098d4cb611e85ef0c4d4cae0db87470b6d1b9e20984c48dc31b9c3b886e0a65308c430d53278bca189a989c5f126254c96024826aa647492c0e7532181e612e298fd3150dc94c7605880e8a6371eb442d53198482189a98bc7f50fd14c56983861ca62708f43135311a50e0252987d28701254c360d08731261713fc2cc53098d7a1b92983c8bf11c91f763ee811ea60b1b0c15c48e78ce64af2412c82511cd4c0e08f87dd0dc94c060e781210fb21fe297fc7310b31) (ReplayFast.packedGroup 6 0x3a5c21890faab9b160c48955b5829256d2a13d4272ac5572e26d8b98a86700ec9f6943304bd07f62678bc083371e2c3c28762832f066c0fe8196ab93080c0e64f15860e3c520e8c5d726ce492c0e855c798f62a6c26e8c8294f329e453a95c589b629daae1c069050d568e05695a2ab8348b41b3557faafe40fc2488efcab7f1e74ac5538f89fe4e3aadec5e70ec156c6ad895bd087e10e472d55bda06e10f473055b19cc6413421d903a967b56c459e85771a1956ee0369244a3cf1c5c8f39214959b01543dc4abb95762b342678ab2ab3b3984ace9036ab6356c42ba8b38ab7301ac2a48426ab6f0d9c1c255b5873a0bd22b9c5770ae556ce11a858102da1e7430e88bb0fd6210c9e88309032956c62c08c52ab5f004c00d8094ab5b018402f8366ab571e7411a85810c3903e600880f8ab530bf480955a786f62e22ad2c7bf0899568e0ec80e0ab1f012cac755a1903a21bc469559f815a0764074559d88624102acdc0331cb556661ba837d1715565e97b861cab2b0504179559397162e741ba8adaab2307bc07352ad8e6a4ab2ac7c1e902be563601180e0ab1715f4a72d4e50c3956265cc8adb0ad62e52068c7170e590336068800301991ee601b87b8ab0f112403194c0ab0b137461e47b9810e1ee447655838946490aa79d4f30e59560647a88deaaff123c24b8ef8aafb02bc072557b8e1e1c3462e5579808a0392abbc23903e155d60318424aae71bc409982e0aae304cca95556f80360aa2ab6c63d0c720d3ca51801d05ed551e01a9546a9231bd4a48545b88fe516a9c0c23527014a2e11a928aaa5f17cc3b4487d890221f2905c65b241552c62de952ea8f30a3ca3c5413806252c29e9c4dd27a54e1e1879412a42b08cc9c34b3b8ad248524a9c23112a51b1e3638b3aaa8308dcaa0556b82524f629c7c569271d55a601d825ea91f196ca47537581f64dd29aac1a526a94c362e4930ca21f180c887490f8f3a243aab1c6632ac552560219494a80f0efca035327847a4c9a9cfc5e9273d4d9e1189366a667179c99948f1847e23c2471c24b11c5230612388c0aacf01248dd55658206497a8d6c60d2359558e0218402aac3027414ec6970539557e2ce847482cf013c0f6832f02cd07e611c81f8aabb118c08384c4aab7018c22392b0a79f1c8c9e755518cda19bc3c954b38ce652ca9e8c717069512ee9e884ba954b55445525559835a16d2aabc23d0c455556323863f0d053afe75f843b086a44d275fcebf085a3adaaa8d5512aaa13642788cecaaab554455c84d71599554e34e8476aaa313bc27684d51575553e2f4850ea317019c1144aafa3162abc55884d9197d2abe27784d5155d5536aa684ef09da1384559554daa9a2b342718ab0aa9b13c42728cd4aa9708e407f8228a94b0c6ca52554986420c740fa5547851a1f0c04155458df20bd28d2c611020608a24a9c5c30c2d25464a889530ca9340e30186071a052cee8d28b3b234a159468155438d9a19529e3c5e108be4f1c3138215043216dc3c591d0aa8303c427991b324fd54fe07984df0d7a12eaa9ec2430c4554ee05c85a508e954e605782aaaa6f1e143c58760aa6b08e406e9268aa6708ec1f755318d7a5342a97c56112064e54296552d846207326a2cd451a7554ae37882dea71f1e7411a938f155135fe18d83091afd54a626d8c1c91e7226c4794b2f8f3a2cbaa93c4d1178d518e0199462aa4b1d8c2fc5523804611daa7dc60b0c1e53eaa90c1e92771532e41b824d118a0b8434794caaa3f01140948092aa3b07a40b1551b83d6058aa8cc32129ad545e19081412a2b012c0b25513815e0aa263fc5cf19d52c2ea898c7f1615544e2b48581160d5446030950f808a1eca8dac23723695436011801302c1542e26e8c4090eb015443a550990ca1f449f6550785f2058aa82c4b329dd540e02392bf02c954060f6832b02c553fe027832f236d53f638b88caa9f710ac2c453ada75a100aa7cc60b0c1e1622445c88b0971108e3078611084553de0a082f4a9eb4c1c37154978cc6525aa79c8f5119953c62519254a9df016c335840ca9db21e4a4f54eb846a53a63ce94e78c2e539696c872c80b301643d654e386fa475aa70c1ef0ec5537e307860d0c2211c423780230c961442a6ec60d0c22536e05d86a508ed03e600d80e081ef03dc07c87aca9b3183c3069260a9af05040b2537181f64dc2211c447084553563c6878703da1d8aa69c2312502186aa68c79f09e64a0493f4c7f8ae231faa67c60f0c1a53326a2c5211a8953360a1850aa4c30ffc930442380c6108aa00c7a30be2500299cc747036e0ed295bc06d26710f461e892b6a4571e849155337842a4cdaa65c3870555532602d8278a98f19cca5154c585c246e4a1a54c3a9860c1c1848e36a98738f418d8e54a8b7027c34a945aa98319c421254bf8c960aaaa5ec39b254952ee39d85b0a9731c7c32a54b78c864912a5ac6a508e952ce15d9244a963125c08b80d0a95f027c24580caa95b17d40d685fea95717d42ff94a9835a16e2a53c39b05e952961838f9aa93f027c34a949ea9470d3c14354a18e7a1d8aa4fc48b08b5527629c858ca937127420154998f121e0c3b153f58e464fd2a4bc04304c5471e04f86950916471c22d5495807600d4715549182760bfc170949104c5524e2ce92c2a92320dc4055461a8c2))) (q (q (ReplayFast.packedGroup 6 0x14dc7b241fd83fa5bfc2739526ad9b5b3cb66570b8fa223643155709848249a233bc677050541e683c8ea9051a40ba834d0691d1e0a3480b570786ca0bdaa7ac79f29ea186ab82d3f50b1554a661195291841400e33296469cf339e481390031ccd39e6b829003051639e2b82ce9f051a41c2801c291051e400ab81c16d2c1308c40a99608a47b425491e8ece83fb2f240fe8bd2ab97572c5c95701915a125c2478f2aadff2efc26d8bbcadfb134467756fb87ae066a12dc05504b55be6080812e99af02a466b56f78a5e390ab7ad029090e40aab79c23f2de30f5c95a527180b649c27d7cfa70a423eba9abd49726ae558ab77c33b2d620ccab76d23b08f6123c76356eb8cee4912b74c67705864912b73c5372dcb149487956e3adc6390c2908e4aadc714dcb70c5251d695b7ea828f60ad970a34b6556dd891e59dab6dc4e717215b668fb845aadaf40e42928f5cadab13fc0a98fe0ad930a34b6456d39d36408c146906e94235b4c27084ed14215b4e50684e3148141b68368e73ada639cc73056d3851e0a447fe506da0da407c1468e96ada31b3491a96849ce70a2c73956cfad9e15f42bf8aeaad9f2b9c2c18bd4ad9b2ee42ba8bb6ad97015440656c980aa1974406c035101a09828bfd17f22aa145c8a8517f8a5614848bf55dd84aa5772b63c6ef0e215a5e37f9696a88f0274a2356c5807e390ab61c65d04c15b0634b809d26f6032ab5fc65b24c9422602b805521115af63cf9280ad7730cc2c08af6ad73051c28556b78cba21d258cc017004a03a22e1c1a10b8654b22b9c57316315ad63319426ad67162cb0985f6ad6305040b056af845a4e5aac0d5810dbd5ab622f84c4ad57035406d91aead53085c111812ead070fec226475b8e66067c3ad47fd8e6206842e585988eb71ff43ad515dad06336a3c8c7910d3e0ab48ae80b304515a9e54b84d5152548562c19214ad4b48b49fa56a380b609ea917c7950b0248bab50c13f02c15a7e209855cad3b1714b2a569b89a633b2b4cc55d0b195776aee802ca9cb1e7438a856929c95a5e0a6850ead2b0c44ace5693a7ba2abc551566985c659a41d95691808a0242ac5c2370f3a13bcac5568f842a189ab46c41f00dd1f0e3e18088a8bf0044a2f567b9d9659ec88356138f161e3cb09568b82fa1632aeec791028a57728aec0b722b95a26816830721995a1e2438fd0ad0b040c262568389ce136c661568181fe01bab3fd54b02bd209e01a882684b700d4406825aacfb01a4b36515d8d3e0ab275fcebf1d96451c218915cacf706247f14567a79e159a0bcc0ff02f201ba2b6cfd91fce12147e445678ace15b2b13d6332c4d59e68a391710a3645da0e8c23103a159de32d87b8acdb1e2c3c887852cd959d605680ab045159ce0338424ace31a7c154566f816e08a2b36d2bb051159ae0e980e8acd308741b156678022006c0745665809603a40118160acc71e542c085d30c2d597e3c5878f0a06597ab2cd6590fcd58262bb85d12c114ab630192ad12a559862e181a123d947c6116934ca32b013404c43cf8baa47c2175c3cf05d64652b2fc2eb0e014f460a992e0908b4f4442288bf0fde443c29a8194acbb13bcb0b565b8a061c029b0c4cd26c159660d087ba97c303c45f056578c8a192c36b56558c124d5439a9648abc305b4af05489a9120f12ae4c36306c205e4922484f8f3205442eb95c8872f213c1cb56538f3a5942b12d625160215dc62a565182da58b2947c19f07764a3ab27d2f50c2d59360d583cf05c60ecab25c25104aa0d82ae4c22d0c2e22ec45c87eb0fea57240ca5649914e241ab23c66d0d0959162ee9643a80e0efc0cf93beac8319b434155438da2550ab1fc2eb076558f62e881530a5a4bd40c9563b8032009c07456398bde4c62b1bc79123a60582b1ac04b02c158ce1ff83fb0aa924fe49e893f0ca926c64d789b10ca926a64d389a90ca958c61738362ac5f0c2480a562d8aee08d40a992f725ad58ae0358366ac5357fc578815715ad589e8d8855aac4b15ec2ba8afcac470f5c3b15621835a143ab0ec7992c39587e0878228ac3b174c30a561b84de3deab0cc5cd0b9e30d2b0bca8709aa2a0ab0ac3d30ec534362ad8d0d0aa932ee05982a898df32ec3868c6ea6eb33743868c76910b4d544429374ac2716e410e855cac2308d40b696088ffb1ff40e6560f8e1e2fe299ec5eb2679583626c84e51851582e011801d021d18a62c28628ac134bdc296560782fa0d9ab02c2432731580e0cf87feac03133c542417382e614f2affc15302aa2d42afec4f309b62a1a53bc235046629daafdc79d17b15296a528f630612404aafcc3c905ee0cdaafbc063098957d627f853cabe708e48d2535d89b608d49ae55d982da0dd4aec80d09a1b05dc28743d185c60f42679c16d27a1336e6798d0d099e336a9b7c79d26dd57c638a853ea6df08d49b755ef8f3e1872af6c16d032957ae3cf8614abd3178c2db55e790860d329b7c56f0b024dbaa08d41101055326a648eceabcb474c0bf55e38e2e0dd4396535d8f3e4d72af0c19f2bbf4ef40ca55dd829208a2aedc4d709da30eaaecd1e50331575e0db81af0a1d57560be8364aba713b45455481a902202aae8c01d012142e629090b8a84f010ca135449a892203aa64d14b086245829fdc66b2991477e8ef93faab9f085c8ec50fba1e2) (ReplayFast.packedGroup 6 0x237400380a90c5e20c46d482b710b2368414682789ac7195c6b1803711da148493e8d929ac734c468b804324f935366a685311a5d353642d88670c7a182430385210a5614c429b8e1b1c2a35dca1697791bdd00062d0800100c6014c3328db30c12181c29885370a42353442d88670816361c6b18de89a9b123cab1927d1b2e35346c7803d290a34d2000c00125a637c26fcc52b0a62386c70894931bf137c63328df10a6e353270ec2af05a537c66d9848f0086558c43288150c32355eab18865102a525c46083111aba0f946ab4db3800236642908d932ac6216c432881510ce36cc96988c11af936ce304860700a6018c2058df09b27123470e4d878cca361a000c1110c7a182430386030a5614c429b85211b66123cbbb84f7111a223c433885d24fa000420586651b0e35346c7942d1b2536ce08886570c12180c6d98e1d2eea100a70ec49108f618ec6ffce211a9237fca2c8e189b67010c6ccc6651b31168631d85a11bc236cc24b849308fe34e46ee8dcb28b2375470e91f383d6496a70ec63b28b2375409a8899102a19946c1842b0cae23046af81631c3a0be468d803504c504d637786050c0e1404098813523e6357a6d9c5a11bc219946c1842b0cae36cc6e28433086a376468d93af1016204c40788670f9e481caad8d392e0304a48f1555b886a346c30486070076556c9f680cb1b46001c208866b1b3659fe03094b2aab7182430384f10d5e48443178da30822014c02d94b31b354ebe6f086651b0618f430093af1a72230401d921d1abe186417c8307008e4ac46dd8dab2e2a478c02f95b52cfd4ebe3328d830c8218fc31e8601008a23046af8e1d1bba14746ea814329064acc0ef81d30a8a59d49d44e1d808a07acb8a81609b67168470e8dd51b66496e2928d5e9b67168470e8dd51bc219946c1842b0cae4ebc68d80351b6634e4aad806d1b360a3492d880b04bd496e02591cb2efa372c28e97731bb936ce01a86ef0c0a181c08b8db31016204c44a87cf0a02002c0654db3a43a5c041888307051a36cc6d5925b1b35556e01a86ef0cae012caad880b24f236ec0f4973f230a5e0617c8262ae7f05046d5830704c5547e031951eaab7190431f86050c0e472c44a977d0a02372c09880b1005938762d0842b1bca376421f8d1b00c638749588d5e9c3b16842158de50a5e37626f2c63d0c72556a2d0c42b0c8218fc31e86390c0210ec21c842d1c3a37946958deb2b0e018c2908e112e7e14dc2988d732586386c02381430b4200b4083822903c6520a6f2c63d0c72379468f85211a4e556e2a0842727f300749594de58cca556c6c38d630a4237a26b1c0430c7a195cbc08d3d27f2525ca2d85310a6e37946f794931ac54fe617c831b27f2358abc0c5310a6e37bca428d62aab718e4a2a85410a4214dcaad8d6e9c3b18e46f88d311c3a51542a085211c315dfe05580b123a15df630486050d2a115abbdc04901295de602b840aaeef182430195632eeb5d4c27b4bb38c12180c5d9577383d64c7216fc6f505bd5dc635e85d1273b136ca69453fabde4e7429f576f8f3e186ab49c7550cb21ab2444c0fb11114f7627984df18f13256b4993dd1932137464a576d8bc650128f3c58323cd538e119807b29c55dae2c195e2a96b02eca5a576780da5d9abb4c3db0ed1461e8c38288aec35d8418d83071f295d9e33e842495db2bac576870915b95d963848c24aec71c7c2ad57619eba0c24808575f8c8618ec344575d8df20bc2637d60f18dd4efe5a2807b15b10e660cf93bf07312946b078a510e1a2752b07c7072c1d5d6e37d86f70f255d6638d87930df61572babc51d2071415629090549ed314c429b8f689767558cba984f4962f08b41178a5895472c5c551807b17655d5627d97539122217a3a2d2350e8a1a941da575182b60574084530581f64c126dccdb904515d3e361826f11ed47e60a98565032a47e429e574d8d7a137c981574b8e2a15c439655f182de15c4af8574987aa54caba2c79f2e895d1e20993e2ae8b08dc279861cae87559c0975741804a11d2b9fc54f00d6109ab9ec6790f255ceeaa88682ae734a4c3c957378e1a2f6e5fc870f17b55cd612882c8ae674a9416457318bde555ab97c6bf26e71e6c37248898d864dcc44482b8a87f18241f186c3287e0ae23f0c03f04c21f840ac572d87fa1292b95c5ef28092a7603f8a9cae53018c04957278d4211bab92c67f0d0203aa98fc79b09da4c7aae0c17d279e47bcadd95c0ae474dc49b98889911220cab90c67108921a1aa69c79f29a5435e09a813321ad51e60199478967716f459d548583d65212af4c73b2bd158c638e963099e70dd467953518d864d42b80c65d2ad10bae3a082eaa67b1cec99e55d58e465752addc67d2b754e7e3a1939ea7b70f4c9ed488b8c12222aa45c24d2915503e2b4940ead7b5af4af75241a4823d06b808f40ae3b5c74b8fd71f091e125c78b571f9e321274878571da21643e42488f1eae371e7430b571988fe43baa84d50908055c5e24d848d1e315c5600a801d01295c4e32a893f135215ac4d0531d89464c72b88cc29185e136c618570f8d3a11ba7a0cf41090212448a14f419e6a11ec7a0570d816e0e9c0a481b8adff19b436b56f588264f3ab67c0b90b5606e2a39c663008651caae5d5cb1735549e2928f2e9def5bd477b4f658a42)) (q (ReplayFast.packedGroup 6 0x1c3468596231901245e13a87f70c02245c2a28cb108ee02d41144cb184ea245cb4b85450fee16ec2af86050c02080410786030452469405a84c10216557c6588537166a34243838d0b0be62dfc68f819506d20dd48fe8c8a9a3f1de410482010ee61fa43f787f511f6073439683b906d24ad2659cd3d0896045c68f4cb18a82181430085850c3e17b4bad850f002a024464b842d0876347a64bccb30e0e32c248bc2750fee245c91a846f0a42181430086031a8628442488de9199e10b42c28c96922f245c13a87f707fa000430486050c02180c25185211a86355c51b8ce710ee118c508855d2362011cb548d271ac7045c5644d5787fa16142f7950d0a0211dc43b8a110aba088c676c4c919d31b24b204a118a9212fc11447b58a6e35ba13ac7f70b3a168c13a8ced0f6a161430f85e507fa000430089170a0221dcb9d86c90f25245e29b85211add1ed6676846b00021fdc13a8a110b4616741fe86030a6e14846b78e19091e283448b81eb009617fc0718d5702221ed43d08ce8922f0ff4301848f141a21dc30092991a860ff43018a0d10ee358c6b384130896245a6b3c603141a1ed464c80470876349a6b1c6032a9a49ec64c844b1a4d355e081841302c65bec2644d4988561642676c7f704ea28449218d4d091e12446a44a118c12180c50842758c12180c13a8a118bc2179c22f89df99e21c1c67749bfaaa2195213ac5a30b3a1fdc1fe80010c0237542928d5f04ea161430f85e52e76543423986c90f2621dc280c0170052058213ac59d04ea14044df8d4c8a0309d42ce87f707fa14042c8486d942227e23dac3fd10ee46c42ae86710d051406209842b0002182430286071baa371422586ef1a36015c205886d0f6a140409d8dab04aa21dc2ae82232c8e13224dfc7f707fa000430486032486287c676918909d62ae4225844510ee245eb54855c84eb1fdc2af80010b22355c21585a50b4616741fe87730c0e180c20993f527c6497c111855d0e361c7c9648655048a0954522891712ae26fc4ef83b70e161c144898da31b8a27bc13a88d3053251c26abcd4d248634e469fc4971bc133a636486010c0655443c9871b0a8e1954ab2892e8fef1a8434e8ce90b3a11942348ceb1a9a125c2dd8d3f0abe1824300820904021dcc3018cef0e0e33c48d68b7716524e5c3fb88f52bc6322439187a50f2535363048603197e178c662ccc50e0e330a675ce190a423782674cce919d6378469f86050c06333c2fb84910a6e35240f58d7c99d7190c6ab8d4c99d31824302860308c2339c2f68ce90e0e33aa6abc6d90002355c2c286829aaf18143018c4a9a9b1a8430486050c0634fc6838ce708c2333c24784971a7217d42fb87a129c134fe2c2975e9a6b15042ce955f0c961422698c2bb2b75348602680e09a2f550c26184c90162042c0164c439aee14bc70d4bb38a5214d46b948dd912221aa44cc44728ad116669f8dfd08b237da193c32729ad225630486050c0e180c67c841319cd22363d193fe90ef1c6ca5c482f8092517227ac4212aea34ac2a08d26881300740b04135897e59ca000c63b0002102427a8de1092e11fc69c8dcb28b2375409a8899102a47cc3328d831182357c025931c8b4307b4192816289eb102400085a10c12180c6f08877112a202c44688d109ee13d408886d90cca360c46e84a31b961a5493a8dbb03de5df443f882f1182357c9638da31c3a238a46ec111112a234446e8dcb0d2a564493a8dba91bb044431d94591baa47cc07348958c76472c44a977d1b96516409a8dd490ef000443b8d38916701240318447012921de0008de10b4218f4304860310ee13dc44987d1102a19946c1803b243a23049f6861905f20c1c6af8da31b7636ac0a094a690ef00046f08409022e346c08880970cca360c08b8d1b089621dc6ec48b18026023a43bc03b0c7a195c304852f0a2e357c6ea92c30b3a372ca2d85dfa38e1c3c90e4409800218143018ddd0cca37846c184930ea621dc69c840911ae236445988150bbe487446081bb05f2058c6af44099bc2168424987530a3a375432b86090c0e180c359862f10f613dc446886708122ecc6e2487b8222045c68d80970896345a43bc0010b4237846ee84930ea61824302860311ba372c252977d10f621dc458888f0bbe13dc0dd811101cd2376058800111ba346c0948ddd1bc21d4c90c8d3127b207a429a8d5e91bb00046ee8de1092614746ea87530b4234840588de10c76182430188dd08ee310461d85a90f461d8246ec6050c0e117c46e8c1f0826310a698c6090c0a180c3b48c5718824f1c6284d218002377431d92431bc2124c28e8dd50ea6168446e8bb39766345e2948dd89a27012c6af4bb3888a379246ec63b0cae18243038dc527c6015ca89840b1b4621ac34b944a8ef702c40724459a90a359a108c58524d501d602394828003168431e80010cca358c42d88651a9a472c40a80751a62345c247977d0a423484693859d2586230468940758b762174447885b2396205c31d86090c061484108848f2efa13dc08b80751a6a363ca2c8d8880eb195c22c8075284d116642d803710ca181c43386090816205422c46df83d64ee222cc61923965df4290863d292e355c17c8df92a36350ca168d3c842318ec3bd86090c0a08443b98d991b265ddc5d981171a9237fc36f845908ae) (q (ReplayFast.packedGroup 6 0x1e40408dcb1abe36ec23f977d065e21fc6c188152d8512f6341855f0c0a181c25e8cfd165a1c1c3868cff18fa4c4c3d18b7b02a61de41b4824307ae0fba25ec6830326181c3a187f7278e1cfc25e47f78c12181c56347438f4627da341d4050abe161434196050c0a178464b87430c0a313a3a1c6050e0e2cdc48b8bd08d0716140c980010d061e8c39f87430fee27de2f1968f2bd11fde30486050c02282c65e8a090986151c20e80eb0f251d0e30486052c821b24a9b8d4d19791cfe0c9873f08b31234290849108f614dc22c473f83261d0a341c0010b0a064c304873f0fee1e1430f87a70d0619c42618cc509c6100467a85d91bb91fde39f81930abe0004304860504021fdc4fb932713fa330c5928a15142e2dcc66e81532c1e1774500878f0f16550cb2f85030e02323c562c2d52c85280626191d10a82107410f887b0b7127f63838b27122e2f124fbccd10e0e334a3fbc73f032610043a1cdcb08fe378239fc585032618243028c9714021cfc9e187f7283a189a39fc5850c0a325c30f86091402064c4fb89fd00021cfc3fb8ac509861d0c20e8654958b064c30087f70986151c3c949f787fe0fec4fb8a25ac26130a39fc6090c021c6c39f87930fee28066518707194927f6500870713f921ee39f87430ca91fde0008601196511ae36491d08327064ca02800107fa2cc43fb8a25032621ec5be8ac50c12180c3fb8cbf0c0a333c2358a0d1662064c1fe80010c02150428285ab0a06550c5998531099235dc6a38219020649ec9d48d2e96fb18243018cbf0c0a333c5068ac50a8214142818d17166614c40258d76958b14842988e1490f7289459887f703260ff40008ddd10f634e4562851d1ba92b163048603197e18146678a0d0a8214142818d171666344a43dc1930fee2cc451286090c0632fc6ee8de10ea6147466c8dd52a6e1504264810310f62ac2512ca2503262b12598c7f70326181c3018b3119922894562cddd091e3882512c48d092637824dfc6070c0631123fbc7f708be181c4df86090326180ca028ce0937f1fdc22f81930c122df464e8ac519ee26fc29887531bc126fe5be86090fee117c64e8a250b0a11940c980010c022f3470a89bf194f1e9c3454c9d96fa1fdc22f86090c0633ba5e6c5211bb926fe1fe85a90a0626fa5bec7f708be064c2af86090c062cc45948b330ef20df45e34b338a6e14d46ee4b3183265012562c7a324491fde0c994050fed1de63bc8201041e1dcca06491781022df23fbc6050c06342451b819307fa1c1c3868d0b1902164422287f70f425c943b047f78c0618143048ce727c61e941eb87650f16132408182d28983040c264440b8c061814657860919ce32c468341938c0a181c30181930816130467c85ed19fe1c1c67e44c18c12181c30185e108be3382205c193081613045628445193a55942c585bb0abe181c2f185e5122e1fdc5988707179a2ccc03d8b7d86fa347a598c2090402083c3038b7d16622f2c0a980c5039601ec98b4c9d8c12181c3018ce10bc62b1e671870719c92b1626080010b46064c30086852aa2187c2c54ac18a42346a260c40b032618243028607198e337c67e87070e1a33fc63e84c119f613ac56081032df6111426444c18326181c302840b19fa1c3463e870719fe111430386050c12337c3018cf90c3e497c05a84750d42588a205c1930c121814303840b142213046638cdf194e138c2728cfb2aca2b02508c6090c0e180c6648ce11952138c2728d012aca2b0a260c5a50b3a102c0c986090c02181c31085e30fee130464e84011b8a375421a85251a36357c94392b08983064c205859d0bc617943fb862114221304675848f092e375469c85251abe012cb1b4a118c0e1324081891709ca32b43838caa922f2b1c3838ac48fef181c25ecccd0e0e332a205c1930c0a181c301840b199212f4663440b8326102c2c384bd8b4a064c3008621084212fc33895b90451108633884208817064c3028607194e1394560975f0c0e18143048cdf0c0633e491a970904eb19c4a2a41938002181430086030fee09d40c984bd081648d42378475016a245c69c8d3d099228443108d3f199d34f6300878519671e2c364973a922f18143018585082617d468484c90e1a5bec640440b83261824303860308f2128c69c8917085611142258dc51a36045c02b84f711ba102a48bc9170d1532c62788ac9020632c248bc19304ea1fdc00086050b2217b464b86890ce2371421a8d1b2b5e025cab28476897b064c13a87f70002087c05c847508ee128c48b8cb10d9212f42644cb1ac821a0c33884c8922f34e430286030b0a112c68d93371ac5064e13a87f7000232c448b821f017211dc0c9858519da09d40c985850fee32c448b80b908ee1fbe00084bd883a1a220c9c2750fee32c448b80b908ea128c23c865f0c1218143038603166a064c038843b11da4cdc657885b159222544338073081632ca0c9c6050c0609d459a8cb1122e08742af8201041e1dcc25e814b0a1e14dc0c987ef11f634243868d1f2bc632041b49631191512f613a87f71962245c05c8477043e087425e4cb184ea18243028603042e08643108ce7196212f625e84c9112a164268fc7790402083c3b991e8897b1e3c25e855c996309d430486050c06188467382190a8213243c587850c0a180c3108d090e0e) (ReplayFast.packedGroup 6 0x386a000c6090c06277c30386030c1233840c9846d0a0a287c510841d00f2107c22686710002140c32a933d08d21162236c6090c06000403c8193083e10742268671143e288443d85b10b7206c427a441f800201e40c986090c06288450f860719c21804ac385eb083e155c2aa87b5043a085c0bb88770b7211b49d4441f8c12180c03c860719c24f3c6448b290a0e2ccc6778375083d17ae30486030e76277a283c6070c06182467081930a0a167427ac9df0326182430185e70bd6116622c8cbe88d311944ab441d80f21824301841d193e25cc33886030c12107464f807908d233bc3018609193e15e42834469aaea01e427e892f09ea10ec6ec441d832601e40008603112a0ffc48b85030fde27e4aa189d10a9a107432a846923a2087c0818aa713ee32d42758c99266627ba4fbc6010c0623fc4f7ccb90e0e32da4e8d5430986132423482232ec619523f7c0790fde25ce4b98dd9085a37aa4b9c433087237123f7c7ef122f064c03c86070c0632a448b845f13a219c44b949d18c0e180c4fe49178c0e180c4e88ca8912b064c3038603112a32a448b845f13a32844338807912e751544978dd9087634aa497c43f0872346a48bc1930002245c2dc821f19d2474248bc1930c0e180c44a8a2d145e00043c5887b0ce2130a44ac0790fde1de2436c21f097e16e20c9c6030816181403c81930c0e33e43048ce70ef222543f747798aae1554111878f09911cfe11c92688b130dd48f345079c2214846ec44bdae82195220fc57b0ef1064e0c9840b80f249aa0c9c0790002182430286070c0633e46738193195e102c20f841d0a9a12f439f8103020e12fc56484e509e2333c6838507002a162428745078c06181451b860719f20ffc300802d0a0e05340a18655176623fc62184a91a1617e40f7870f190246ec19c473f897a18143018193195e01e439f8ccf09c6341c2c48401258637642978d5e8b13181430185888e7f1824302860319ce12f48e8860719f2102c20e8193146e0ffc00084610caa1a1c2c4cd090c0a180c30087071a161e84bad44bd8c0a180c0c986090b12339a205c6030c0a064c657860919ce0ffc0008ced0c06181451b860919ce181c67c80790002088c08197630ab62b243c7871b09ca130c32a8461199d064e30186050c12339c44a93e318c601e43038cf9279e322c0008193199e102c68384eb1592040c264878f0ab659f45e7826f1b3e14ac6cd440b912a1824302860319ce181c67c86c924be130c11180b508ea342492486a10e0e1c343c18d0b19024b343b183db0bed064e30186050c12339c44a93e318c6181c67c93cf191628dc1ff955d0326088c8d8817b099259b42268047179e09bc7be4193aec649243c7871b0986118432a40798c1218143038603032612f403c8cf919ce131c205854109865a1436482d28817064c25e86090c0a180c03c8ce70c0e33e4100889508164744081873e8f6b21b43da8dd490db148492d473f8c0a180c5648caf166a01f404b8ac11a4d102e3028603097a01e40c9860719f218246738201112a1b24000840a8403130c262878f0446157203cc1930e7e01e41008445098613143c5821f0b71080639f819310da130c0c9873f10da245cb4283ff097a000430186c90402179c38085032a86290449784eb14191c0630386030e023402436c44500f11c0630386032d0a245c56185e709d63322100c73f097a0004303860304021a0e68287071a0508061ff85032a8629143838a4880f31cfc25e81930002181c301807904020ffc380886d1a0a2924341486d8e7e064c25e807904021c0436483ff0002180c4b989170bce2844436868292e7064c39f84bd00f2080438086c90c0e180c2a08ca91a02138c66489578bce1292380c6070c064744261821f020615045618d05195213949998cc8840301e439f84bd032600043018201144a0fec38091d11402087c52487f78e7616e2380c73f0b13000467442018fee181c3018d0519521cec2f385b91992087c27191d10d92340203cc4bd0b12064c5048209000212f439f89f70e1e157c3018a2507f608048e88a01020627e44e889ef125e13944ab8a0d00f217a44b9420183261cfc5048a250a8e0fec10484bd00020804301878b295228544fc8b6f191a550c3808b1b05aa054cb224a15800212f439f819313ee16ec5048209144a0fec2a3878b295228543a585ff0b721b2420f870f0abe180c2788aa1158a27444f7897300f2255a562c1b1036a08541fd802d01b65c849344a158d921e2c10086031482324c5c19543142a2ce2550c78b0402180c4978a691542550c52e8a158e02054c5624a098002064c25e873f0c060ffc2c485410a06130cb4286c92a8627e449784f1148127f626196850d922b0c2788d0093ef1fdc48b85410b11245e26184c50f164ed23fbc5b10b661e2c9e0473f897a1824301873f13bd01e62ee815300f1083ea2d921c841306dc9a74079841208041078773077e1d6c0e68079262d1cfe3048603097a064c99e873b0e7e179c65f87f70b7206c422cc6030c122ddc594845902a6372c6af848102c2012c69c47f78c12180c25e81930e7e179c65f933d16ee2ca422c81531b96357c24094851a711cfe3018609267a2ddc39d85b7042a180c304855f1652054c677870d0ef231e41b496f08d07140caa140798876))))) (q (q (q (ReplayFast.packedGroup 6 0x26626eec66304bd37661fe83ff0906146c8b54dd58d7e1af46e5c9b71a3e28126e2c3fd07fe44fc290916a9b77196c357920911d936ce33596a29b570ffc8414da993ca4fd451a4da3804e19346d0c2a92551367e2df88849b37179c6a14d9987f60ff4b4247f787fa0ffc3fb4d97846e04726c9c0f11b1f08dc8d9861a9b1317bcb964d87ac7649026c1c3fb07fa33fa6bec5e31a8512b61fe80dd0be612b26bcc79b01e65d326bbc357050d25564aa8209128d17ee1fe84a90bf520061178a2113e2256430480f307be067c6b98801272d35ce1fd83ff02da05bc6b7c9e127ea28ba6b3ca07166a4fd44ec4925924a4fd44954d63842a0fba48cd5ab1231357e421856e9aaf4a0430a4a4d9aae291c3cf8a4c9aaf1e6c3ce8a429a9b0ff45148a3f1496500c50c4d4784760f6495a49cf859a27f24e3c48522cd25be4e389cf128603cc59a496592ca4fd44b74d4387fa0ffca5d4d0589d2134c51049699a0a25a269fc2e3066534f69c9802700320ff407084a69a5f17946814d2b8afa4c7a693c5e91a05347e36a83fb07fa04342654d1b843a085c0fa4d17a2fa14848a94d1387fe34268be91530a463fba682c9390856008400c891b012201f46828d071d72148c7274d078a3e146c7214d0587fe392c76985331d69340e0d693cc9a0317642e28a3e99ff1b242614cfd8e7a1d9267cc7a5047633e23b5c10d0ed533ee1da83af0f0233e6aa4974899ef0c5c80a4cef89ce1aa4a7a4ced802a004c0ee81b899d70c5c18c83031ead16a63c985a918c533a6ba984f899cf451c29b8fe299cb02e423b4c8389aa320a671c58102da0dd49f94ce1acea587a53ac4eb09a229d266fcf67060e3e7a66ec59d0bf133660f5955699a72a34ac28c5299a3123c23f9034999f5aec6174bc9979213745e94ccd890a43fa665c5e723b933269d3852f0a563eda082c105017208a25e1cbbf15c616045e14cc782ee1562662c7230709330e3d294a0997b14a47e74cb98a6e14ac7f84cb78a5614847a54cb585520a9435183b29967124401e84029963125c7814caf807a4eca656d107091e4442655c10301fa11ca654c6f105c1329e653847b090e3d12653d16509223cf2651c389291a0a7a595c4dd1655327e81682911d4932763d78684993317cc2574c9788924f8a220c4ed2bde22ec43984ed0881324e6498c9714da020452a4c9780fe01f456d4c93971e2a0c03d8af4991f1c8cb034c8d8b3a5a5a645c4130981322624e849721a9320635085a308e931f605d86a50551318ebad850e9887168cb934bdb8b3a143a5e8c307062e0c6c7c94bcf85f25cda5e6c5630e592f1e0b6946d19e52f1627394d29767067c1df81ce97535a948fe4b7da86e0bfc44b880b243909de41b82490de204cc46287ad04ee54aa5bdc64b0a1d22ae3079376910f1be417b44b98bb64a3a0ffc4510e6a06949aa859b115607fc44384b896e70b049224b3f873a0bda59bc69508fe1aca090c2bb296e216208dc11b03fe048259ac3e102da200a599c21d07652cc62df84510b37186c9ca859a965b0a3c3964b0d8e8258fa576c5bb28092b2620996848dc313cc3704ac78be65da2562c2a5016659ba561c3832ba92b062bf861c95431afc524c79f2e8a13cc9404a378b3e1422508c7951491083e32e820e93975b9c7d74987a6261eaca029639146e0f944e5926b0f5658e41658a11047a182c1688129024a0e143458585011a022cb5c8aa113be0ff49208281130e26dcb0d89d89543093c12a8338930f26144c389de949309bcae649cb8f5658e4a029313139628dea99974903de2734b8e8a3715da29245fc870f167d29261bc8a458e0e2c3251bca3706f60df4520c707175128de5fc837717b5272e1f289ca945b583c9ba4a25ad2e4fd24e6cc330e1a2fb24e5d26b139a4c4c1c187ab2c720b2c508823d0c160b4409489ca939b022c031858d144a4fd4b4b95ac939755dc0d481ab043a4fbc5168a370f1e28940468447098211c492089cb0e1a30ca4e5c9cb139a277a51bc3672dd25ce49a14a2d83560bd44a6c6450c7a1a124a5c94d129600b2512c7230b19287e24a84931e690b7e09d82de942349ac2258a10942b57941144a11847a284431381d7008e182c9884a11942251fc9354a11a4d616146534973891e25ca506c491093a4142504d257092e123c798420f8076083a500c6430c761a124fec6470c7e1a124fcc6490c821a124fbc2532e6927be9e795bb2ba90b96172835e93bf4e240f849d1a4265d0a4dfc0390382033a4b9c90d092212347a849578d2e1aca497d3792871245e125809d0f5922c61249270912b139c61d480589be30ea369c6d31bbd1fbe00d88b08f6b481c908476f89e62f1a369c5370a421b4c6bc476da76623b2380c47b2db2558a369d4cf1c2d1a0e273976e8c47520412f4601835a08f42f281f48bd717249db450781e22012282c76f0eda13fc29e85990a07229c44e44f5acb20652236c6d30f2506d62f09404836306d40d844698482188a22cc4130ef1107e222858c883b0e0c944440b8e761d9a0c9c1b70e8e0eca03cc1d702c100062058001083a01e420989be80f3000403c8193083e10743038603098613143c786c9044649243808682836306c40164001832601e4000841f883e14ac29485171bba16746ea441f9bb214842988e110b3a) (ReplayFast.packedGroup 6 0x7fc253899d03fe1dfe25393131b0d1b8e79685211e85149e35e9654894f0ff42f68ed3094d07fe4d281ff05a2149c7f481ff0dc6069439a879d133a247c27482371662360c4cf45278dc607fc50785c5139e27046c18a21110a37f429346e383fe0ff425285f30952009c00c82d101c107fe7f483fb07fa0ffc52681ff0dc6290c51d8b3b14621dfc4e789c30d860804511477f87f60ffc59d8a3127ea278c38b87350c0616f41ef85fb255a232c4bb88b7221e08dc25689328dc707fc4d28a4d07be3fa41fd83ff0c0a1cd43718d6f147a233c42b877f13c24fd451784ff0f791dfe3028a4d147a3fa46b788cb0fce17ec3bf895906ea05b48f847bd8bd61dfe23c8a172e5905ce27f81728dc72934371877f1b321ef435e8ff08f7b2934371877f0f7a136c2de85fb1aad1ef66cc83df1fd217ec59d89db0e2e4ab4256896c8eff1cd430283df1fd20fec1fe83ff167624ac49287170efe232c45b891909b60804494477f8d7a1afc4948d1f12411b8e0d2873507be08dc27994b11fd217ecba288b70c0a16f4371877f0e2e232c35e86bf1436347c4dd477f8f7a5342371c5fb2e8a230c45b823707f60ffc37187bd11961c4c2ae816b100603c4079877e8f7b1af435f877f93b6347c4da46e38bf65d1445b871711961af435f89cf07f60ff41ff8201137107fe52683df1fd20fec1ff904303fe283c5098dd51416249c59d86030b7a1cd493f9015140d07fe7f483fb07fa0ffc0ff8a1d0dc6290c51d8b3b040228c2371c1ff143a347c52683df1fd222b430287350f7a35bc4e08a3d12621dfc48385c501e213ac3ec88e1114e1b8c9a4848b023a08cc4ac47bd8e6a181468f8a4d07be3fa42fd83fb07fa16fc2738615117e1ef46f888ce8f7b1c5438b89b50f7a2492456c5fb147226f4550892c83ff29342fd89cf1b3e1af426881ff147226f449685cd046e4f4caa094f5017e22b26cfca431476270c2678d9ea087366450e9043139e411c35e86c31385411e52681ff1349410e3048a4d07be3fa42fd83fb07fe283c5098dd514162cec2de84db0e6a281caf59015a7ea22dca7e89d883ff40542df84cf03fd40561ef8fe91ade5a7250eca4d07be3fa42fd8a211446287450286031676139c2de873513b6185438b88bf119e3fc635f89cf13713fa6328863f0c9a191c4d84cfb847606ac67d4faf89663eba7f1c3ff0a6e45127eac5211f9134f6a108d3c9f5f0fec2908fc49ea30fec1fe83ff1fb63f842598fd49e7714dc79d81eb1fb53cf629091749da7009c00c931326b20382725c3732b15388611a95969b970fec1fe8dca9c374bd4b8d496381e603c44b68d1f12c538661168233123527ee1fd83ff0e2a27ea70bc3cb01453856328863f0c9a191c1fd83ff0e2a1c5c4a893f5128938461bb837d17f137fe11a96629bfb360c6824df98f525d226b7c3fb07fe1c5438b8d6e9457181c3028a2a92f303cc078897892ab0ff41ff89549bef11e46c3c3fd1b0d291e1df92e693b70fec1ff89db27ea286a492c3fb07fe2492519c3fb07fe05bc0b68da893f71c5c6d449b587f60ffc4da93f5137525261fd83ff0e2a1c5c4b249358f020fba312c6c328c117ee6fb855f07f60ffc49a8557042e17ecb1987830c4a25642bd8a468a4f0b4449845138a4e3f3c2898fca8bf717ec49ac935146517ee2fd83ff129207ac97549498abe0fec1ff8557042e58cc3c185fb004e00648ec8949240611324a4cdfd13f6252209dc6f5027537de2bb8dfe9be31adc2614dcb8206132a4ffc3e313fd28f635e86bf12f3288468f89c08bf724d42fd495b81e603c46e549358ac637e22fdca33147a17ec49a8df712f124d649a857b0aea256249aca470aee256a2fdc3fb0abe58cc1fe83ff0aae08743c485b9037624d46f885fa93ff273c4e049fb93f616044ff49358056008401380191c2217b449a894a947b28cc23c8a3d0abe0fec1ff8557043a0ff4b1987890b72385251ec55f147a28ca49ac55f07f60ffc2ab821d07fa58cc3c485b9126a17f270ac5f51c2324d44ac8dff8aea256a6fecdfd0afe160c5234dfd92b215f44ad4a338ca218fc326864712a215ec5194a1792ea17cc507497992f217bc50b4df98aca256a6fbc57b005600840138019127217bc4a54df18abe28f6b19878307f60ffc513d5cf0aad24d61fd855f07fe155c11183fd2c661e3c265821d0f1216e43c1802b003215ec2bb8a3d144e291ca0085ed27fe05844bc8a17126a054c06284511dd137be168961e9bd7155c3c195ce9bcb08843c94d1387fe3794689851f8a3e14cc8a64de9996e3cc26f2c3ff0a373f347f4851b1fdd376640b8db2827704ec656c38905c246e494d498d885a12cc65991f7293d02569778094814706ac1d740598146016204ac98d0856266401080190129329e65690f4935b0c1c86249a9a4d617e24c6c98d005600640b28daa931b379417c86510c7e193432383fb07fa329c8239043209a12cc4cf8d1f1b32360c26184c5131a247c4d6878504322a848ec89a8994f009c00c86510c7e193432383fd07fe525c40988632ac611e46ec8ca701ca58ec6cc926b133e26a4267917722e207ac2918fe29bcb0ff489f83fb226a451c259899f1a3e36646c182d29bc300d432e947504bd377e34a84850d5d26661fd8ebf13312cce171836106be1e245994999ad06)) (q (ReplayFast.packedGroup 6 0x3fa4015801907f60ff41ff87070a4a27cc1048a3f09fe28d41008a2902c23eba071c095033a3fa4015801907fa0ffc071913d0e0e147429289f314321dcc7e38209147e13fc51a816109730fec1ff93f513ca17ec2f78a4b12ba16e411a8a3306ea4bda167c5e90412279a071c0e3012a3fa42fd83fb07fa0ffc383870b0a6237142908a190ee645642f7877f085a292c659895d0b16216c29c93f50b72219c4f288bb11a6357a071c02b00320ff41ff85210a6e05847ed4095833a3fa41fe83ff059e025410486c2812b27f404a82cf0972171407187a71b0611e47f485fd25c6149c30384910eff0ff41ff85211e75181e1fe83ff227a1c1c5148a3f099a13fc3fb8a028a4f0b3c4fe8d830a4e3fa2071c479004e00641fe929d0ee650849d8847b01c63cca2e2c2cf13fa02546c18479033a3fa41fe83ff0c0e08242fa87071a990b3e4fe80951b0611e40ce83fd07fe17143bf8607041217dc9548801004e193416782a88c0f27c426789e88b8b171404a89fd08f2009c00c83fd253a181c989942101c63cfc23d8f328c0f02541fe929d0b8a27f43d08d8308f2067430384cf13d21fc423d8f332c760f4c67e47f18b8a1dca303c9fd1b06350c2e286070ee517162dd85cd0b8a2bb46a18a388ee70ff41ff91410a4245b230ac79d0c29025604a850587fa0ffc89d852122c502560ce8fe907fa0ffc04a8505041235f4361c70713e514164fe8d831fd21414293c707147e114451445058efe025604a85bb0a0a350c25c4095812a06741ff83fd0412265a04ac9fd033a360c04a894f08a2255204acfe913fa360c3038527012a11449c789da812b17ec1fd83ff13ba4fd404a46079472114451045279fd217ec3ce8615117623d4af144b988f212e42ec852712f516c61fd83ff13d64fd44eb45058b9a171451c41ff939e368a04ac58b012906767f4870703fe06747f483fb07fe25ec28293f5146a16c450c8d8914962cec6938a3e8b6306741fd83ff0a0a4fd451a81ff12f63fa429385b1147e240c27f88a9113e2aa44ae45b1833a07fc4bd852707f60ffc28293f5146a181c2d88fe913f60f7c2fd8d2f0ee6292c514879d0fe1149e2dd8d031a0114160ff819d12f61b0c5258d2f110a2864680819d03fe25ec3618a4b1a5e28fc7f483df0b6227942828a29110a2864228823d13f617ec1fe93551152227c0b98a350a4e293c31493611405149e1ef879b0a4d22160ce81ff12f61b0c6c48a4a8a0b18144fd85fb07f60ff41ff8d1f1b06271452785050f36233c4508173040228d2361c19d03fe25ec2d88fe913f60f7c1fd83fd0c061e744428a3f0b7a16e445b88cb0d6e1b0c2618a28910b3fa43ce8603033a07fc4bd85b113f60f7c2fd8d030ee616ec2f48a2914321fc62678615116e232c361c6c312411dce0ce81ff12f60ff41ff94a90f160fec26145b9a21e08d44ae45b187fa0ffc3978735295228fa0ffc651033a0e1c7f485fb00560084013864d0c8e0ffc0cf88ad123207fc525879d0462185c45b88b90fea16c44e782ad138a16e417b89e505121dcc0e6814f1ef609bc4c4477387fe0e441c6909b0a42427a2dcc8ad033a273c4e28fe903fe292c11885fb0f3a246430b88b70b621cbc1fe83ff0e6a28fc2dc821f042a22e43fa928f13aa20c41c1877307720e441f7919d26e228a23b9c8ad033a3fa40ff8a4b033e4f444ae45b18f3a180c4fd83df11962484282c6c30d7e28a46c18a4e83ff3fa41ef819d03fe22b448c819f03760e1c2fd802b004e0fec1ff860b0b621fc43b9879b149e273c6c18d3d138a090c51485e101f606e451f8505146a4fd44f2895d06ea28cc11681532bbd14162fd8021004e14140b58dee8b630ff41ff872f0e6a28fc2f085b08fe33fa41ef819d03fe22b448c89fb07f60ff41ff87f11452347c6c193c7138a293c1008a2b147e1afc4428a348fe33fa40ce81ff115a24644fd87f1149e34f42f08a3f123e24864e789c4923f18240cf83df07f60ffc36180fb1216233c42b8903146a4fd44f2895d045a2cd23f8c6091fd20f7c0ce81ff115a24644fd85fb07f60ffc35e890b119e1fc442b972d0bc228fc4818a3527ea27944ae8375146647c248cc3fd07fe16ec2e485d1147e292c9e685b1042a1e0431346258c121892456c7071fd11fde2c28a348973176c2ee8a1883ff26740dd8df6833b07fc6be8d9b1a8616ec25c819d05a236641ff91ad2c760ff41659241141e28144db8a130d864e720cec1ff1a8616ec3fb821f07fe46b46cd8d7d07be3fa44ba896b115a06744af48ad87f60ff426784c512d906763ce85fb0c2a230c3ce819d0bf624e411a88ad06fa082cacb85251fc512e60ff8d430b761fdc0ce83ff235a366c6be83df1fd217ec25c897512d6246c3ce82370c2e13a44618963127222b630183fb07fe4a2c59a89648973009c0ff8d9b00321fdc10f819d1afa0f7c7f485fb0056008425c8a0f124e1e7411892d712b6230c456894b0c060fec1ff928b1acd22b61fd83fd09ba131450248019a0a24c42678928897312e40ff873b0f4a588a25cc02b07fe07fc8d6801902c2350c2dd87f7043e06746cd8d7d070e3fa42fd83fb07fa36acb59858b09964fd440086030f3a08c496b88b911861fd425c896f1245200649880c510012216b24890290071e6c2c447bd82da0dd49de921483ff) (q (ReplayFast.packedGroup 6 0x1656647858c8a7b178423b84a88a77093c12885279dfe3bd41468e268a0b11cc9204503821a1b544fb44f58a06240a265c07b032d12e66a38500896f023c03d8e58895b0b444fc4201836e0802253c2350aee187222ac3832e910ece3c487830792358c1d942dd82da1fac421819519e6053c9f8427b84f618c416e44538cc610ecb6541a38de210c4335865f006e0fcc02a824905fa0cfc6d9881d1036206443787c710c620ec46394ef28ce021c201952b05ba1b0422984d301e6063c0c281a3111510be2a092b6880f0ecc1d786a32a250ffeba588f32be10ff6058890487f713cc2738a8487e33afc1fd83f1087210bc75e43fb87e23abc2198eb287e310dc21f843d22610f6e2958517229d0d2e2e485dd0ba2342a167cf232252070c7de420184aa094c3a383b6839316449e7419da66e07c20b9d01b203a12cc80f41718e3205ca071d1bd08ad025607684ca81231eec3f981c880571e6430b4027879654ca010cfeb0a423f3a00cc17107fe0ff40ce82090402008401382351fd21e7404885fb0032252416794e68033067407193db05aa00840138fe90bf60d2c04a80910ca200ac00c83fb07fe059417997051b5502560ce81ab01c64f6c39e80952c9a27642f98cf8869708d40b68844833b08040108027046a3fa404880e3012a06742fd83fb07fe279c4b3834b1b3617cc4f685bd221e22ec3f583f1032a053c0aa8d131392162c1ed8d1b26fa15721f8c0e307a30da46a3434b804206740b6816f0b6108060b88fe9004e1e7401080910bf60fec1ff92d7117623d4b16937f02d601c44cc858b0aba1c4c3964171939e00840ce8fe906d20dd41be837b13024bb41f84027804202440718095033a3fa42fd8a0f13e227fc6b98d9b147205c4498823312f21e941e6802703fe0da41ba837b07de27844e9821507a1009e4e7819d012227c407180270c9a36844ba41ff8c0a08020b8c09101c602545078d9b147206744f892ab12ea06840108153045a366451086051ae627fc2fd89cf13821e941e6823f01f60fbc1b495de804302444ac8fe90f3a17ec010817101c612b449c92d7117623d470a872d0e1a0da4b798942804306744a380e303fe038c0b88d9b01220084167c2cf0b7a17444b842cf92ea172451c402181223fa401089590bf61e7488792d7046e246a010c021059e067427f895480431944015863f0c9a191c00c83fb07fe0082167c651005618fc326864700320fec1ff82cf004325440b093f5128a008432383ff139e0a1c49d961b12810b3e0ce8955117617ec44f8fe90e2a14f410188b7114a165c2cc8699069614ec29c82cf085602442c585fb004e00641ff92ef22e2414c25980e10e02027c7a5434b8bf614e404883ff0b164532167c63f0c8e1a220b8c0950056008401380191295024607180950056008401380190122129c4a5409187f60ffc0b880e30f460b3c0488585144d0b3e1fd83ff02e24fd40718095033a3fa42fd935913ce149c4ec873d059e18141f0871702da0dd44b5822d02a617240d081952bbe1f9c3f488410fea0d2c0e682d507720ecc10e855d0f1e372c50280fb139e26da048c3fb07fe05c49fa80e3012a3fa42fd80910bda17c429389d9124e38644b5860507c205b41ba895b0403054c27a409181c6025404884a713e902460108019012208040718095033a00acaaa8d3d13ce249c167807d02c2101c68381531c9d080607184a70401101e015801902c225a2167c73d0f460f4c2f88764840305c4071809507f60ff41ff93130402101a0b8c0e3012a129c9898171059e101e502809512d600ac01080270032252c0b081531ea10b3e07184a70a4e0254989896b034205c45038d7d14563fa40158021004e00641fd83fd1a3e5a1426289b7124e03b41f1822f129605bc4514171812a466429340e3915a05c44bd82cf01c600ac00c895d02c2054c7ea8f5082e305c44568a4b012a362450c43f1930625fc1e48b3282e33fa43ce8613059e1824071819d0bf60fec1fe83ff0e0e1c34385870514a227cc4fd8209147e16f430a88bb117e227c282845502e227941f08173146a0fc42908595226212dc46743f187fe0ff40ce89f30412025450c80e31fd245cc7f184b90bf105c61ff83fd13e6082451f85fb07e20fec9fa82e3146a13fc8ad853d21c2101c0b8948a8a4f02540ce83fd07fe279c1048a0a859f0b3c071819d1fd20fec1fe83ff0e0e1c2c28289f31452292c1048d1f1b32360c2618a3f138a24dc52786b70b7a550411b91c729e90b3e7f485b901c602540ce8fe9005600641fe83ff0e0e27cc50c8a3512ba08246c48a3f02c25b544bd40e3859e3fa4383897b07fe0ff40ce89f3041228fc0d080e30a6e148401580190a4e05847a8452792f600041fd83fd0b7228a451a8d1f2d0a13144e2893701da0f8c117895d1466228a167c5c501c63fa42dd82cf0bde1c1c2908537149625744fd85fb07f60ffc11a8a33221e22ec3f5889f032a14f41ba8da8859f02547f487071431038e04a819d07fa0ffc29385c5059e171429380e3012a3fa41fd83ff0e0e286451f85ef1496181c89984b3145236646c1893709e6293a303c7070b76149427f84b91469171604a8fe90e0e5cb450c45279fd200ac00c83ff0a4e1c1c4bd816112ba054c7e545b987f60ff41ff82010e0e28a2293c0e3033a) (ReplayFast.packedGroup 6 0x232c45b802a91e7035409748f18ba633ba3eec23300fa1f749b9487bab4236ca27ac6752e7905c627a81708033006443d4877803221da0d8c0190361233e00c89de918700649c548b180324e22456c0192ea122a600c935291470064b9248858032577242bc0192d55213e00c954283f300640fc483380325022367c0190d9d1b1600c93a88cab006436241b3803206ca324c01924a103ae00c80ea8c8300648d745b1803246c2016c019005914ee00c8654895b2c2c5fc43b78ea618aa16cc48b093a41fa16bc45f023109ce222868684a71784478401784a2094c014801f002e18744d7837d13f20b4448e808f07ca01ec736425384a609cc01483d7136509ce139861d06fa26ba139c9f905a2094c2d8826f0052095412883d5132624744b08c8f045e268449e89af00f61e548eb42598f064ffa129c84f0b6209bc1398255003e093c32082510c92094c00b89151326263c64789a110660edc49e89af1c2226542b884ad011e247429d96d300f61a242228e7b1d0a395c7498299013a0b6416b949504b222c2427c84f0052263c12a801f049e005c49e84ad011e2474ac7807b2985213e0148025002e12b41ea80e0908b04cc378948a876f16c4157825504a2192412983b690670f9401443b786be572410e8789076d030e06184a88b7315dc2dc43db8a520f6a40dc65b1319206638b8e4a900308d456047fb955e32523fbc0431bb91fc637d8a368eff052459f4773807622d2172c17505c900060008d6c8ee300046e8475b8002348a385c0011c151b0e0008d8c8d6f00046a0469980023832341c0011be518fe0008e028c6300046f346178002381a084c019055e16c40844605877e1d6a2dcc22d2c79146601d9446897b5b4426044b98856597225bc3c1109d0e3e35e935c866308b491742b186ea4852100c37b2b65030e25785e908ed0306830828d1d0100a600c820113f200a4168891d2626269c198899b09d21e8406086530c82193c3249239097a1c2c100802913f24c4c4d382d1123a08dc060824f04a240ac061907481830304198899a818300a410082b12626269c06084e70d310cc6014952f04010ac6060802904020ac406e8c9885bb322478842b193360b7412a825304024b744ca80c1022200a42d883e3049e00941289313134e180c3cf8331071e0e2483390e520260ac432e8c891e26486474580552a8e21d411a928b158226844618c8f166a264a198c99b04a642f41988f0d093a42ba198c253049e402c1289061004a4864740828d12f90b7634c80c08233040c8e840c1923a25f4014820101821e8491c8d4706620b744d789a30c0a06942d880f107c6007c00b808f023224f216ec5b101e20da41f1825504a226bc4d189930c0a069464789a105ba24f2198c25504a6080496e8994823308cc5e3838902310b762b8816f046601ec9e242b58b0256ac159c37505ba22ea014c02904020acc9ac8b19003208049ac899b0ca61904327864904e212f492042b38032005c01280e10052080432986410c9e1924b028271097a49044cd42718f464da2122c0011b4d04662d8825104a609bc03d8e68812700046d740298126269c014860312c208c412a825304024b744ca819f0b620f8c12785b907120e4449e89af0f3a160408c83690706264c38b82dd178e0acc46641198402095412784b9066100a601489f9049e007c00b82d1123a25f425b893c8053269c4b0823104aa094c10092dd132a024c2d8825100520464831839505a208fc4d592b50d7e1e7c1b485d1048a20cc15c820b0ca6190432786492c5a24fa122c8570ff622fc3cf823104aa094c10092dd132a067c128868320f6073430b899b0bce268c28c85ea823316c408c825504a2323c4d082d113561e7c4be893d135e0a2c14691d68053269c4b0823104aa094c10092dd132a024c2d882990052030e2d880c302331b0c4c940c384aa094464789a112fa24f44d7828b051a1e748eb4029802e0094070891d12c20954100874b005209448318f01018a41f432e933105f20c1435b40c19c3a16c2049c5b104aa09444fc82d1134e25f448e80f1012620cc15b82b50ee209bc4c98c8f134224f4a7189ae812708044be82d1123a18fc2d880f10c062584118825504a64b744ca819f122a0f8c1228251117e1f6c109811f023213a406180c1135e18c482e9099012609c409b931a8c631e744b08231038e185c2c0893c8127094c1279007003e005c3188e7d012610acab190a68e3300046df470ba256121488c4705888a1302380c03d28711bd637a944329211b0e137897c8d6f057c7b94201895a080234cc2d1135519463c1864d842e0fba323c26f121d185611d9384840318544d385b107c6095400f825104a6005c323897d1366247430e879901e208dc047864d0ca2264c137816d1cd639a41c489950402385c4d789a312c21604b3046518032194c12a86410c9e09443248c8f13425c4c4d8816f0f320df49f987572c9d19362d8825504a239bc1378993135e323ca7189a08c8f24744be863f80f61872318c24f04a2094c82e828d200d187632986410c9e192449f4615936616c415782d3123a25f412186410c9226bc34487950c522684a71893c8c0f0abc90245fb851e3ffa2e2cc8f0b1516e64c78995077625822d8c98b059a27e22ccc0f30d7a165e3cf82372605)))) (q (q (ReplayFast.packedGroup 6 0x1d924cac57b2699264e2c0879d2bc64794671498f816e08a24a5c23b03560f2c0f8425d8cba0972004c009129524c60048930931b00249d149598012256227ac00909e907ce00481f293170024bae4105801204124bac00919c116a600485a892e30024631496d801228524b3c0092755257e0048ac4910f0024443446d801211b24aac0092d7123fe004975891330024aa247fb801259d23f0c0092eb51ece00491868f270024987478d8012552a3c3c0092aa11be600492988dbf002491546d380121be2362c00927cd051e00481468c230024362460f80124e92306c0092705182e00492868a2b00249064489801223fa22dc009257510ce00491fa884700248ed44218012474a1a5c00923a90a86004879284530024114424bae92099a002c00b000a032a10dc67111310026004842305421222090c62f08b5002610d866304960484248803d12be0a84004840310ca2054a4b40098c220024ac3824b043610b421c8dec824310840908d33299e3512090c4210496086c00486110866561c1a58d691aca11ec21684b30a2a558c42d88672396541466b8d511aa601840904515884225b2244c42104361e3428a8d9486970024022834b0da604a436f87b28847559c00444218a6e086a125c7871c12092c3c394f91c11089e4aa96fc84430114094924d01c9086e00487871bb65c043c38ddb1ba608846e68de30496257c113860b0436184469d84a9041e1fec4e88d848497112c004422180121e1c6ed844b1ba610cc69d8de3092e1964a6e8da50c1618441108111154a1b64908824b11a108862198d3b044253746d28de30d2e10844af860d1b0a092c3e588d127da49d401c8dbd065e3582125d4dd1b4a378c34b8659049610cc69d80090f0e376c2118dc712ea122444b88c52ac2199c33582af26863672306d21d00765112210c0090f0e376c4af842108962faa210c78729f6376a112c66b1189088604f809d12cd0646a8284b329da21aa004c0091a3a0644a6785371a2906464c580098c160024307858a80130894110829112be002423c8787084251cc6ed4009844a0da4110829112be0d2c369860b0c1e183436385f50bee10840dd866112e206446ba941500121f824b8c34b29aa1b4a110c22112e214dc6c24971844225c43c64985822e12448f5443386961b4c306861129e1089615082250f0e08846ca8d2d0866204c70f927907ca370a219ce090442365421088631bb6558c290847908f6384ca6f8dfa884310ac21084331bd91e366c894cf1a9d089611285371b691e1e305860f0d8d1b7e00d86de844b3564a678db70a4236d20c8c191044909ae191816884431e1c96f82210f1a183c30687870cca09ac00a850b13965b8c4c281890a4235823c6c60f0c1a1e1c332826b002a142c3c68984931734a42908d1c8f0f08843c3821b07de08843c3860b06961b4c30683d72e9217e24c4c015237526166b885371bad1e364af860f0c1a2c2427f8b068443484c0b483292392086c11081f106961b4c3c687870c161834a92497587e60fd46e3495f92be0f944ba4981893a5ad24afc60b0c1e26044af858b1b85260e03094c692bf145c4af498192be25e418b897092f71d54905495f92f2257c6c883171b81257e27e94cf12bd25d64ba82f912f636c418b83191b024b7c6ac497b92ea25e46c0831b12f635624bfc023055525ee1a586d303da541a4bac97512f30be40b44977802249124bac97506220c4c6a749758622533c6c889718a4236124b7c83705bd25b69098d4e92d70cfc16f49698ce210a223ecdd91015089611382250436088423e4433886634b421a8e0882bf011c0af44378ce61a1a219c4370866349237ac3890de925861a783848843183c30884208edb045c3b6495f8c1a183c4af926112c235c24b3cdcd29ba369223ecdb91a5a06246ba434b869616ec3c687870ec10d2e23e860b0c1a0d2c4b385bd0b8e2e124b3c60d0c160d2c5c085cf16fd1d9e009802302c911f623e83d912ce171c3b3860b18ad259e4b4876788fa18342e785bd07b2314223ec60d0ece11f44b2c5cf0b7a314223ec47d0c16183c3068c4509fe312a23ec47d0b76086c11081f5299e381223ec7670b76088423e941712ca259c4b4c60b0c1a312a4b3c60b0b8e315a4b2c5bd0c1a18444b284dd18fd25962e78aca8ecf16ec3c687870ecd11f6305847d185e183423e85bd1859258e0b78e2092c30c6c6c8495f9afe353c1838d5489370044a3d44898dde1bc46eb94d91b5911f624d847d092612246fa447d9c0211f4707449b8c1a184492a849b1bc6127c69d449b8932126c6a5495d8aea4b5a4adc5e3263119369aa84cf114a22dcb0e43b387060eccb3483630f0219324acc04527452556309915c929f253c4a8c5750aee2baa4a7cae70af62f524a5c7a92eb52526add93ce928f079404c494585ee0bcc18e93389237246c0bb85569287128cac8494190165b0a49ec31b1f2124ee39d95bc9273005c4c2493792ae471422e4933802e25f2495c5e9035a24aa498c06b231524b63cf932883e71b140f9492b84724bca494c309201d249e3d283d924712496085802c92470364abb492181ba55da48fc4f3046e4bf248ec4df2b89246e2aa93cf0e360bca48cd4710819245676b9155087645e2487c73b0ec5240e056966a8413502cac182089197) (ReplayFast.packedGroup 6 0x40d47fc9033206e02a480446a792661a9a249d155228e124c8a94daf93b2508a6d6d1190a6e3ef2674cce909511dfe19b877f067536ae0cf93d686c70d8cb2586409b47368c246849321f136a623784710c86006c92248a9ac9622a26d1d10b21e212648844d9d9b4648c488844959a06367424a8f169b4f444c87b848f22113696a5793792435368e87a8f1b2222440432d803d0d5e4de4a574da1805220ca6cfce91093a3a7a6cecd0321ed366e17483ae9b331da448785f69b2b192c3518b8105411a9e32a86a69b23364471684851c69364624e84871d8d2f3638a8bcc947728ec97280209b1b051c4b84d8985aa501a51cca390541361e83b902d051a3a92193c04f064d31161418c450501361605c84709b0727f417b4d81933a49126bfc6810a7535f606980d9005935de23f8eb09aeb58646174a1198aa2bf46028c57184228445f14d7382f6230a6b8cc0504de2f8a6b7c73d16fd35b639d82a09ad32c0c2e98af6932b08b44ca4d6782b605740164d65847203740974d639cb24d5c7504d619ac20a441478ff69ac339641458e6e9abf44ac791849d2231356629b85252235355e7208f73051a3d6a6aacb0102a62d926a9c48f092e3c826a8c2912b3a10ec21ac4352065353e738828b1cb5353646b886311da558c72b4d4ba4ce3a426a2d44904c5350e148828b1ce9350639185869a7b56ec338962b084d34ee64795bb27e910ce321864b0e4a10ca699c7490df125264a48c8e9a5f171c62548578256272442b8a509a5b09040974d29a726162a693c8b112d93496bbf84289a470ce468fc50d210534761d5814905ed346e320802d045205241b34d1581f650fa689c33927d20bda557d33724d22aba685c42102c1274e30589d2968f17442e68b469a0f010476d4d05a7261642681d7172212124478e4d018bf212ba67ecea10a6e390267cc0352821278621d89e099df32cc2489754839307242c74ced884258d24bbc267236e18e44bb4ce988ee16942574ce1817206c423b4c838876320a66fccdf087610fc8594cdf9cfe10e47414cdd8cc60a345664c95a59e0b7a46ec58129d521a6a8284b311b91a6e8408485211502a634d80a9096621a4a824c8380aa0a34b6e4c7f93de1b1a63dc53b0e3a1b4cae44c639d9e0a448284c518916466a622c63928dd2fa62fb890f0bfd2f46191832906c52e160089340970319bc3924b7f8f421d8a59fc6d30671276618889d8946b5434a90456f82da51442b74a23946a288a598d6e308765b8c21a8fc50a4a44ca58cc4af0bc2536a178c39b05e2192ca9c4b0b8e3a0d9a353c6a70a752c2605b82aa93c719cc4ce89e2960f1e6c3964ae78f3a1e5468749038096240a565c1891fcd27de4fb8e9e93fb0a843a0c4330e81245648a89fd1d7610e476749fd887a10fc8a5495f93fa257a1d2c3a50b4e33b2562cfad0a6e43c2461c0d311850e8e35183a2958312a425784650bf12ade04c80af07960a9255ac0452b462562557c93108510e8e1d182a6954b1f84959446388c64742550c931084d29464ce8280944f1d745134a4f80ca0a1a526d00d06123d62525c0d913c5279e8db82670022279a2b3c55f0acd290e22d8286947f0d5c150491b83f6246a51ec5370a6a40f251dc53700411d063a0853a947322ac38f853a936f337c4db962e946f0134abe464d8ba6193251ad29f1c4606347184a338032596a518c59d29b528be3f08a2b828e4aca514cee70a423bb2513c75f0541288e94f8e2694435a1c7ef4a1d9dce3bc42428ee894374f8ca6d4a198bfe33742544a17942e14d429b90f6942f3e9c2988fb2942b14dc29a91528e3b1c8438e853a941f493c5074a138d420a82507c4e91575282e65c9154940f18eca9c41558af605540cb4a05860e3c4a501d4050b1527fe36991a693fb0e8411449fb8a9605fa4e7c9cf13f63a8c2168ea093f710d421d911493ef43e421d910a93eb39ec851843b214127ce0ad883293e31ad49204407815e101c15249ed815a03824f5c0290f4227a6451876293cf18e414349e58cf635da4f1c2871162190411449e18cb6123c4efcce911d927760f381db0451276e25886b493b30c4c7b149d7815e1a94952820908ed237646e84f893ab2ad43838ab693a705fc11449d186363e924e7d1231d4a10c488c40e58ff603924e4c12b024608a24e2c05d2bed12e625c89c48b6b06c42da49c3828a05fa25cc4b91386307225cc4b909b230ea4e2d6171515270e26e8c20876f489c1db49af8e2e26ba4e0d04d060e438a4ded6a7153126ee18d8fbc93671b4c17948199366206426b8c82903326cc63d84ed18f116de35084768b5b16b46f24467903229f209dd17121c642ec893813b22c90eb600c85b6855b0eb415640bd906600b428880d50362119c05e49b98f521e1a4dbc31b19bd26d6783828b1e3126ce6368c6909b631aa4d8d0f1031a3f2240ccbf517d220645f549af84de0dcc8ef49ab906604ba4d3d3392d2d110611a8081088124a65e889291eb50ece43b962685c70b8c1e483b2934b4b2425449a3873648b24d0c1090591267e15d8c7c92d70bf44b5499d80d2019411446cd843e494c8cf86cd0991266e26d8a5c8edb00dc248876c8a2b017c045805d0a2926661d38228912b134444a4997861255c2211c04708450086010851d0a623f2a3b2c73d079a)) (q (ReplayFast.packedGroup 6 0x2b6c0b78b9d07fe57c4acc889f059a5d241718b8716822e341f180f12c050346b1280d11c020b345008e0105820b0c7018201162610ac49982f92e8e113420d87bf0a9a153c8fe96971cee387419d81b102ba004c0258a19163228246ba8b789c3b0f9c1f48913975e08a2068c42b2c4a080417c85fb2baa2e745cc8adb17161e74acc80d11226264c888902311f65b2445f97451c3a2e6a7a1c4c902164d0279fc52b0a5e3e9a79dc76d1cad3cbe6b68b0106e62bca52bd06d1ada295c58045fb8bf65b4a78ecaaf08993c560f480e69e0308fc0974ec78daa043416441459d8e1b4c0a24c8786e2321a77ec2cd26813bb6325833507de0bdc10a936a9da7168cb118ac09c0b24cc325871b13fa0aaa589c2bb2966381400d82e305492c4605885b694af0df41b98b1314ae13745884ec7866e38b41994ebd80960dbc0ad80d700593a8e08b8e568ca30b3414145578aaa19442ab4e77850a284a0d8d6b1036208ec306477f803606e44ce4409802210220a2c3370efe0bdc00a8023028a272407043618e3a0d8273ad4b3057655ba737d5c9255d39b69f182d29ccb39b4732828b1ced39b6148828f200139ae01b80411c7d39a60f6950c86df58d4a86813f027a27249dc409980960dbc04c4e4b82920bda71cd50d055538b60f4804b146a0584091812b0841387e05780e89c0b0aec9574d7980f608cc6bc49e181b601423dac0b10949156eae1855a86df04ac0918cec8403381410086d905a20de4b128e9b06de00d412b8e1f2da64444883865d1c5a278427487b493c30de41b782572222197488396d31d3600d416886d913c22a1cb0084790f6b10ac87a844d080634c442f87b52149278688386d90962278487a4e2d95fa01ec5454e1f86f258941b782011c0a2e6470ec2d114da10ac88384e92d6a43d259ec2cd15dd2b7e16695ba93df0c5c873487b859a27ba100c3790402095cb12836e84030de4100887b15b508061bc8201167a2b7c5cd420186f23814215820110f7589456f4201973a2e245cc82350b021ebc64e964725aa19c483790fd1c3a0804a72887a9c3b2e64ae584f3098229b256fc7af25aa5b4a1b7c7af04ce408a1a5c12306950db61b68aeb06de2b7a1b6c37b06d938660578e17857e59c270ac307203d384e5a097711725383e82682911d95350e578807b14f917ee6a185fa9c1b49b473c45d58d7e1752705c28b1c7138264ce93409c0f0b445494e058ae60de45c18e9a9c0747bc3df85550aae19ecae14e0193de0a04add828302f65d8a58dcb1b00f62a9a5c1cddd19250de65c18e1116020de457845fb8bf6398a6fec101197537ee188830d205d27464e890169bef1ea4a994df5a0460c5c8744d0382920bd21b5ce1106f20daa24ac4951a0643c26f9cefd03823daa6f8cef303823d4a6f7c22d0c4937b624891209bcf14ac65e4de3a54a131a6eec2d10d15168e25784a90b4616da678c2d123c52c660618bc8943f2c6425449bba19a0c147de4973937640b2486c90d12e6287a582c4eb2d35287e50f9157092e3cca56acf652dad2b4630f8b050bf92afe56a8abf15a2137c6784abf89b613cc55f4ddba582376602381e303ae26326ebcf151df92b962bd8ae49bab0c1c86a4dd38a42412a6e8c5171e5d33ae81d8517207124a66758928941b55fc5064dcd997e098a687d4b5098d135662984d518792cae4cd84f31655140601481e90a012e8e0f281d904512b760a493d494432fe45108bf917460dd456e4cf5944a162a56acad51a1e137467a4d6dab320dc46044ce5899e30f2582c019054128ee2648ce4804328ec29a802094430df45824a1d943a2884245849d1f8d330634e846e975f16b46c64149829205141144b158d3a11d21b5c36b16290db6708836d175d2e0e5ce95a715b5283681b8a0d1df52ace5c1956294271e946b6469d8d3a284a558cab315612ef62ce850a9567493c55984dd19812a665de8bc109be29ca54bd5c727ba2a5c26d8a98995f0c0c18b901294bf065c11a964e94b732bc659499b94be266c52d4791898a130c9f1821904461e426e5cbed17220ddc57b4b0586e62c12683cd0718f932fe0218cbe9b8f44a47a381c11fc937169f189f09b873d340e08fee934b190c31d864b134937062c591fd191a4fd2343c6430c761a1a683d3e30d69335601e8d06997f00ec01f8ee695632ac465f84df19a90fee61883fb185d2f2650c84ae9707487ca774a31895228c4257453d8a7a12ba5bcd15326ae415a53ccb9f0e0e2e72535cb7914d613745c1491da28e4d5c826476f94f22f2453c891d0edd213e42784c89b7f4a4c22d4dbda6ae3d924a4d1ef2d2e25226ddc015257d36e618b93568edb10ec3b6451580361452125c7a90495261621d898492c715ac4b1405987ea01626dac49d1b69233e01488ce9b6308b46d84a158a5e28520aac37b02a915fe278972e888315fc2204db78cba255a479c0fd11e52b9e3cd8ae68ecb1e943b2495b8f46256a4aec79d12b9347626f93208dfb1bf468e4275889209d20ffc22d03fd18961f186249b6b1a5c6dd4bc787c22f1a6d8c16f23f12f163cd93088bab17545e24da78e4657021ccc3bf073107e601481f893e311e44f84a09941245547a7849122f133366d3848f1999369e881847b221532f66d3852f1979369e8a985351f99368e6d18da68153) (q (ReplayFast.packedGroup 6 0x50d48e192108bf72b044e54145828a3a8c03b414580ee1e9c3748145156e18a4aea82e5154a31ec2fd462980ee1e9cba482430c4e4a241eb8ab70bfa1ba46fa8145126618a42fd8665287626e45604ab780ee1e9c37482430c4e37d40a285e11e5e57542c68f4d0cfe1a0455b8c7ba8762b0255bc0770f4e0b344998c7b0d1e37d4aea858d0856090c31385e11e9a0b9423c974905f21b6473c906d156e196c3578dbd11ae0584431802f24f92b06b71828f1ef517ee56085fa9d7b5c745c8414580ee0514751d28907ae29e20a2c077028a1e9c121862725120f5c16895912e3a3d924dcc0090b3e26e429d46299266190c31d864b2ebe2b443148b80828b01dc3d397491bea1ba40a295d505ca1634552842b1d4650ec4e54ea388f20be403b86130db23a8c03b87a705ca575455282d1126603e475e89ca828b01dc37487a72512090c31385e107925d2416686d9028a46eca1d80151d89051623c82f91cf241b4b5f8d4b028a12a42938c7d007a349434b809d1ea23cea7c8d2b313953bb65b08a6309ba2d6a6a7c17b1a9d3b4e34b8f509d8b25c44e54e6b893a3ae2597cafd16022b5c5978afa9c9b14dc7264a2194422e626cfc1eb1209353e085968c9a9b2e3c5cc84ef14d92f866cf8e2694bb1b24bbf4493816a11d2125c493091a123c8c040778496164403b4a35a412100a510c4dd1725270e1eb85fe93332dfc487972691ff30bc61484dd15090e864e1899886db365c9c88be0849737d434086eb0dd20e84510921304ce23fc2c595d504960f5c51a84af06d9295e1178a5c94a708dc1188a5291ff28848dd8015002650ec340826724260e846fa84450cfe1bac3748a570b16575412583ef042e23fc6a68d4f13e2383a6a7c67f0d0224cc776853a9a9b24cc769853a94af497c10c83ee94430e846fa86eb0dd2162caea8a5706d60f541eb83c91a9a17fc0a2836d921a383a1b5c36d06d628826a6c6eb0dd20f541eb83c9028a28d4257414586de051252bc3a11bea162caea84450dd60b441f7821924be295cac94ac19cf241b42478ab7a4ce353a1fec5fb17210e866fa858b2baa0e848dd8015242650ec34082670dd61ba4166824b07fa0f5c50b8a358d0224cc76285ff158228e21fecdf50b1650ec3408267088a19fc49983ef042e23fc29d8eed126637d4a1e89fd0a86272a1d0c3fd1bea111434086eb0dd210ac36c83a10e960f5c6a68fae874337d42c58a79059a24cc36c8e791a9641b4b5f848f0742149c659885f240e1abc908868f1a4a0e8c51c43a19a9641b473c848f2d7e0b3416886d90742349490888d71f22218c1ea8403146a39aa4f4c5bb11b90e861f38c7d15e650c455b84c30a960e84008897487fb37d42c58df5088a1a0433f86eb0dd210ac49983ef2a66085c47f89e907f9353673c8d4b20da123c6a643fd8db20ff47d78e791a9641b42478f909f5f2e743868b889f23583c6a643fd85a224cc29d833b07fa0dbc5608f65986a1c1c6194cc785ee51346634ea39a9639e483685270cb64d5c7518cee9ea31974a3a82629e9f0c6c71f4f4d8fc214227a5c31105fa395278ed0c1060e40621b6c36d1441156e9e7855a87fb11e466683fd2e390ede32e83b704bd3b1633f86811266228c00c85f89cef512412f4ccd999a43e4b8c90f09c2b24cc4fe87890d4e1b4c1d84d4d9cf2352c315865b1a993496802905b051a39ea13fc7bf04fe05f469286408eff00743bf4e1397362e7c3548b909c1f30cc5c8837386e62ffa702cc311af230a2701c7071771380622d8d809bf70904b7c4df5a4d601da179c14905e5367670a90c29adb37ec6fa4af387d20e8c1504a778e0e2e7a511c41b00dd24fe1458e708daf0a843c386d684031b543b5810d2e6501de03b868b2c4a01dc10082d119263b5c17c82d119263b2c75b848f0cb61b64499975f28ee0b3449f88d711b2218c40a94971cc6484c3328e310a7632cc33883f0927f484490d8e8318fa3b1243dcb991c262e6a0d8cc292b564c1c5e2407780ee1994226867103621a12301c23f24d106c603b844d0ce21014b1292131412185c332943b0856080416886eb0dd2180c209887b2cf624fc5ce8b99172a29dc3ce81b0927f12c436c8a09126624fc6b6837d059a30cc63d89df88c212a249fce9b222243d403d865b13bd21ee57b84a908c224fc3f090828c071ba437582d100ee113433891bb00260044332943b242610acb12842910f6180c5cc8adb14da2e4c26e967a8c070b4436c8a090c06288c6b68e9b222243d403d8db51b3a429470292c88c072bf45808a5515f22bcc26e8373220d14fe811935721e911f657e932315fd0346765904d22f25b24849407781a2589403b867308fa14fc64e45fb98660df457b453f889a1014add82cb0bf62e745cc8adb172a29b453b8b9b02de1c54279853e8bf7383c9f0837d15fa2bfc2798a5488fb01dc56f844c80ef03444999625040217ec5cc8b9500ee58942fd8b9d17362b6c5ca816f17321e7411a871504021134202867107fe14fcacc95cb09e6139c172841714da2e4411f8f1d01b623cc01640778bf62b6c0b78b9d0f3a08d430182f905a21bac3748a6d0362101403b84dd09d22e4c5c893e30992130c22f8b8701da2e5cba483e32cc22d0203bc5fb220e3b2c826917921260dd403b865d08fa098a0d8c2d114da) (ReplayFast.packedGroup 6 0x41562188fd2a09314947644c65862e31927f4d42907e13a2e73083071d153616321864b0e4a1a72672cc33185630c45ef8fe917fd335e2d28d84937719c45574895a0920c1c86f46f58d2e1bd223fc47f19ad172eb88889519ca314a2e0c5c10b950c064dd9013060240b252bc22d14ad414e4fe89b89b8f371c5a0504ba21a0d4c0c950478dd61a72793c6f70df137b653f8a8f0e2e37b26b8cd71173137b67938a5494a7294ca744d539aa637b2821c48f1c693c9e54588dd151d304e5b08c57077e304a6bbcd771d7537b66f68f26a07b42dc04e8f34a07300f471150319d763ac42458e2a9cbb315ca858a9092374f3c48d4a3d947a3d725d3cefb06363baa5d2d6190bb2315a072c0e700960392537ca6f174a13745d34e17958258d26f5ca910e0e2a3a51cc011003a29aa43bc707157d1bee43b86fb1471379e111963099f71b2cb754cc392d211324b1c79f12c50c366f5830d1cb910d621a959c827f157c6f34079827e01e238fc3d519f50a0603282808da31c7c36849258c26249234fc3cd19850b1e34f82c6949708e452549e384a2278a13bc30904ed24661fa89189b2b1a7c6ca485784a2215a3eec4f10fb9211618488448deb0bfc37a4cd388765b7235dc6b90d7623122e5cc571896172c5b0471d9c2e343a231c6d514d6118a162c2c50c7a4ae2367c9d12b2a42fa173c2e70e3a0d94367928c94d7105c80a4a6999a62016afe88051515132e1be84ca94cf29ac53484f314d6299c5344dc787822e7a0e2c1c51b8d40ae80f935721e140a60628b908aa7154c1144d13a7de344a687c3a9054132ee6878ec687f70fec81484e909ce2a320a3d6970a12143c64782c1028d294e11a8a52858f0b1c65d5029951613ac6294c0998122c04b088c549d33104c3b54e5d862240c24e8c9d106220c341898f5a93a3274418b83191eb127be4f7830d062240b20d1c28f034527be4f7901e9bd746448754d119cba4a5a5e5ce910a423a62575c14905dd2b96688831706323d9a2b1c5631796159457545638ac62b92368c4190aa9105620a86d1098534467df831b205d2db626395bb1a212a9e6f58554859f553455341c5838a0b3a162d4cd035a2db2140c2c50501406e0f081d50c15405e00a95d08df71bec2aa5015820e13226eacdd5206d118e016810708c53f8e3d1931899d71dfc9224b35822e50ca457c60901e62cd44574caf8e2a3f8a3c8cb230f21326e033810e838b07140e38eea88a7114c8428ceb1d6e198443a445399363b442298cae9da314847684c9b8a42425a4ddc9bb062a0bfc7cd48cf8476233a558cab11f7a0c2486642b5846a0ad2553cc9b231a13ac2738aa699233bac2438fd8877b32441de4d2782ba349a807c50921053ebe01b80411c6d3bde29c840e9c07319c2044d11898a130c08596ea96db4ae4a66864507592ae62a0850c95630c0c18c8f9a941f2ac45078ab89673435c48b4b29843e08640f84b0586a20d4c7018de504510c061808f62877b2dd41de8b6c95773bdc7878faf090e0c1c865499b93362ca426f8b3895732c1455c84d1157532461e083bb1921249657387990f3e3442083c1071249401e839828d1d41326eaa6918f193540064b994f718d93ffe0a4888694cf136c5334caf8a42414a636ccaf2d11319e0f181d704512a4e6368a9309d6319a72acc8f1caa47ba7fccc8f1caa4fd27f8ce8920ca0a348084feba06e42041468eb29fd31e6c4d74fe38f3656045834fdb851a39fa761cec3051a42327eac661289e098a7e7c339134e420a7e5c3f307f245127d9d1770a62451a7d7d029060e4322701c2290756340a6dfcdbf24892eee7d785312ead2c3e3f092b88a53380c5dd43db8a520f6a54fcb0f00f62a7a7d7d05520793976298851d1d6914a629485311cb9345e99c96971f5d0f6e1ed8d169f5f0ec41d786fb2bad3cee8b98521229116ce0d685b29e5f56ec1418a510cee19ec10e821f175e157272ad697267248b237ec28314a21bf422d4c7782965b3a632c3031ca9141e1f1850696d331dc5b483bf18c93b1628496571e993af642a83c699ef00f477d4b7796ee0c0c67b4b77a19e0c1c8174a6994d629a426f8b769d474f8c3df8ec69cbb14748a649a7934e51324b9c973062e0c647b1491382fa1c8c48993f481cb077c0724a3583ce076c4ba497f946a1aba24fd2951d76127c71543a98d460ea44bf88869c3b2f3c520ca4117f136f65ff8c2b181e05c46164a29945234ce29b952698f72a2c0628b6081d703ac3b1498fa17242ba059c0b3131d138627084e515152bce315922704b92b0600a958c886b2b0421a8e5a958310b421d8e5c956f1fec9dc49b982822262314c4271542006c0dc45fb9e5e564a291c49122ea148c7f345a99f7a123c7e141458a8616a2070c42d1c8901de64996e28013002403b81450f4e090c313928905a20384ac883791d79038603b80092c0a29e2004c0771bea05143d382430c4e4a2497c86e901c20f6401385e50bf600247a685850a865d7c69940e180ee37d40a287a70486189c94492f90dd217ec00480e10b1a143455287f10cfe4f5439286f881c301dc37487a70486189c9448df5028a4be42fd800902d239e4b5f906d059a0b4436c95d50b0a15142a1836b2ebe1be45798a271c3a352c2cf87491a4a123c2fe8971070e506400a80e10a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda4168842288e307fc11f82d11942058ca8c81650ece07ac21082cb02060e1469d858b0f5658e42f285f108e2384c52091c91bae225463684811721129e0f5836e88a710ac345442583fe08fc4b3442395b6129c5ca4419885637720ffcddd0832114c1f2804700960b2c11f836905a22b6c5c383e3025e49a422680ed0846157c1c28b8b02ba05b443d8a79168209c40ff8b968833114c1f680470096004c008814f047e0da4202841927fe2e641688b9b025e49a40768909172510661688b9b05962e1c35f8adb047e04bc93480ed084a106427a8b95094e50142d18c43097749045c844a797362e64ae58962884b2e4c5cd8405084a2e64ae5879f0976129a2a6cf250541114e165801308a60aa41688a0088a7155c22984451bb9114e2ab8047009608fc4dd80470596155cadd83ed009e1554391854d070a0be416881110d1610ac9ff90752c4a114c7654555808e012c165855707da0f94327841327fe5aa42ac85552b7639541c2455585a20fb41f2804b0026057450096250aaa282458c8f648c9f011c0258557002208fc93494c08aaf011c02596a9008e012c11f926905a21a2c1f683e5008e012c16580130022053c11f836905a24d040979337089a157c4a68a012dfe0aa42118385234e05741d785571702162c15094050a7a310c9208ce48aaf157c2c285550aae32ac92081b08aaf0b442578b190b7615743898ae70aae237457f8ad72ee22be22abc2d1187e316426d8c088aab1d8c2d18d988847011c165801305a2113450082a900224d041f283831ff2012c1f680130b1650140b185f10bca58e4238924114590096168802508921a2a012d123025200945048227a4d65892045d0811962421a012c08b2246009403882d124d630cc6188af7185e1e6c4c9823517fe475c9e78c2a83630b446198c3115ee30bc2e581b08117009404583fc824b1a7436b408b8596448c0948a09121a0da4012808b24d631fc1b596f32ace17fc05ec3d50675022e891926b05a225340949241121a524c8918a09011602363bc86c68117448c0948a090e560094168822705a204a4920894d121a524c9a2912301160b44504866f0d0a1994506917f129e0da414589b5093a4202045c12924820b444a6890d2926448c50485550d8d00968918129095219b42ab86d10116009404694db08460b44092894d140211dc01180bd21050096327802508ed1b46168911a824b19b42ab82d1129a280423b80230a1e04920d4c697053d04962ab82d10d164f3c0d48125154e155436887830f1217e43b182d107ca5bcc1b596251939155e0d485e70bc2049421181291432420a0d4c129095d04b687b93572049049609484af024a04a4336812d05a2155c11481a91249155e21182d10aae05dc4a6954f2105155e2118556924b28040614557824a04b449589552105108e2118047025a0494210855707aa05822abc2d1008e04948dd8423025219b416591230aae1a2c045842b140225341c183ed06d249ac014812d08420be40a7847900e212bc25485bb292633844e985550f121d8cb12892495cf315461d8d7118ae2f8c6098ae720fa1d3468a492585a22474ae5847d032e1fb441182931ae2249452f4557a4d60be423c82d10d16253421584af0952524c2ab8cd50d8e2474ae5847d06fa44b661f8c5509b63162891c2d108961a2a88dd5af0d0e11da889c03d275a4db266ac6c70a7d108e09681250252335421181ed095d44361f28d4699ab04b4092812900521d9c66a4d1b885a4d5a66ac421084618440eb84ae8cdb04949f184c92aba4d146ee8d1b0cd9221665f8cd48cdb4f8c9a2812509921e3c04688a9025a022c442878508964ffc33682d113f2400cb13802d08420cdc363836b1939346e092812d01160234442878f07ca00a48dd8d1b005a108419c8384a2071244b5a50ff989e317499a8b649283205c4a049c78932271a875d25922f143a604b8df48f8700d43e150e1861255ca86fc2bb16264802611cc23150613cc61050d780ba043a141c3570505433e2048424a1971bc47ea50c5845e03140e542b597162e7456d82b51731121e24390869bdf0b4456d8b9d171a2e2c5cf8b41170e2e6c5c9879b0e2e1ccc0cf816d1bdd04662518118a1871e748614fbf81ba0dba792c6a3055107de11c81f702b605746d04dc39e4a4fdc6e14f259f7e3c940e1912ca1871e7c62c50bd8eee56fa85cc4b109ed427e5ab84ed16c5417684a8ecf2d964142567c0af159d3b2e849904d2d963b2a0cec0dd033910a620d905c833b08e40ce4425884a16142145097adc65b2c7bd508d85a2172c20986c6a0b70d4482d8228a117176c5b1505d8b625a0223ec2d108f92da62a28a2a877b0ef45b4463583823cd2316c6350c5a1aca818c93b0b6e1d8233cc54d0cf21bdc3924eb58a623f926d0c1ed1b42319a6e8c7a30ec532de65b8dd08a2f145c75a4d918f3e2f5266dcd912061089e1138cda9bcb4b6458342ad817241746f240b7816e379435182aca10b1a8c39e91a8a0ff272c7bd828b15a9378e6f18ea2944b28948fe507bac1e55ec5fd506fa0de17442e78b66a0ef57e419d50758cbe4992839c25100da00b2837cc570bba2d82832d3390d3e17e2830c0b908e541762d78474874f05241d38886947f0b0c51f505b816e0e9ca5f8d02a0af2fbc5fa84db17ed) (ReplayFast.packedGroup 6 0x2d3e0128dd892cb25946978c56969b1e5c1e14b498b265a5a47fc91b0a19133e47f8b491516133c5434b4989a613a461d44c389860b1c2624b45a2a214947e8495f843a257a2a9c55305412d061f28df4960b1e941f74ae9860e3a12573cfdb20bd0fbe11f83ee95af17e42c289a88c6b18d47e84aa79a4e342a531cdf11fed0bce36982f294bf00ec9f6435d84520ed41ae82a094830b445cd4a359f5a14948824a2d97f22fd41ff8bf093a7354c6af44378cca10da141c7890f06116c14149bb8f060d4c4d9445188a234748e68bc48c4b1364923457d89de15f207dc60902da1c5c31280fb071a2f1a2bec79d0afa01fc97d93fc936b0ccc02581eb2d6126be24d8a3501cd261e1eb838492c70c7c1324953838205c24a7c34f05964aba495c68b25b60022492c661006a0c44148826092130e0c95e48fb804a1124b9448f9804a112404b48f7887632ca46fc3eb045123361f28336917f1f3c91048a18dd2405244ec02523c5226e02a8cd2912b199433884450d1120ce32d848f087625fa3e6c025012d033e04e88290f9a481ca1a80cf077e255a3c9c0452b4647d409387929057267490b4825aeca309a401d437071220ac42a83c49003100c47690388fbb2c5401189708faf5754add8ba88f87498c889476198ce1da2398c7870d091cb6686900e8823104402b805b1ce11c96b718ad5051a3dea389c055051a1f0a372c09700111b5e03e8a728da3197473b466d93420b4a327d2c30e6e1d82324d3790e0117c60148d732341160ea1c937912ad0ffe57882350b062fdc1bc94e509e6139c26d8a7d17da2fbc08187150b0208d43ce91d707fe1cb4038840511f654d4b5688bf02e2254c5f9458395e21e741688a7d29c62e222acccb71bd1155e7fb830720c506e61e481b886bb0d747ff444188aa344a179cb0505e5109609489588847068498542b183d633b2106c59f1b1907e62288d1c82e32b5c5b28557168205c40fc820d16c907e6531815503f22d82106c37d02e2298c03d815516c21e742bb935b2702082c101820d030505c60aa8b610aee0b445b1879f08462d5c0b88801117623d45b285910562578c5ae8b53279e2d04202844088472d942ac82b116ba322c5ad815516c20b445b1879f0aee08d421242b182aa2d841688b630f3e15dc3868b5105965bcc1c18b4f168226bc5a94295883a1c920aacb4102aa2d745b287ab04860a5453182330aca01ec1be933f0fce226c554870709fe2d9c5af85e30c4d0a565b28295169e05545ae855905a22d8c35f879b16820df41ff8bcd080a23ec47c84c1114223845ad8aa90dca13fc2688b5f04a62d6214ac295059a2d8c5b2815508462d7214ac2cb14c505565b2815504222d5a138c5371c9105560aa85f1280a0b4453184e516b217b42ab4155885609c414a8a6300fa08cc2c18b63059a2d3c078811f0fae1fac1588b5302aa2d445a0809707060df474b458388561b64345429585a22d8c35f82cb169d09c61388a6305a22d8c9b988df0fd6208447a82d116c61e6cbb58b530b062d04040837d05260a540cb826d0c9109c603e823304e22d4c40182b116c61fb416687d923562d3a138c7ab048608cc03e855904e209b4aea8c8f15861b4c5a88b0501da047c3eb87eb02a909c603e827101e22d3c1668b6316824dcc1be8825052509c6119807d0fba047c5b187d3059a20c4138464986362b0c5a845f196c613c42718a6316b24d642ab456391be1b922accb650ab2155a103c7150e6213fc554889d113e229c466820725fd15665b296fb0e1a2d422abc70716cd109626d93151789108e3cd94e3168109c647b8b4e82e32d5c84f84ef02e107e62798b6316c20b4453184ef03f22b5c1688eed16ae2d8413882d11dda1b245b08a63046e2d5c5ac855f168201ec22284c3089e117c5af8b650f3a0df42de910f14be22ec45b95ff0fd6229467193df16a60b8c5aa4271968209c45ae97472dea2d945a7864716a509c65a082d114c62d943ce94e283f3139c2748b6302e30b4453141658f3a1e6462e413d804a07fc1f28029027a08fc0b280d3135505960ff83e5005204f441983ed059608fc168864902ca0e0c79784290d1504f6165815b0286050469d838481a3034409e83e502e2048c8c9816282e31094068c13d280a0344195832d070607fc11f81610842040c21140d1865600a419682f9027a10640ff823f05a204440ad81711afa034c0e980dd0c161e344ce85b10ac6280ca9e80d117365b6c5cc417183f22e3a09ec1ff029e0da42dd813d065600a40b8815b03d620cc6d0816b04e22e745cc847115b5108e16895cb056909c611f85e5130e04ba0b8c1ff2d4204f4195842305960c841c1841903fe053c11f83692a1a058465a8421075e03b4081926b0abe05c45708ba1176a2d145d58bb1045a0f8c30495e082e3108c09e832b047e07fc0b0842124d6157c08182cb070616ec2c28def171a2e2c5ca827102e22e5a2aac5550f3e57ea2aacbd30f362f52238c581046a386c0ca4423827a0e0c2dd81ff029e08fc1b482d102c21084081842315d22f645e98b4d2ca62eb2211c94f08461e6c6c8442397162b6c0b6842316962d2426d9610884758b45cc413d87ca00a4238855524d607fc11f946502ca058c458813d234a108a1a5c1eb069515560ff84f5994247bc1c24423829e)) (q (ReplayFast.packedGroup 6 0x147a360cf2d038244622d5c1a70b562dec8cf462f82521fba316c025011d13ee215809689f314dc75044b587060b34622438fa77e299209bca0723fd032e19e92e8800b0cb400280cb19723f42065c005065a04dc7e88fe70922032a09bc32d000a3f4444a889d065a04dc070c0e10876415209bc32d000a197c44a866506520c7c09b80cb05f2227432f80bf10022174447886111b6216c43380010abe0da47288fa31f8635ec7eb8fe7022e09343788057130a12d44a692d514021a147bf81392a0a53bc46986c11fbe12c41c783eb07da04bc3c380fd0b4632aa1c7c5391fce394408b865f017e200442e888f09f20e3c65792c50a423fb4a34940489f313eca078ad2896b157c1b486d905a227ac27c84fb13aa12d43098235095e162c2dd8539081e19a446e87110ea21d3c4654137912a227433292db019602fc400885b10ce3f5c7bf949d11a5032e9098ef0800b0cb432c81370eaa0014316849d007a032c31588d710c6100c21586650d12114c33882d1012e038464e905481c3038472440cb8db20014316803d093a196406584530805032e36c81370eaa0014316803d093a196442d885f10ce481c06786b30c5e559c002832d0a42032c194831f0cca2534342868b0ce210ac0c98c7f1f0e3e3471d80570ddb103c319c53928d118b6065832d24260be409b831f1dc20014775848f195a3b7c05d86a50eaa1964514852b0d6a3bbc316862b11ae218c64e8e2311664f8c154462d865a484c00280cb05f204dc18f8ee11dd6123c6568edf0c5a12bc514859d0db21994b23898918d518b618f80cb065220ba002c32d000a484c7734005865a18b41968005112a032c09b8329063e0be46588193a54a31f40c98a1a800b559c002462d892e3f22002c32d1c8618cc0659213065a04dc3aa8659063e0be43768fcd1f92045c24b843f196202ec0028711210615ec2ba862d0d6a224c85c462d822e00c43e487d1010a001c9104005892e23a447788eb0f9e481c002862d0d66232631794ca905f52d40c992a48ddb0cb418f8f948c670cb418f86f11f2a18cc1968659026e1d5418f92130de23b8464486b311ae218c3778f9d0dda032c01e85310a56100c7d08f9f085651a45ed8541003a3e5cbbd88c88197484c19681370eaa196418f8a1d105e18cc37886b31dc23e647ca88d7013e471c01e87cf10c6032c20184d91f3523262188e3c905f0cb49098a1d026e1d5432c831f05f220bc1f9852b11923ba47cc8fd91fba32b47c48cb510b6219442f87d1240e1acc317889d2376391c0098117000a532a65ac8f7113a391a464c82f07e60cb409b87552426287432c8695291e235c9038863196a2274400842b119132d6a4788d710c61f3c295865919ce3bbc65991c7007a1364a57482f865a04dc3aa92130cb23b9c7e38fc9238e2cdc25988d71f8a1f3ca29882f1c85232618f832d0cca1a2496d8667119209241268f6e99633e547c28cad8eaa196434b895711a2322e44b88371915327621d88ec99171bc46514c7f9f1e14c47c242e19d6a3f22112c04d263904de909832d065204dc44e8cc8826f0cb419481371f6d04e61fa8224826f0ca41968ee5026e3e0c720809d0cb204e209bc329065a3b947208659026e3edc9528fbb013e04e63b68fbc826f0ca419683871f6e0ca41968ee51c820c7c7c986f11ab6357432c82f9093a14c409b8801199210c444a8fb8826f216c43288370fa20b840058137000a04e49b68113022a4eea63cc4b30d2a2462635ca2912e2143c375894c8ac7394429b8eba86ab0d5452844d7895249ac29e85851b0905561b482d117262e6c56d84d70d7a31ac9358b9d0f361a2c2c28b9502de158c3f589950e0e05549898b9e98d72b6c5cc823505a22e6c35e85772d79135e1688b9b17261af43048adb047e572c26884d724d650145c88b8f0b764e641298585173e2e5c5ca8b9d0f2e081a634d76d18b52c76ad588bb11ea16043ce936f0e2e2cb458e4c0981a6074c5f9c64113910dc635f82b885270dc4137829297e31c8c24446f58cba1bd22e5c5cb05a2133a5f1c33d05112f1618c81330de232b20f3c1e716d227725b9c2d127d52d661fc8b5892bf087c4af45c98cb6377a211c5c90845271e24789c694d7007c5354a338ca628ca1d4c7810751173e2e78bc493771e3c4dd406580ca2dca0d7c1af1b35295e1188a5697b300946b248f3804a23ca417c449105d2b4656885fe963314f458c427f84a209fa525c25114950b9e12a82e6828b05145524bd585f240024bfc65b12fd148e24e852293331e844cc4baf842a2eba461c239118529ae0088a6a8adf0dd42b74bd38a563b42519c64514650ea63c583a881d700a40754bcd9dea5ad478b46a78a761194353481998d631a440c84dd1c0d2f1611a857700552ed605982a8976316448744bad80f64f2c9ad448d82e240a4536447b891e123423d916e97532b541588bba9743358483444d5abb613520dcc3d503712d9e2978d0896cb122c6d24b63a08e28025b0c129012d28c616682a88d6b28c435a477b808a1dea5afc117159928ce38d8a32838b07140b84b5d985e2a142778c1a937b26f426c84ef18f104868e5886700ae12cc090840c96b71ea41668dbe96b30934a354b57a512162a5aac1eb0ed12d4e96a8a0106c12d4621c927c8cdb54cc6fb87850cd9) (q (ReplayFast.packedGroup 6 0x1401982dd0266093405c8329063e3cd402c87ad0f96452c08b80c680b33cd481e809f105e450a006c0050a6e0b740078005014e23a441b90e10716265c1f088eb240e23bc3e787e310ce0be433280590db2003406486590eaa00cc099824d01720ca418f80cb03862254345868525aa10ac333921305d6021479686c1211244c4840807302b210341fa8349030e03dc4454085966e02144178f2a85d73c2c04290ae83870be400282dd001e14bc05c838e8197029c47482f9000a0b74007866500b21b6400686590a5e14d4378824d01720cb435d83f90196225417540a785f2001416e800f0cca016436c800d019219643aa852f006614d43788133049a02e41b485250e2214dc3cd868b0d0a280496a842b0cce19c406587710386029c34886db0d7a422448c9130838719641c686931089029e06586590de209340c0952b107618dc34a81c3014d0e3e19682eba4260baa0e1c057049a0604a95883d10de1edc206942f013612c438a84731b9253ca0c0c3e10e2e53ca065c3f507ee029e06590aa801b19641c4869721c220e441481a9001a1a14333884480b3003c16e82f900b21a5c64581c280b3001429b82f9000a0b74007852f0a6a02e419684b524260bac44a80590382149403980a7019744dc89787a72265029e17c8005001e1d5416e86590de203240198133049a0fd402b80a70f5a026c1e3885511aa232435640a785f2003c3aa8853078d016617c832d000a02e416e800f019219643aa852f24260bac44a80330a6a04cc1b48f331a7234dc79484d700ae06ec514838f1e561a540658159030e060402c88d124821aaa02cc3f50de204cc12688370f5a01644628139132e029c3ff86692bcd032e32c86f1049a1f7c41b8139132e032c78142eb85d63cc226bd213001e001406480b906520cb43aa852509ae1e9c27c924116ea054c59344d789ae34cc8a29413092e5c2a27cd499033613e450985f689f3066c310861f0bc637448428d8c896b0be400282dd001e14d405c8329065a42d49098f0b0a4a01cc17590b1215a16741c785f70bfa187c0cd94990fb90e3e05c8329065a16ac3a742eb8eaa070440180730a6e14bc50a9083227e1e9c8594073891601ca112c541071d070e4689692810b0704a09400faace0ca400782eb139d003e194832d03860ca400280b905ba032411284f90a6e44540078085006604cc18f882f00ae0fd485389170f96504c88c400f85f20ca400282dd0192089427c8537010a00cc099824d18a2445c1fb809f001e21fca4f82eb222a12cc88c42eb86520cb40e1c895199102161948225017e274c0028153065a0ca40028225017e12d4064803305d60b7426b8cc9017213e429b81c3223e04cc1268895222a0fd402b9119022e0214b6087c1214e1eb43d3809f222d0bae1948005044a14dc05f86c106520cb466482250192045c194800501720b7429b82eb0e96070c88f81bb006604cc12685ff112a184c88a83f500ae02143e087c50f5a245c448809f214e13dc4ed911689f30014194853722410bae0a98004844b1f9419492131e41079e2b4971a81930014ab38329019213e209bc48f1d490326427800505ba559c09b82f90a6e1d5437881331cfe0e245e28535298a03247588eb91c5606ec1124137800a559c09b85370a6a3ae209bc84f01720b74ab38005065a14bc29b96e31d6e1e9c4308801026e47fc51b82eb0c7637f40f348619d6238ac66d8072909f559c19685629003200473f8bc5044a3ac2400c04d1c3d1d4610b8b6885bb559c002831f05ba14dc74442dd8fca00140198751063e02e419490c924260b740e08f108fcb14dc00247c987062ffa3d3c59d29691d4618f80050a6e436a29dcf2712990b763aa86591e220b742c18073213620bc869438f977a008c69a40c9a9124382039c695013e49d49bc89be801f1f943e88159001e01cc06440b981721994338868901720e3c19489eb112a1994196838324d647fc25790830f52286433c874f16521ba45d7438f817219c4127c6650d0902e633291ff0171049675487551dad02e605c838f065a0ca40029567024a135c1278751095e0cb4194800509ae06ec2548a1916fe1cdc29d4751871e161425784a928ee14ee4c48bda849f135c0dd853b049e12bc254947728d114ee2c389eb1791135e51481c11ab1093e25789eb02a60b443d385e10dd23d3451496e303822c046d681170e0e2a4205cc12501724e4c0b840b9871e093c196831f0652199405c81250b2227ac33f858b095e12a426b874f0bf1135e2328a330a750e3e1968329000a559c05c812505a20da422683830e9e0fc493584d716d62dc456c8b6f071e264a26bc74f05a21d442b98dc309ae16ec54f92cb0e2e294c58d4751ad9a2b845d58bb9176e370c38b89e889af3aa40e08e3084d31fc484141258cca1a143379567095209a400984d7059608fc93483ed0b4604923a7c23b03e1135e1f682d30f0e4f8c2d144b58cb2197c89040b9896a02e425444b5843e199425a86450c9633a426486c90d0912d6332821f049e213c2548ce91402199425785a52aa6168c321868908560ca45bf94db0b76559c99b821f042a11e4002831f065a0da41c187a9096a09a46c684d7002a00bc68081bb2dc631ac7bd80551bda045c9318fcb131e50e404e87cb22262ce228fcb670a5e) (ReplayFast.packedGroup 6 0x135626a8616917f012c2109072904f045c32e9569104e204c00388be91971d548bd48c986d21bacba48378918b424c145904c9167162c6fa48b182de57d244ac1db01b2034c5f948938826043436a891291230b3463e488b87ae107243fd5671be9218628592611e9a00740ba96eb06cd017eba382d280bb017402f8e02909f0e0c6d34655926619546c1434d869a29fa425c5371ecd20ee76d8f6b09163d821f9c3f307ea44d241cca8f14fe0d3454546fb8c961bea2d6c0352d890eb63a98ece828b05145528971075a150c2d64829916225d240cc9bd10311df605793d887631cf41e683b1057e0a820c1c4f3046e1e7403d858106fa5af49ad93810efa082c101818284030804169445b88b64912152c2bd054919ee1ad867b050e200e00e88868fff048c46147e5804a37d2048c5f324310006000809087f300041fc418180020602103c001040d141e00085068f77000493747718002577a3adc001178d1c6600091ce8e2f00043ff42138002084a385c0010f751b0e000890a8d6f000448343298652308c27784f118a51a6639e96148d0707a45aa463fa04a0c1c86345bda626164209fc13f197a28542988fee869b1e7452a8581046a05b41ba834d11765c6c3838a910b7a58b40b845bd8f4a0f6491c85bd15110d3638b837502da1e742c087eb108623d49f9834d165a29b2318cadb17325c0c5c5461789720b44a94460985e624a2122c3d72509024e63d8c2e8003000435b8093100618fc3b885370fc9000600080938e1614c43b840018d32200c31f88290c2e09143618771093a14dc00081430c121a0c6468bbd01261504183863126ae10ac3ad46098c12177a122c2450a6e1dc2122c699100618fc41486170cb21824000814302ce1c643aa91c70d0632345de87710126150424e8303195a064c12248298a561dc20b3c14302cd200e29087708bbf527c43f88150cb2177a400c7e1161e4b0c2a1859f05411d6e21887cd0eb51f96a4280008fbf00f432d949a84f70cfc17d827a8e9f139cb5e458f8206230c39f4373913a49aa045c6050115031e1b98c87164901be012806f2d52031c99b836b07aa07de0fb874e818f01bc11c82d106d20b2c09792692d524cdc07e8e0906ca28043c180c308aa11cc9208dca80df005c11c8369024603640698df5018e17ec32095d511522b744ee8783005a189c03784450b1d1f761b4836b07d25d22063c0d301b2037409180170472031cacf8ba30c820b2c52840c786d2034c06c80dd024608e48dd89e30356240c19d82d106d20fbc1658783129a340c06344c3898619dc51c47cba03e3bd424b902689033a44b5a8e568243027c24081208f8b06ac1e581f48f7b1e2c64091d08edb26745ad474194262892380c445071a112c0044693a6e61a463bb8b068cd300944f0427d84fa288a28fc2391ace248c19a81490059146e1dd8daa8a27146c28f85128c932934183893c8a37147c28d4091830a0624048463782a20ada302c6050922127484a46059e12123c78345e395ee30cc7028a848baf244c2c5408f92b2087c10e8045011e277407c45ab83a6359c0ef89308b53485c004458385aa053c19a45698bae08c49b3924b1765153695984f9acae1f8226bc23326bd130eadd96eb098112fe3c48740896b1c5c24191e5160d120e11695ec830f0c840a089bb07d6061c1f68482830f0d4482d80b325e20af40c386eb1401120e8d389ff0dd22532206cd2b09da42f21fcc2330f790fde25f84a885ff0e2417f865d0eb21a5c1e2885310aa225c408829f0006098a19cc9c722d2120c8bd43358672001419a43a3800a4c921c7d3e318fa130a1c6c6c927c63d0a15bc2b71f6d0d26957834f12510ade66482b7113a390218fc42b0f990ade18f82b71eb63f0c32d838d1dca127447688650fa23ef408b876d24ee001c7c18cd321be0d247b9438d856e484c7ad42b7856e3322196c0711be90ade12b803700e23f0c32d85a91f7a10ec93e885f240e0adc36c86e90dd60cb41488d571f4a0e2c9088f82871752cc15d801b0506153215bcfc30b523ef421d803724fa216c44b838b1f825ad412b8071056e3f0c6ab82d3055e0aec3458f8314021114ab088e327c63b94ac18fba87173f0c7de843b006e49f442f92070b52095c038865b056e0e2c6ab82d305763e0c3a9895687173ef421d832d8b525ad218fc43b1f790ade7e182b71f7a123c7db42b79f7a3f0c7db865b063e009472088ed10ca1f441688111065a3b9499b92771f060adc7b98c8300aa3d6c3dc8349851e00347d2432d9f86196c0128e4111da219440a811124263d6c66e8f73124a3e949ab894f12510c7e18f8fb68653308cae98a8c863f10ec0128e4085d70aec1d183e707d2257c70042dda84a1814480814f1096362419b42c7807619742c142b78ce60aec6c0823f05a5070e0028264830f0b1c2a641078d220ada07bc65b0c924842065c663007a097c4098981093a203c90387cf1016225ca198701045e12749089561286a1c044ab85dd0f2e291c950941e81931a5c4bf40c78ce639ba05cc061014f009496940859eba3dd444e828d1c8501ce08384c480b30fac4c64033800a48da007caa300fe020452c400d82d2001600780050fca003419692130c6900163f2800d000a00cc89c88950a5e4552019d2130192015c1fa87e5001a)))) (q (q (ReplayFast.packedGroup 6 0x1a74156492582524972442c01312490f4e1e98d6e8e63221439845ad808616b243fc00d10fd1d461118750931f0074535460b85a2182a4b3caa712cd110611d84408d4f24cc353427f84aa414a035c06b04fd171e4fc8b52840f171c1034429802210a24c4c0d3149508363c5820c8be3088c2f843a7842a0e9a4c2c42b1fd125be23c8ba48d9f0be4367495f82522ad2281c1290f25118e281846286b726cc1ad839e85fb0bf41898f5692b3406c20449579c960cd20e5c617151d065645d88b90fd61fd40ca82030395253e012841308991a4eba288bb117a23d44708692928f1e9434f939b0ec524f602b9414926f39b4507492f92e62fb2492c023015e2682491c12901cd246629580f6922f42046d9913092172f6c25445178a2e3ada483c67f1afd240e79f80f692033fbc29b915291df282c65c852f1fa123ae1888d9c91d323a4021803b1e5923a667b90368b6b556420485b491ab235ca4a8e5b00623be2398ccbf1df200e47ae442f804a49a2216c2d10f262d02125c24b21d503260048e9105a21b646fa8e9f1d2e123c39888d51c4e0324215842d1d2610bc5e548d59d3e0b4474880091d2e1cc473d848f0db22b049098e5700863b4c17c918511a91cc64cf8d3129663a5474980f91036389a064ce7b007a032474f46cb8cca1cc227cc4f90a1d182e36586c92c15049e00d8011024e04a4ad1860a88bb164c22e47d78f520b3401387d691c70ca4ba38a68847b08f42f781f490d356ec33b84c890b31fbcb1386c6906b0184316481f94ce054c0ba405d80ba18b2033d42d0c8a207ca1580671c0520ce2a0844528560074a3b92b28f5f19c440f401f8022007c00e9667135504de14882571ac20c4475681370db23a84752848f0086095c6b18ed3139e34c473e41379d5a3a8412b868b085604dc6b146f78a623aaa30bc0c502e117262c8857301ed161e98985868a7f58a4196c1630241057e2488a5a81ef43d41968e9b004a441c3d780f72e420b4c9f1926b14d103de1968e9b10fe408c0218ca72222009488386d90b923c6c29f90a50d2e03dc769897f02ae06ec17c842b0242405c0af453f8db2408c021883312fe14fc34a9101254a35b41cd89ac8b931ba437586d9065a3a6c43f90230086444432d8ca7004a441c02288fb21fa10b493e885f240e4844852957d0efa0e3cb98927d10be481c36c89330f5e25fc2e486170d1e440433f95392592275c37b89fc90671ebc215842d21fa19c434444cf899e29741fd41759656266a034c0691dfa05d20f0c66525a905d633981e100d21ac4143894d02fa05d47c841e183c201a43588673050e02e419e817d06b250ec6fa883525aa25343458657257210ac41984a7140520d60349341058619cc143817d01721ac46fa943b06b20cf40f08223042e1bac83a858b145e1634313842b094e20ce41a971d106520d646b9495203120ce41990192042403464a84029067098c9ab880b218225bc879481f888a56e231fcae91cad07863398069050e0d6417c86b103c205a432441e185f201a4339828706b21ac496f8163217e07b478e85310c7d07560ea81e104511fde17c83848f23010c7d746d7808200fcacd400f9546003c36b8ae28ef74a4c3c3471d81661c720a5c14b2c410e7e150839f1131182617c860913a113465c98b9b09a22e422e6c5cd0bb22f5a289c3350a260534b4b86ff0a1a4cac9e782f6882b105467f86848d674f8c3c846a58ea644a2303c3b52e0d11fe00291b688731dfc14343a1ae9e207c149431f8a6e3d8a178c5371ef10a967758fc9093a3f9a10dc92f242106a641a86c283274844303956082433eb47d38fb5091e06a471f843b0cb623b443287d110b6219c0c986d904363d648dd92130cca21fc0088ee304e649dc7d48f81024252cc1c78fab1ee2341c4698a1f0a72162a10dc3a11c7d06a60c9848f0db2009418f956705a63d64ab1885b10ce472c0d48ee3008a23ec7d493e304363eaca8284b31ee211fc15d8f8084371dec2519405100906a618f848f2ace3d64ab18865102a06a490e41939f6a086c7c081931dc6123c9098f5900860a9471f843b10665ad4347828d10b23dc2152c1931dc6086c7c092131eb2123c02288fb1f5210b415293568437086c7ac80431f6a123c1788ed28437064c9098ee28327086c71f843b03263e046da8fb48327086c71f843b0922064c7ac83a18d6636e47d24193843638fc08b843b0922199486f8df504ce46ec7b88009002201541398fa9071e19ac4348fab0d4a4a94978865f193a33bc4c2885b0c26219c1e4840f03262ccc29c940f074208fc55e421baace3ed42488f5903524d5c216843913963ea410d8fb08d6723a43fb8f8104ae3e9c01b8fb511c6219440a94970d660bc23fbcfa7006e0bac7b8828d11d21fdc7da48e99f4e10ec7d647f784ae3e9c4718865102a3d643fb8fa691c7196c47184028f8b08ec3e248e39f4e1ace2478fac85e33d6433086491396285c1788c8d1f550bc638789cb169224da152c9d10c920be415241a993a2192417c81a91f02268c4e541a99f4e12747ac86610c920be434b809d0e1e1acc468889703520e1c91689ca854b0e6ca9c80af05e2192c15282f52b6a340c00a81751392251a46ec47319b509ce338827291af00f401b80431c49235646a83111e9d235672b83131c6d) (ReplayFast.packedGroup 6 0x316438a8aff0762314c2b582350b76179cb8d8c4d1176227c2b243b198b25814241427d95fe0ec413e84cb11c60b4a1d8c27d151a31642658c53046a56ac45e87d917360df45d6429786fa2e6a13ecddd09960ec4499802504fa0b2c2b082970206163c261847a8ac3301c62c8c53163a2e6a14bcc5909960ec42e58bd901ba15843838d4718b509f60128c590996314c1d8893302fa169cad588b71062220c2d58549187a0a5c5f2810104fa230a2d5c02505962f9414b873f18790a5e9a8930526e21014136829727ea2b0c6478ff9079648b22d3c3b1099605f42a485cb01ba2f6410f82cb0e4608e42b08e0906c9158609e83e51651152601295351592104c36695f28a7f227407b44cb84221a2a1d8cc590762120e3838c5a8763132c6298c590ac205c411681530af61524603856f09061f9c3f488410fea33cc16a960518622e6c845826f17ca0b2c1d88a8d0a7e30522a4c4cb18a615244458bf68a7f05c40cf96af2c0a14fa265cc590a922fdc0b8858102a6257445d87eb0906301c1c196f309962a32241c375090515863918c0718b20dd40b68171045a1584629960518622e6c84581530af626542b787e90fda09bc3fa87d917ca0b2c546807b0a7e4d1c862456198b20dd40b690c32c5915263868c588a8b4f2442381e68997132c5cd453f8c2e30c2296d05126ae452a28dcd9d11d656a217ec64906220bf227ac023002608fc01289aa893f559c22d41dd83ba559c16681dd08b700245c291ba83bb0dcc94482430f56116c9898027280a17940ee876d0011116e12187ab0c4e090c94482cd0f56127cbb683cd0eba00243bf845a893f4a2412182cd093e13d41ee80090a361ba470485a7066e19ec37c451b801210249a044f584860b343d58747036e3804004449f8bfa50142f0800904864a24b02849f0792133e1bc853e893f1dfc5ad445fa46e25dc00442038b76080c22f83d91a8e0b5c9898b970b7e2e6222fcaed0b990f3e94482d7847606b430a807303e9080e2ed820315da2d2a101c479168d00ae2dd8b9900be080c1028b910bce00ac05f83cf14da0b445cd95cb09da117cb4282d702062e3c37380250cea08fc55743cf805602fc5cc820517224b44510402b973e2e641028b9102e208c41e78a6d09de13cc5108b8f1736117c67f840508262e542b0802b117622e444f87f526962ecc5c58b8d05c613d21e7cb9f173208145c8817104620b4456d8b9b2b96054c2bb85cf09da117c0818195171e1b9c01283691165081627484e7148229b2101c05f02e22e6411885bb040629b453c85e71722123424f84cf023a081407883cf170e1e7c1668b9a899f08c43ec88bd099d13d63878b888407017c0b88a79173216ec1688b9b125a22e43fa879f15b6179c5c884f51712146c2968b8d04060f34b048369160913d6b79838306d218c202fc1710b762e5c2fc805f14da13d456d452da7ae05441dc83cf017e122227acb9905a22e6c3cf81a102a615dc96b88b90fea5abc2e180bf07721226582842f847e10bc0aa4443898e2e4a02fc5bb172e110c5cc8b9b24fe05c445b88a51176227c0888adb09122e54345805f10f5082e27985b90416247a244c4230eea1592221c5f902e22e5c0d08b99093e110c2778b8f173a4b841dc89ea888705c42fc849f172e06845cc82310b7613d456d85770a5a22dc45c88a50fea17aca9684fd077252640cd8b990b762b6c2bb852d117621cc3d0811109120a8439b8b9915b615dc4be8907171e324c2c8809717a6110a27ac7350d3e2e32267c9510a59127e0a98ada87b724cc41443a19562258c4b942c58f4a40c213fc49f12bd04ee1908141137609fa072c07b074101ce09d804b01ca33640f4802903d6074c0ef84cf02860f6c06980d701621fec162854f00e6283c203c425089a15cc7d943db8096133c6508143027603940f4802903a6077c2d5861105ff1134345413b81ca012c09d84f502760b44909804b2a32039466c81e9005207ac0e981df03760b34203860f05fe11342d587fb0a9e0f6a17fc57319263b5c7318ed51d1a3a0c17f8ea88277012c09d8ca1099f03940f583da828b1b1c5bb8a2c82770b440e981df0c1e012ca8c80e50a8a3364363868305f20b4466c81e9005207ac0a285ab016202bc26782c5027505161688ebf0289151616881d303be183c0728cd903d200a406b85ab0d8e3afc3418145889a309c649812481cb03940f58a0281cb07a4014804b01ca16c40588549028a1dac0f585450b66035c2f889930d060b3450789a2828b012c0f581e901ca17c401485b10a8a02c42d980d70446264c34182d308d6172c4d140e5932616440e989c903d200a40ef8229009603940a1810903d60b4c1f6867f0dd21a040a240e58096074c4e480e503be1fec1148993239207a401481eb133615742c8878926fa1c6c2da89a102b622b430882f9085611e401482d30db2241c3478bbb1a2200d44b293571ea2455a4d1c9651e7526864cd8cc50ab9266e4c984450b21264e0f594048a2f2f4c28b495f9c6639ac76c4303860632b20f2c1e512be37d2048c09127b124ae332800d125522c606f810887631e941d845658aca22c233dc7830cf51a7632e9210897f1e0425f447b82f6288a19cc47b06710d5610e83548273092409c420d8f0208322f8c2170be10e9e10f83a6855b)) (q (ReplayFast.packedGroup 6 0x19cc1688b0902d65d9c28a906101e605c43a18c0f150a30a45c8822f087233ac61681472c1a01fc92393f50e6a1f4c61588a5084505ae27e838d098e3a8c95b8723055903ce28a8171150a30a46198b91185e08bc079857c8123017c339874b08564c4cbaf92db00ca0f4c47e816b01220d9c332865703760b4436c842b012e232446a8c93058e55b423f842d09c248ca216c42d04c609f613e8e5a885b203c903862b0ac50d9e0ea8760858f27dc4fa8e272e3a0b1c72b416b919201a2048cba313ba1da202fc2d10856017c048816b06ce16f4073436787d64e642c841f5a4765bb46bb416b8122227400440918dd2024402f842b07e205ac216949882d705ac0048a270dbe51dc16882cd07d607d41b383f9070a340c6d38d3c87f30e0c4ab43678d0633b20fac67128ee087c0558aa10996213c1c28cc7066905ae5a087688123017c21582d123ea1e4c048876880bf10ac02f807785a21b9202fc2d10856025c215947700be01dc3d083e5121e1da41b3816b2ebe1b643a583f1122a19c49c6873103ea56c42a783f9248216cc2bc8c3287f354ec24988de86cf10aca3b87cd258607d6168842b1926145a0b5c2d10856420c288801d202e261203bc3e508560b4403b94990f42243c2da855f00be1ba41b494770b7a07d4b4c816b044613244cc924102e2003c57b8b1703321fb43ec8c290c4a2a120fac8010ea25a5c19a95b680ef0f946b787a1121e10ac1f581f50a8210ac37482d107ca017c2da87a1121e35bc2de87af0ce252643b180972ebe352403b85972a1a433c1b384750f7a32ec920817101da30b457b8a8517be30cc5ff81a107c60fe203bc2d1085601da0fac6710b0e07d4a1445b587ca1da22d9c65d15ca18ac2d5d22704c5017e168842b012e0b44b0284af0bce10ac2f984790db21d2c2d58671271a16442b989152b6210ac1f2862b00be324c46c90791c6220543b945ab885616441f845a78e464ada231c53701c107d600e8628834f037c08686d508c647440d384a303e9091639d82448b2f0c844dc458f81f25a422bbca051df515c62958ce6869b0d34547456b80e6058a2b2c3c10c6d1526730831b1d165654724447f9926530a233c0d301b216c42a4440789be491a1d6c3ad1d990ece5fc846717110c76baf9512859f24cc48341f3859a4aba0efc045024e18b20e3c59f0df1063618e83ed07d60e0c38e89a6829704a43be408d95ee2bf42ea8aee80930dcc11088f900920094920808d0d0e47d47368472811b01242258a09121a49040128a010fde557c0468472818f3c4c64490e4809300941678565009218b44ac802508fe1fbc024862d0aca063417c889d11f6253450081df018e071c0a58170818f009404b842b0fde23ec4998b2117864f3c1d980c70cca40aa0e3c02508fe025c2158565017222748a380f71e8a45e4893856b007a071c3aa8bbf178229cca6886b92415052e3f78dbb12665d246ec823b0f0621640f9814b2cf1077ea2f8d9f03a6077c203447f831a012444e847f0b1e1f322b2c18d009200942b28383129a36ec02c83e5066a0bdc0d5869f124607162ff81c48acb0094024889d0aca063447d956706760cdc1f483e7029215c49e78d1e8ae30cec1e4833720ee221c31e96468acb087c10c898c831b012447d802500e248dc0c685710aee4f8c1f283eb0b2e25cc6398c75152a317c35f85648b2f4b4c911860f0d9a27122bbc0252a0631c491b889d11f615da2b8d2370092227447d802500e2540c2b88577a94a246c68f457198e631d42cc8a948acb03c42cb418da46e22740128af72a0636bc639857719cd01262d38025012e10ac44e8af70092011402385710aca26c40c68fe71dd63d8c4c0837726ad15960128097085622740248045228e3d1482691790aca26022d3c0470f9a01241f2892f0896163e21582f9199e24722b8c91921e10b3e1678449126d15962b2842b0c5a012457b8377123915ae849828b10fe41322b2c0612ace23122b0cdc7171115160b68770866308ec3e28073254d0bbe177898a856708b41988581056514564868cd7248113fe2a093f928550bbe177860b15d513f6add838c899701cc9dc44c389222d7a241d2c11be911ee023862d2036488a238c19f0e661eea205c6c72baa17ea1d8d62501ed0c2623c8220852f011c316851516c109f629b8e3683cf38ac821923282df0ec461880950bb62bfc0a9822d04fa311c0b78c59052e314c86181e72c5a1c3445c836906ea2fdc3fa8c0705c630540cf8a47218a316cb798a8c852f316457f827d188e1c5404a82971b6213fc626870718d10a5e14b8afe812b31640b8809518a64c4c2414095812a316c1848c070f4a11543868bf68613025462d83d115fe08d41d88c3104fa311c0b7892707b231342df84710a8a053c16a8309066a2fda04acaff046a09f462383b1186205bc2e9870917ee0f5404a8c0706ea15142c18470812b2bfc1d88c311bfe09f4623857111761c245fb889f2be2101445b88a50ba608d40b782e308aa30543c283df0816313432693df034a30f422780950e15102e13e8c4715fe15c41d88c311bfe22ec3848bf708aa1e041c1889f2be2101455484fd0c265564a548dc1052e03da1d8cc59090611ec62c870d17ee1e941eb840b18b209f462383b108f6314c6268b3b0eca305223dc27d188e) (q (ReplayFast.packedGroup 6 0x3c546cf91190eb2452204ec0750d2e00e481b865d1f9200fc04e8eb301e643c418781470522098c40588131022203c44b87e30f8e21249039435053e0a6c94d8007001603d40529387010605641178507023a1f4c3ea87db1062220447281270d5e1ab42ec84a0824f15fc1b88345070103ce7e48075007240dc18d88c1102221541f280f32231027601c90371f9200fc03a865d013a0f9488c831504c6204442a80f38eaa0f0a04ec039206e3f2401f80750d2e1974878830f04c6202c44b9435053e3cb404d8933008a00e481b8fc9007e43c41878263101620dc40b822521c2451486a814d005a018c03090810516245c19e81fb024e0cea03ac039206e0e1c03a8f2d013a070487881cd044a4514916944d01e60a441458eb32a224202079c33d00720cec81b8fc911822044424880b102e43c4188824d070226c40a380f3228e04a43c98447122d093601c833b21e21cac8a3822b028e2b6a115c44b0a0508962928fc8839b01d4796804b038243c401c9037039a0a441458eb3106a42020f6c04b007226d4a4191490a3a45120e6c039206e0704878831104ba203c903809d00ea3cb434b81cd064a446493a8203136a45220e6c039206e070487883111711070604e80751e5a545c7e4809d070e14948a2922d07065132079d511028d027601c903721aa03cc7e4803f060a01d4796838922320e541c386971b9e1bc429a914903de02741f290f0813b0da419b809d07b903ce03a8f2d071238b488c409d8cba098c40582470e960f5c2168fd513221aec04e4075870e00e481b81c11f9201d486a814101e60c8417a86450c7a07340f0c3e5223107361dc83170eaa2fec1f680ea81e701d486a81c11f9200e481b803b017e1a5c32e8dcf21e20c4413192731016204440791cb11b6481c48891490b4244641c887552d261afc04e96c7049a451204ec7270e521c6203ac1c11f92027401c903700761a5c32e8247060e2df4378826324e64464405880f102a0abc41b920712224524a8090f100ea3f2c8a2880916b225ac16f866700a62f8c8404075807240dc1838b7d223207047e4803b0cba098c4079207122245240f681710286204c3e79273055e0e4c16a80bf070e43c40f081cd045608bc52f84792482167463b8bdb177a17f42fb864523fa1d7c8ec87b300ea089407941e1807619741838263101e481c93986f1017e1a5c3fc88e103c21d2c13b86af08f2510492042778d7e47020f0c65d04c6204446d842d2e5e1c420e0c039206e197434b803b013a0c6c939933b055e070488c88c1101e481c48891491016472c05f81e121aa093664696972276490422e41e1807240dc46088151026202c18d814f05aa0784466899083c300e481b831b106e04cca95833d0de2091c3db880904ee014c333828921010706460881110aa0c6c3aa81c1078d00e62dc824d0556435401c8111001a43c40f09081067e265c41e87c728f2559c75941e188be0782155c26b0b7100e62dc8039049b53fc7e44039a4263cb401c85b908be0b4c157887f237605a4ab3866504d609cc00983c91d6643548a59131049a04cc1fa80570b8642bc50082aa8b87027441695608b73022422fc00d21e2484c36c914b24c6170c89d9241059a486c22f88d11bf220dc0b885cd0d8216e22e1c2cd24c6452c87892130db231f422f90af03ba37e434b81710b861abc46888370b9a446436083031f920c9c86a45cda9fe0c8c7e490d5132e0cf419f8c452101170e9098479121a170c4e191188b87484c79689530b7350ec7e445b5991a24320c7d147088a44c2000c18f000116ce5cf857180f62c0a2b1c52b0a5e3d722a7cb7315ed0bde19d833707925132173c047081218b213ccce70ae214bc7e441c5aec214ac4db408982d200beab3800d03c21994909943b23760cd4500894d20061a1400a866f005e022416983ef266e5aa43c0860681130b9c16482f7043224d4346402f8cca1a1433786670d16559c0068df5237600bc009827320062804a1d92132512078497882a905560e3c165894b0d3e37142d98a69038a422493182af0856280458c8563146a153c13c881d0f8e218c04488ed028d16ce2d98a0f16325b8a2d9cea51c92254c71745a78b5a098a2c3c07b172115f66a18b888af301cc8c242bf857e343a18cc57906320c5c71b4579856e0c6c72c45639bea41b4332827327c646ec009816928760cd490982c9134a0aac1718d0f0f4a2c6451a854f051e4124724454f9ef2149484842fb85f61dba2a0ca091239145600d80130c59144666680b12e3911fe17c8378841f38dc7118e47041e394223ac7cd1be910e626d8bee885b19746a241f3870607ca211d0e3217645c48bc91270dea41320baca9714ce2afc2b2817487a71b5c7ae4367871e275a17dc17506fa2af2044d08901110b1e8d18ece82d72b2c76741479d6606247e440f3a29639cc75990372102435401a833f05f6250448b40919d3e21d4838405f80be19cc168842b00ca024435895c32d1643a2048c05f05a2024407980f91df903ce3d0805f08561ba4baf867305a203ccb0284af095224ec4cf8147144e05acbb38477003647d41438d4107e105ae27e838d0b4e3a8a0a3c05f0f421d8c166934109fa006c2d140f388560b44079822907d6090c5d840f38d3e08543d0805f08561ba4a3b975f0122) (ReplayFast.packedGroup 6 0x9b415c82db113a1a2c392894d088a0a6a16dc8ef091e0f9429582da857314ac37486eb057223bc24783e505b72b949ab42b9808614c4146826d113a1c943f08833053714dc7288e4f1c8a123c93e866b00b62acc42d84b310ce1bb4723427d802e0a34054c0a904f105362958e4c81532274138401784da2b5414d889d04fa05342158017015204c629b8082815322743c8813124fa216c4338833015104c629b8f6a815302a429b96df1ebd02a629b8f691ebe1674335942f0a7214243f8853a802f0534215829b113a09f402a907515aa092451e903f1066005c81980010cd602a4500894d057214e4a17887110d620fc3e8887905b651645ed859d191a3be409880232ec2404493b8477195240241c386b285b740d46688695096631e422b86f10b265a5c80840a9a06619ac000903f0856092413686e90dd61f8448380a90a860ae62869469202240d4154c6f118f102a6000903f0df22d8c3518cd10151053614d889d04fa015483a8ad50492053451e903f10661a2c8199477000210d41fa866b0b1a14e42a1942f0df221c4437859f107e5a5c2879761202204c465486f1070e201c63c8697206a4a94804414d853622743c8827d00aa41d456a82490a6e3da47b588330d163d7c15c9477086a3d8c335814d24fa3d5c42d86f110ce31e4a1786331ec101de144800905a241fc03b828b0536112c80b82b9055228f215ccf6905531ba437581c7954a25c42a181c68537158c425903a80ef0a24004807708963df2144d07f0d16253414d82a905120aae481844b1a950aa683f829b05120a7e29b81208537575428693d525650a2617b836a84f7048401285371a9509de70983d71711097669680fd2e12280429e424d80e2354487d42478a620002112c12b1392190452841fb8a4214dc76494831c9107b6500955e83c3009421581112d6a39845668ffc839b00f4a8440918122409a0e0caf702a605c20d4c7df11da389a0c7d43b066905663d78c66828f5bbc0b14127824e047608e86a4824f44ac08ec757119503d6012950281e71a5c6454039815e00e2075cecf0eaa3a92063c65d04c502961f2897281430d3c40194a2813b031c872869d2139025e37486eb073d020e7248f63051a3de203ac2d30552544c27a40399c323c941f682a0806b5d7c154400b993e439a003cc632215000e1a783eb07da1bf2000c001215e452c0018071004a001c0059147006a43c43f7926b007201d4345844907ca251c1c791190eaa05bc62b8a910b32310203ac08300e900e600090af007240dc18d8dd5030e3f2203ac0030016451c93587cd089201d49e784ac8107000c01280070016451c01a90f10706025c03ac07500061ba400090af0dd6001c0059147006a43c41c590810db200943f7914b007240dc33082470856112451891310d1e36541fa805b0cd614e4207887110d61ec440a9207118e48743818f2d06121aaa03ac0030dd2000485786eb000e002c8a3803521e20e2c84080250fde452c01c90370cc2091c5fc838300ea10ac224913107ea016c3358a310d1e365429c840f10e21ec440a88c7243a1bc43778f2d21aa45143be8221273e5a5a03ac7cd000500d600090af007240dc188872b05162fe4589908080172274001400780062e7400390f10e5622748a34007800600948a58001215e1fbc1f291190eaa251c5cf4003807240dc3308eb3006a001c32186670ce219cc84490811fd6000c1578622800f001c37486eb001601d400482cd2296000c1f2863b223203ac3aa8b9e80eb1bac3748001215e52cc1758b130716006c88c8df7128e1582005ceb3000242bc01c903705223fac1c590f0800f000485780390d0a18ec73a8feb1d66000485786850c7639d48408055007240dc01a866100060abc3458b9d0856188c389866b0af6063a001c001215e31f4a8984a9097500068a58039206e01d404e80011d66001c88c800b0252020c878830b0d2e19743aa80a1112e0a7c001809b04c620444078855240e0f1493a81bb08f22412050c75510a623441e29275037611e4491408380023acc005809d00e60b9a005c007223201d401c90371e5a23a4a1a889710161862003c0011d66027403a8039206e001c7969435112e202c90e82f908f5001e716809c8003027403a8697007240dc32e8dcf006a03d4796811d21e20a4412f880b1026225c3e3829f000e026c05080a5001644640f4952102e204440008082801700e481b8075006a197408e90f10522097c405889701e61a5c14d86bf1022215441b8817013a03d47968dcf06162d3400590d5028243c401c9037061600d432e829104be204442a81270eaa0f140dd918480170c2c14f80a10016001c14d8ca305b609ec1a186f303520ae2093d0f1007240dc18583b9006a1974148825f102221543aa83c5037607b208ec0f51e5a00e481b8035013a1a5c32e811d2232049c17c832104c64354645880a824f027407a8f2d023a4464039804b007240dc01a8697116a0c5c4058c8b237e435208ec32b0ad503d601c9037006a01d432e9435112e202c12f8291023a43c2079c039206e00d404e80750d2e03cc14890f101ea3cb4a1a88971016047645a81e081eb00e481b80f5085a0be42b540f58eaa0782079c039206e00d404e80750d2e197412f86d11bc2202c23c8897286a0a7c796809b1482))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc8ba426da24e273ca1691248197583c54e8e1c812f011c04e826d085651dc03e803b03161b6418b830704fa10f4218809721ca419c63690dd13820a34a169501076e3cea04bc2f9029e00d40c5807d2b2a05041a982a9012e42a46c380cb225509f617c803503163a2c2a48ea502820d4c04b426d88565d7ca3b803503160b3416884fd2b764abc9a0834f07e2006c2c8853d001e3a2c101409d808e198c03e803b006a062c16686d904da100cb5a93571b72217c183920704fa4abc1a790cd05d6027213ed23d24220aa4060426d808e198c01a818b00fa48cc24e923f121a09f4302923d0e262e742bd85210dd21bac1368a0884fb243423c82cd09fa0a0c62186f8808f00d40c582cd00fa002427e9341003a011c13e8479093a48fc4868da90b3a3cf213ecdb900125ad49ab800b05f223ac37486eb06b5011e1668035001256ec0c586d900fa10ac87d94c928ee5a5424e820305222e743838af2806b0b4427d803504fa0aac023831707ca274a155c89d0002062c2958540808f0004931818b11d2100c42f920704fa00d436c831b060e0aa404e82ab008e5462155c6d91fce48447c542a987ca25cc0c38c6c84fb00d40c588e900021b6413e82a922165c746dc897f20562b14873869705f223ac37486eb21460e6c4dc42a9806a000416693450e560c445ce93570516181213ec03500020b349a2853f06224d5c50486050516112c5c740358002498c0c582cd05a21b6403e9051141a1f7c42f92072422402c13e904d089647d401a427d8a56000213acc7d208909b6400917484d312746da935720150926ab0900a840723a400086d924663b3c7308f510a6e1a5429085311c923b0476494931d99062e00682cd093d01f602b818b1df601f417c8311062e2e9c2bb8f191e4605044dd809680fb080c1348e2f03163bec03e8f2d0a5614dc29886e31e8a3bac7a395011e3203cc124420380ae3d2436c8f2d031623a477d8f230c321d5402d880f0d2a1a5c29886e3240e3ce47868f470c5611e43d3405780ae080a079c4311279015e02b84450d15015e0c58efb00fa3cdc345842b089638bc02b941501e63c62101cf2d0a563d120c5cf2d287609d203ec26d04063d1403e872b1e3101f603e866504063d148e483a31dd6062c7174203840650ec03e42039dd601f444e8e2f0312003478c407d84da15ec7a2889d00f90176023805c80fb01f478c8e2f03123bac796826d1df6198c474807d1e320df41bd82611026218c2bd8f4504fa558c1018f471016205c1ba86e30286019c79b8db31e0e0aa44a68bdb24810aa60338479071a2324920950d290d09f6796826d00fa3c642bd8f45085609f47178189086251dc7758f37285a1b8a13ec26d0af609f2040c1dd0b2101f61548e2f01e610ac040807d1bba29b2079c2a91c5e3d2477d8f2d07ca3c8c93c83171b72202c23c890d24821b8c64687a71e2603cc78642a99df63cb41f287cd1e4610ac0128db90a6e24346ed8eea84db09b4134c26904fb22747a2426d9c5e09b413e8f191df60a445ce427d84da3bec7968e2f006e09f415482f90aee2e7414689611e0d0aa67a48efb17f20cac1908f231e261d54865427d9e5a09d629b8eea84db00347178f19031250ec77542698a563cb2124c0671e6d02de1aa80b704510836b7181171451071e17c8daf0a3627bc0a0835a838b3a4c2598e94829b269406141398a6e14847f0413385a2420c1f282cd02662274b7181690afa0d24392413385a22e7438690830afa2274b7140e39ab20ada036c03f002e3df403680e302664abc15d83e51f9d04ce09f8357279e09a437c82fe81c719cc0329083027e04cc1f6813906ae4f3c07182c32dd2218400e859d098a153209cc3ed21064abc90b82c3003a038c6628aa4826719cc37586e901c60d5c328406d87da19f4032828500da2794841813f05420fac106403f802e227401f40e3a10604fc3f082a10b3e1cb2030d08305f223fc0e2403f9efa260c0e288f91efa00fc09f80610ce6279447393450ab609a43758a3e807f009409f80491efa018433989e5268a24244a693e304f21cb42f08a96802f005c0a681c7051a038c1369075007e089c7e6405b8eaa10b201fc8ef210604fc124852f007e0aa4286827521b20fcc89a81330de2016c13e880b106e1eb409c90e101361a3c34b8695070e42cc89f8b230b3a506a154c02511de420c09f82a9226a1124a8f9587202e3cc425885df05b644fa154c66b00b614e4012827d1016219c27d840e84fb23bc30c83e5199109b6b7b8eb681c741d4146824904da227404287250b5a3aec41985351d5e3ae4000866b00b6038c345894d085609f429c88d310e2205430c83e51d4109f628694691d120aa475840e3851a20cc757866b07ea000475d82490dd21bac3f0827d0a1a1424a348e890b263ac40fa86f10d2a12cc071427d851a1ba437587e110663abc02d866b049209b429c85430df2167cb4b8e890de209f41c382ab25221dec3a486890d4210ac63c8eb08557017c3ae88d31d4221c4144c8150c3109f61fa884521c21a5c34a883d15ce3ac443794db096210420e3c14d04da272c4818a17051209ec1558d4b0dd21bac80b81c6829b005c146826d04fa10ac15c87cd02990b6ea3b8bda85732274392883308c509f613e8017053e0a6e0218531051a) (ReplayFast.packedGroup 6 0x22fc03587fa808305ac20c8040810f05ac168808708a60102043c41900020154331816b004a37d40948111010e0c44406852100a60794844408780020154331811110e901560ef802501e60b2c11f805526823824008933703a601e4a418bba80ab077c0128df50002398401b8d8b02d604a40888ffd00aa08c441984352082021c33581a30f82404c4338ef70a1908c60ef8dd3000105ae0ef802520da080c094806f081203ce00080f30a6e077c09480251ec60a4472440f381e600946fa800102d620cc09c416b804a118a079cb8f046211e416581df01e6000409481110856010483a816b031259dc566805326823de2118c1df01e604a4168823102d6384cb7989d9171108c601282cb047e077c094806f20da08ae00f934083bf46ec00881df04070b2c9a041df804a37d4168866504e6484ca1d8001025204440ef8e491ad63f4c7bc80e12112197c14781a30f723e6c6488139191a0b82079c203025203cc168866504d6171c2fd420381e60b4404441fb8a6e0a920efc537000103ce0008129004a04446fa861d0406048c0c581fb00de077c767905120ea03cc67c916100a619c422288c3084d07ee101812b000200941658adb20da41d4add93410022014c00f847903f60004088824d23d5080e0129337047e0b2c704906d15b50796a15909083c30b2c63e41df87a203742a741d1ae464fea0b5c02502d5071ea57848b0d2a4dea0c5c2f91b5e54744f741299bba10ac000818b02520be46d789ef25f214c4884418b800250ec14f41298002442c81585371b465c7c2538120824f359cb32411f804a090409780ff1bf65aa4168940525124d041af85a1140209ac655924107fa09ec5c840d1804a19cc0328f008083049c01280410bf63a5a020c001171e498c09380251d9e047c11f82cb07ca03440aa8ea51c92040c43492690082070c7308adb03c2097c18a86a91022054c75e4127804a049c17c8001031604a423c82d104ee3b3a0c5c12707062c140758b9e826300a40ce89f31ac904a617c94731cc20cbc1384127804a049c1f283791d2d049e01280291d4a05a47308001062e51cc0009233058e2bc444a834b2bfe392208fc2d102dd041e088905c819704a42c740a98f52009c177408f8b96002a02dc8c919e207741d8403b987e160457c403588f20b4428895792e39002e168818b019602a4083805b006a02fc005803b13de001c53e833b03d6249201dc035017e002c02d8107015216ec04780cb03160b4416683eb02620d34828912b07060c5c53e403580b6041c05480cb0002062c16680350076001c82883eb0261002e05485bb00b6023c11b9365117a1f643cc80cb1b1e046c078807b1679001e0058755000d016e05485bb00b6023c08f80bf05a22a441668be702ca364a08fc2d1015216ec02d8a91019600040c58571024d041e05485bb00b6023c06580010dd61ba40c582d10db20b341f2810715222f9c078811f0b7602fc0b28d8e820f000405483e504060ee42dd808f05a2041c0e380bf03de05c40e8856906262a041e48a7c838f0b341688a7b019600041f2820324c6062c36c807d006a235c0938009000e0a3c27e8b6511122a1a083c0a90b76023c3cc83e50196000437586e903161b6411b9365117a1f64083811f80fa00d40938009000e01fc17581c704d1041e16680a90b76023c16880bf1286363c1b680ed08d502a616889330152041c91488a31925041e054810701960b442b88a908153041c00082d1023e1da454882cd280a02a208fc3e503160004093810705a20b34a02811f0ed22a44054cbe718ae2c0c0548c5c824f00d401d8e60823f041c0c582d1023e36bc09380e707b237e45fd41278002047c16884a50162049c11581e527b1049e76685331c91047e16895210f6a3c5208ec5371fc9041e09380cb0316041c1d683e5000e1d4c8279108820f077c01a40cb80020b4453682cd170e2e7406580a915b5032e0478aed173102a611980f103161b64ad588b7117a20c43ec811f1b2e135c01b80bf00762834828897f1b6a041a02dc08f00be0b3434f805b1a8e05c411880a913d600041eb8379040502a6168808f03161b645c78bdd184a5d7c54180010f3a0a9c078861b1b1e22f405f87d9006a00ec08f80071b6a402a047c0a900b60774000805f0196308410189ea80b70fac16683e503160b4436c8b7f1ade1da402f89eb0e721cdc1538c0d011e2f746498bd51d020a640008ecf1cc23a94021805a815329e413683eb07ca062c16880a920a245ec895808f062e48f476781f30af902a600083eb059a0f940c582d1023a023c0988a91160601ec730803b094e02a2098c08f00020f940c5813100761d54816413185a200040c5827501f20dbc9a0813084eb07ac3aa8dac811f0b440478034823b04749b18c5684db077462b80010196442c3aa90e70407062c80f803b1c5a2b12065c1dd173231541be8afc812f000429b856c810709d4805404780e60dba01dc083008e062c36c807d013a00ec24e897f0a6e4d5c34b8daf05523e2a041c047006a062c16680970a6e0384add8082812f011c36c807d173a025c04ec5371fcd025e3319569101e481c24e87070c55011e04e8401013a10aca3b805f008e198c03e803b006a062c16886d9012e098c101852b0a42203c90380cb065609b490794c9122a)) (q (ReplayFast.packedGroup 6 0x2ea4598909680ef009408889f70121010601289f7008101be16880250fca184c01b81110d1628044a6842b0b0a111483a8e7900de352c24780772e1234b429381a901fa219442e853d0fa2223c65584f702e6071413d852128a64ae4761407785a21a2c3f292890b0a25341208123145601dc0f781e9004101de12082d10fca25343458585024628ac1b7907e80df01bc066836f00ed0336168802504ba047c2fd4043819a010c72c818f02d103360218e59064e33f2017c00d0cca099c22d802e80873a8437b8ea11d4a3ab424780ed0a6e0adc0218e87060e4d5c2958521139e033475440439d423a94756848f01a23a3c29b82b71c52198c021885b10ca217c44b87d1240e061c73e8a5f0222064a079c6ff2925010e7508ea51d5a38a4331804319662d444e78ea90a422ae475340ed9d4214dc15b804b03d61484a418ea681a304dc750831128e614ac29885210a6e273c7548eab1d4e019c15b40cd80ce3a9a05bc2bb05060e0c1f583ed050219dc05b409f8e461d0202fc7a105a21a7c166805f013e0f944f5890f19262bd45418b8f17ba303460f823307c603c40d280cd07062ff40b6829310421c5a066cc250e1a2faa04fcd47099e077416883d713d62ec2041c2d1013e033404180e70bda1644168809f0106039c3d085e71582385c3748971210503364f5808305a2027c07385e70bda2b0407c8681124a033422280d1130e16a2068c58b0f4224cc9fa817d17e233d44b88cfb1615033604f8925168227aa063c9251be9027e37480830be60b44a3e87a103de48e44b8808303d607bc4f585bd2105020e3b4808305a2443407340838ed20f9404f92290ed2140c3d0893b0012020c56f838c813f24cc4519228802b005400e8ac102ee0f6a041c4a5162212ba018c08701a2009401b811105f203cc07d803120ea020c5068e5b1c4a057c0e6809f1ca6078472f4083806e00940418e791c6a440c75d4083806e009446a80c71026218c93e80251ce20a2c066403181f6021c0188291019900c60688087004a00c473c80cc806303ec06880311de60a3c0418ef8806303ec068808701da00c4080828f0199040601b8497022219643aa81c72d823fec0f08ff281f7034404380ed01e6009401b811105f203ec083803102021f2c81386590eaa071cb60901d03c24012080c1012d92125c9ab906a820f395c5f093571d2104068388e7904b503ee7138ef51dfe5b2478f40f3804a180c01b82d108564a2426a40ed810e03440128ba1019b4a241688037004a180cae54087813a021c6ee409d804a180a043c087064200941c180d12d5200dc168809d09a2172c108894d17020634392409d813a021c19082b7004a5aa499b81f702e20b4412e803702a611f2043c383010e0cd204ec383019a021e190814f004a5aa499b81f702e20b440b78369006e00a4500823f059613d45da9269025e0ebc076808724d6157c12e84731e822bdc61984b517fd021e168816f006e11f40439625045a12d404e819f182d033601296a9266e07dc0b8838301a200dc16882f9066a10bc34582cb07da10ac0668df30c6a4d5c14d808a819b009411f812f01da49a4b5482d114022ed401484f505aa05c40b78369006e1b7436d80cd037e06f43aa80f308ee03ec3b1872f0202041c2548f4117fd041e0c08d548203157c11340fb981631743ad8b0281e74ce44878c19181631745818be701f63102066c025047e04bc076926905a205bc01b81110eaa033465584772672094c4878c1908fa021c62e819f045a1d6a066c6590eaa460c10780cd051a20ec7aa96c11db503367b68a631dba21f47bb40c18abe0b440b780372b962e64ac484ed129e2e3a04ec3e10a89025e7fa84c32031020e01b8111113501ae9098025059608fc01b82d12d524cdc09783e907ca53fc0b4832307aa01ac041835f012e097404e8f41140232aa04ec02505a20974707409787ca0484b8e80968083010487c4097804a0b4412e81c0810731146c0872117a101ae012823f025e03f4934808300d5021e60284db1801020e2d182d10d9501ae012823f24d2015e2e58036808300940888e9f159a41c201bc041001a000402b8041004a3984828803700d628341658ddd07ca020c215897b205901ae02b800100d60c7a041c6950d2e020a035c0470081015e02080250002015c23c806b0256021c24c8933013a007c04b8339023a02c4093856a812f106402b808700820094035812b0cc2044404b87fb01621ac40fa88750d35025e04e8057000201ac23c82d101d2012c04b409d8082015c0438001093201ac23c82d100e6034c08e8097812e07b409c408780ae01ac0008041010e01cc04e40878082009402b806b025611e43308257003e0b2c6ee83e5268210ac8958317020d01ae23c802505a249045008cab1e01015e000841900d6021c02086610086100c43287d102220b4402b8a5f004a095c06696b526ae06ec17c897318da488c0c394c7018101ae02086610002010c20c840310ca205403597810ad501ae00084190cc2010c2018865102a01ac131408787ca0102035c04107ca0e8202ac04b084230240b04041800203cc04380410202129c03580550862091c8af410181a2021a02ac0870ce60194020800100aa198c0b580f303be04440c5880d00a626241b7406bab760404142812b0096) (q (ReplayFast.packedGroup 6 0x441f6801d0b1601aa00ec031003901ae02880030022070c03986c715ca28b4008804108f2000c11c8123004a01cc0148037066a11340a48d7d082e172a028c01f0052000c11c8011280a08442f2805103b6048c44a8955070a0be400881c320ea0b2c014800301a60364112812300e608e428f893101210146020847900e9010600180412e56000c0208025280a377493585e500a25c2422284bc80a301046ee8003280a17941088af7262606ec1688c331852025461a8c2d18561af43cb8206808337740018011004a014406e933700820f9449091c903fe04f4a6b80578b160512020c00300220f94020405195ee004401b82cb036224e40188077185630cc5ef8c2f0c8e2ffc386838307fd00c60018239004a119c934401d8006034c06c823905a21ffc2d88051003a1e3420d8f2f035a13e49fa402f8b5636da001c01107ca004401780570386036c165823f00060b44500806b094600c4add93411c124abc5b680ff00f20e0c1a796ff07da24a44898a2c806300bc16582d11402544c00881c31bba00c4001836900de0e140b180870b1601b2043ce55088a3fe2037c02f00d60b2c1688a012a262534017800320ca048c11f801105620fe2035c02f00ae0b2c1688a012a26253400881c301b608fc3b4806b024601bc68583f91a2e0232037c76920f501ae00882cb0ed24abc1c1907a80af01bc043801100ae00bc01282cb2cce4d041f281c300de01ac01882d127422534500802f2cca004411f810307ca0b44001802f03860b2c567816f1bba00dc04b92352672304c1fc84e70779025e21580372d0a1114846824b15ca2de202bc00300ad021e00185fe80df00443d283e5121e00441f28769000617da035c00320de00441f285bb0ed100c601b800300ee00c4008806b07ca2e7c017819b02321da2035c155002100c6018802f00220f940e1800306d2030456d8171096e2e241c18b8b05662e72018c003173100be00f802f004a000c01b82d1047e49a40b780fb0e1a10e45fa402f80d6004200fc3e50021000e001895b004a007cb848d2d01fe37ec7f1888d00220b446ee934100de0f9401784890062058c392401f9bba009400193590482007c0918ced12b622341688a01088a12f4101808705965bfa043c88d088a004404383e52931021e4ad8123048222342c289550022070c83a8fe30f46289c3048090800700441f280870022377410894050386129c83d801105960cd4001850d011b00943928a78810f00441f2800d006241ea03ac0251a5a03f4b8482d114021412037c61f0b0a3b12035c005010d0146069802508521ffa020c025026205740ce401180d6010401b8011012e05c4028812b024601d4037847c80eb01440128df51bba10ac008808d08f2048c05f809702e2111404e855f00825a14b5684a301aa01d41dc8b2e80eb04b4066830c80a3009499b82d1140227e40088ddd085608fc16580751c120142046c025008200dc2e581031e02025c0b8804105a205bc0128df51bba111401b85cb27c60234b428011016203a402581530241025e1688a01004a37d46ee8445008200dc04b85cb09821cfc3c284bd2e92249c83d40978472009406e953511e6030a03bcb99040a2e42008c2d1008205bc01b801101aa0402008c025059608fc168804102de377401b80770ce64d049578e0900ca004400d933703b2567c04b8101ab9611f41be80fb987e136c62a4077847e0b44020816f004a37d46ee8445006e01dc1bc96f3066e09542fd82e502f203ec1fe84e71c1a2e6207dc8f30cd200b203bc09d004a03ec97c8e652a3a01da07dc0251bea010419285c50bf501ae168806b011103b6076828f05223d4a076ce0b1c6d03560128df505a20fbc34587850e0903460258146813b16ec0208037013a172c25784a501aa0374162906e819b0be40a8951d024102760128df51bba111408184c10b7654dc020802520de25bc6b28d74812f00946fa84452d5a4f8c2608ceb0f1e1e141f7839d06c501de020803705a212bc04e81fc80df054c6768120804f0f2c8cb802680a3014401281111c4e3c7c77a96b71dfd015618d901880a3009408890752e3a01dc04b8d25039a352a020c04100d64a22020c041048200940288dfb266e3822028cddd0246014412088f3004a37d47df805501ba4d642c2804125120b2c1298e1d07ba215c4aa839d05fa2fe44e58e111489015606d804104a2090419b833b029200b44ce8253037101460208241004a4a24a0282cb03de08aa020c0cd004a0154b5483650f064c641af82550082090494485a106f20b9402889aa80ab03340378241008210ac091907501da0344091850100a903b6aea8a2b0a1a192c31e865306c10346012811117525b8c7bd83112d9501be066926b2baa1632020c0cd0082009407d96a9044657542c680d0808301bc0668241008203b40918add2baa2e446668da3094e2ef44e540ed80820334aea824111e6036c06e88a90f064c642f0812301d90106215806f2e3a41d404b804081f757541b2858d04b1025e01b802509022f344138096819b0094066970900de00dc16884d126b229e2066c5fb019a048c06840cd819a03746ee82410b0a048c67680ed0bc2285a076cced12aa272a068c24108d20ac448140cd80de0b445008b91199a368ca2c84a71395024601b80250222) (ReplayFast.packedGroup 6 0x81473d803d05d6010c907828911b1081601e865b04363b4c0dd82f902ae0cb2064ce91007a196c86f8e7b0d2e086c4bf81bb0856032421b4203893a01f2014c59108e9007e275870d003d007601484e309ca1c3400e420182de306c278801083ff4d8c34541fd86d201b20b9ca492bde1ddc6f2405180de01ac2bd815303fa0e0c09e805100be05cc0b741fd80d61c3403c41f3818201f20f8c0c10c2e01f20c2c18523d9079e941861a83ab0f2c19841b18f9a24aa0d4c5e5079d068e3c7867a832f0efc16e4195845a06520b9c375096905b600c86a682c3288404a41379e9618fa030c4df08a100fe1b48061007e04da0a6c2c306b5051e0d88c32828b111c9f1413fab5622ec42185810f3a0dd40b68cf30b06388209dc139000104ce44e8278822304442258009088a1a0433f8651144a1c8c09941118d0219fc0538df510fe041c224805b0dd61ba49e781a3059e04441b581bd20ed04466fa81dd001603dc2e5805b0a2a55ac0ee800b0b4612a44d286a7089e07840b88003028e044457e8c4b180a30ec0d088af2669044626e803a814f05843d483eb059a1b241f2813b10fe49ac02f86810cfe029c09f8111029904fe4c7813f0bfe52b42fa81f10032543c06d844d08262a94a55886d18fa0d740a241618276029c09f86c902761a046fa844919fe1bac08380a702c22a9484141618ef2068c5ed413b802a1c02053c6eb0d92022c4c781610d921a0433f808b131e029c6fa813b13d650ec226841302e6011c93586c714122ddc516815d25a23d920b9c6c90116263c0538df5008e113420986810cfe04ec4f5943b07d649ac3638a0916ee28b41c18f6507ee05ca0b0c3e5014e37d20a6c3e50d9200340b0801524d605320b0c9df059d053636987e1167e24a422c8a2c82231b241f280152efe484c4c781bf24d6543c22684130222051619a814482231b24bbf81bf002a263ca87844d0826347a059c2bd016627740a640158d0219fc045801501d204442c583e50a860cd4b4b813380321be2088c0e9002a022c2c2850d07ca0cd2085d24128d22432074c05f20f5005604580150265014e0fe81e7092e3aea00ac89d01165b8c374808b02160f9419a8005088a1bac59f82cf07060b341f581110b0a014c1b386a101d2036c230801481d3221c9f290650041014e045844502160f943758005167e0e0c16683eb022216140f9833505f21a0433f842b113a002c20a8015110e195470a854b074e03a4029872520ea2b54510880c82230b3c19a86810cfe2e046c284330caa10540d483f882171ba400286810cfe022c1c1805f0f520f9459f8441059e042c2c581110bfe0082088c4a9095e119456b410ba80a16145c08d8509520442045c89d0f520b34045800903ba4d042c5840928ca0584a99408b8216011c04584af00be3d92085c0472a0202048e48369059a1ea402f86810cfe10ac44e814f0abe022c374813b03aa010c632810b032e1fb441181ff17f62f9c5cf83830526302a0ffc7551cce36e475d41d580be042c09e807b14f105de383806a82b32bdc2c3801081032e0c0408177011607542c882cd00be0da40a7855f1eca12a49c985e1089e058c0b8838302b229e409e88a7045e43fc3838c0b16062f9c137856e83ab002c257940503c905de023808082c319cc19291fd242e570c52781d5081105663f4819702172c04062c7071605022e37486eb0016243423c805f018a540483d815905421e1c100810b02ba056c0b085cb03fe022a085c90d08f2543404585fe818b243423c971d03ba23242ff408b840222749208479011611cc325975f0b0a0a52045d43b141a13241c6810b011605dc0b8813d14f2031414681e68403151c20f41ff921a187c0ac82a12482006c01180b52a1a39a4633841d13f5056623c890d24821e2c6408c43016a54340ac84c883fb079c248923283ef28fc52141ed8f2216b41e94127824e0792014c4e509c600a2001c00310710056001801483cb000c5ae41e1800639720efc003103d0766001857c82eb000c0ba41cd80060bea0e5c0031935071e0018d4c838b000c1d941c180063c520dfc003099506f600184828363000c0e541a98006582a0c9c0030325068e49986fa833b000c100418f800620620c6c0030bc5024e0018092831724cc25f4181800612320bcc003065105de4998d6680b3000c02c41739266259a0b5c0030cd905a600189ae82c324cc450415f8006435a0aac00310ed051e0018a56827b000c6f54137800629ba098c00307f504be0018804825724cc80a412980062a4a093c00309c1048e0018ac0823f000c55b41198006126a007c003001d03e600180f8822324cc568410f80062a62083c0031b75040e0018d208203000c8ca40ff800612e207ec00313d903ee001957c81d3000c4ba40e7800629a206ec00314e90066499801881b7000ca3e40d98006568a06ac00327c1034e001860e819b24cc2d840c18006039a04ec00305a5025e001810e805b24cc0164095800629b2048c00314e102360018a60810f000c5484079800629f203ac003151501be0018a5480d7000c5474051800629fa020c003150d00de0018aac8063000c541402980062a6a012c0031511007e0018aaa803b000c5694011950a000e6ee801f00a2010423c8003006e0094008873f0b950046165802900a2)))) (q (q (ReplayFast.packedGroup 6 0x1f2018c0bd01de13ac018404981e2012201ac071089600d2079c0010a5a4d5c12440f180ba12ba067c4a3280902d6000902d1ffa4144820807d0806216c42f8867102e033c0e894ee816302f4580869315f9008e11d83d90f4a249ca979499033633041568b15131e004c01180b1016a233c0958767082611544b640a5814a36ba073c59d28d22ef43259522804b02f401284df187102369f18018811717cc0734037811600da033c0d3169613cc04640098012019a00ec009003903be004820081d3002412740e78012077a044c00901110396004817481ab00240e6404980120122069c009173502f6004816e8177002486140a980120672053c0090319027600485c6812f00242aa408f801221ea045c00902a9020e004813081030024094405f8012043a02dc0091299015e00480e6809f0024500403f8012035201bc009225900ce00492d48053002434540198012027200ac17107760f0460b869f18b9003e08a9642801b17042fc8900801703c4077829c801300340048029002a03a4166805f0f5219fc340800b014e003c25484af18fa26a4374801902da169445586d307d60f9419a80d30812330a014c00d0012017c005800f03ba0444257858b143206f4841400b801a002400780a7095212bc2f48029002a00cc226823b059a013c0058385129225a44aa94652105002e0148009014e00cc0068015089a003c25482cd009e08ec3d484af0bd24e4c00583830dd236340018517022e1562019c00d001e00242578b4f005200cc1f283ed0dd208ec4a58b2900da00fa014c009001a016c6fa800f1932044469440098052002401b805f059a000c5c1857300ae28440b28237001613bc57a8bfd2bb23092004c3830011015e01b81c7001500260048029806e00a2004c3e501062b7c3e68009010619c4006800f095204d437586e90362020401b83eb05e6323c02b4083810600dc04087cd03920fc2041c05f0f9a020401b81c90ace309c5c181248103020401b9477070a1b3c0e24081870a1f344f38008806f003401b93c70f9a0774166926b0b1a0f9427e808101065a5c5c180fe81070cd46478384806f003401b800b2c0a020c09e4037801a58140ee82cd18de0e0c294808b163e00dc6528c6101ca3212045c7071849020e26c8c3f0e0e310202ac2d9090e423a020cf051e121214781400d8082029c3e6800d00122b7c1c68040801b002c02080a70f9a003c02f800d170601541f2926b0116014c60d801115ee30d461983190f2a16243e48bec80ab0794093803109d23082020c00b0082015460d803109a6307202ac00b0b96015400a926a808731940214035923200d2007c00f0f9a003c041805b1249020e1f2800f242600fc05386eb0dd2484c007862f008a0b341f5892500b2057c0df81ab00db2cfc1fc403f8016112c22480a701ea00fc225926a807301b40b0400f812e003c0548015059a19fc340921301060f9404780bb070611347e790830cf200e205dc385198a369c0c586f8811f484c0474097808e02a2047c36900da348c70e400f8176022c054800b242602f437486eb01e6023c1f58609012e003c1c1818f272601045f5400f812e02a405d80bd01160e1419a8d05001d025e04786e90176022c37580a9017a484c1f582cd063a03cca3b8083024603e4a609341012e0e1419a894507d61bac374808b001636343928b310a5103fe04596e2812f0e0c1798594811f03cc10c80ff03fe02ac11182cd012e023c0b440f381e603fe2c880ba81e72e0c07993c7017a02ec045808320f60cd4b4b96e281e702f405480bb011604641669341001e0cd42ca8384801f1bac05480bb059a0c7406d80c10dd202f404580f3267206ac3a29697001e2e0c0fa400f801e5b8a079c88707062262064c1f7059102ee00580bd2ebe0b3405492130db21ba4a8980ff2efe06fc0f68137019256c448a8cdf01e60c5c05d4137817a49ac0418c27170615cc09240ff801649ac07f40fb865615e2079c9150eaa0326021843f0876447205ec3e5015102ee34b842c815302ec90987a903ba5d246fb823b03d202f401688b30fae02a417e81d8817b37dc3d4974903ba37d43ee87d70b1502ee07c82cd26820022047d39301f10106b068011099a010202ac1dd011d013e05a81ca806b013c0168001006a0dcc0334035a1f2015485086972032198436c80350dd21bac35788d111b2225c40a88c102420a5c78b92a3243a0e1c17c89b91e39019e04e8179192e039a02ac00100ce0a5c02280fb0296048447d805b00aa0e3cb9580bd20ad019e000967f20d643e478b8067113a03dc05d842b089243b41c7819101ce224487740bb8ae6019e0ee809d00921f349358145143d013eab3802c807b0c6c090402d9d223a7c01685311d3900b65e581671d2e14ac07b80c91c4e00b474a881b00ce3a4a016c03d01923a5c05d90df009e00f45e58143005902ee5f080c91cae14ac5e580f700ce03cc74981371a3500b605d802d177a353c35a41679d222f2c29b85310242521474e40c9853e3a4201ece271cf63a445f085311d3a059c09080c91cae00f41028009040d059e29b8e9081932f2c19381671d0a0c0c021403d9d222f84713803d0db2032473d8205040f0abc04e4205aac249cc44b88d10e1e36da064c2eb0086114c6dc403d97c2389c74880c91cae) (ReplayFast.packedGroup 6 0x2274257890d0106372c0ac8e96810310ac014406998aa08dc035402580421614225844527c6016c0278243280a020404384a90a7a5cac01280e700260414a8691bb00d21c92043c01f01e2490423784730bca5432040c01d14f100961b4801d06f217ec12181b5010204f453c802506fa0312012c0bd160230fc624807b09be3b22010c0210b0a112c00e87ab2512009c00680bd004a03040918171019e06d42858051098e5b8c09d80e309be021c1df8c10804b02f400e8601265a036c28596e30276021c0ac84eb02ed00862c2844b1c5a0f9401283d5004100961dc80bf003a03040918171019e06d428580af280a131c2dd96e3027600940d081cf0fe6229404387fd0e0e3122043c5b3010d03365818131010d032e00280788193080c00040c78d7a54fc8e691c0816707f409a40af845e08b403740ad87ae01e2055c3c900f1028e19990bf00f10286006894a80e70cdc17e807880db04d41f683eb0c1201b403c40618ce618240508098809b018457b402184ca01340f78079004e003417e922d0041017e1608018809b009c1328134804f009c2b58079242654740268141217d0136a8a802786de01cc1ea953302b61e1400c81d3132601cc11d804b02120a5c1148df50b1603340be882b11090036006803906de012c11d8073004e264c0f5858b00320504a6b871f021202bc06686c4807300e48ff804d04ca18e41e482e300be03e4080810301fa0a1c1da80ab0f160b2400c405f807209941e4833505d2070c94482e323fe18f431d804d001a1f14ba4878100321a340d989dd02f6162a01cc00d007200a422580ad047606ac05180b30252049406d81190e8a0064263850b018e0b8c0bf86c5058204ec39280d301ba017a063c07915aa0c5c07140b38146162c00640a3819202b43e281ab005200e40068585016601e41c2892901460bb400c88b1018d02ce00680290b0a032405687c5047600e400c80c72e8e037c06b80cd0d8a02cc0d78108818f006434f800d01b6046406385f4819300e409a40ad8032030405694050946131c0918029036a00342c2850b00724a2400680bd02e2045c0288af909be04ea056c01901f2048c0068039015a04d4063c3eb07da04aa056c0190d3e00a4006844527c602f42e0812f000217e408e4039801a0f2c01c844b019500e61e58171079201e41f28019079a048c1f482fd029a055c09080ed179d003600681ab015a55ac6fa83e5001a06dc0d580392e1a02b410a821d023e040c494800d036e06ac01c970d042a087408f8099866a01e201cc69f001a06ac0568215043a047c081821f0072006404c878b0592031c26487bf05c6182403c40c7801a087c0d58215043a047c07c80ad02061a7c04c878b07560064164926b242e0b8c03c80e50601026600681b7015a00e400c821f035603e4ab58df501921b54aa980c11352129201cc00d035602b4ab583ed1be900360068df5007208ec2124039818e00361f28099021a00e410c8223023e49ac34f9339001902660e180390246051404c80fb2a2e0eba0a2c3e5014601e45868383007203e4091801907d608a40bf814526720ed43c4878b05921efc68641458072048c07c80a300f20e0c1f5822902fe0fb400c833524d61a7c1d48e19057e0a8c2a9855109920824006d6250019028e17c8929070a0d4446f40398146099403c803900e60f2c11d8385021a416c494410d857a0062051c03900320af40ea89dd000a00e405780730796028c06f80cd1a45028e01c823b03aa277403983cb066a036c1c1811902fe38641f684250752154c2268028807301cc1e581c300720e0c7e7403987964f943c081c300321e2c051807304760da403c82f3021a49ac01c80a4826b274408dc33b00f1045e0e183ed07ca045c1f5836f0abe03e409180bf003204ac34f811a82574ce43a381b71c320af4150904b13f608a208dc36902e208b405e85c1023604ac03c838302621e5c09a8b9918aa04de602807b2bb104d605e84f3236a01ec15a4131817a31745cf818318ad04ae05e81510aca065493f8c568237000c09582e300f1045e0608171017e0074935855f036a04c49448369022e107400c80290422501453c8c030946131c09e822d017a01ec0cc87e70fda22943ec811b080e009461b930d188104c600e83c920f504ae043870900d504a60d583cb132608f2030c0bd1602018457e801d01890186037847900c22c0c6b486a90dc1018609483d1025601bc11b861309d6249c5808afb081a01840588af515f21b1c0118e98825701bc09482370f3e13ac57786bf11e22c0c4938afb0b7e079a094c06f09d611e40f841278bce0912092c3cb035101e603c8117803a41ea03ccb8917ea01e405e8bf903062bc2085c733033e0f7c08583470686084c1cb410b8e660f7c361810b10a20d04a034115806a00b2088c02d021f00d43e6410b845e11c207ac3d92a5d03c608580fe81035a5c8fe89551bce142200fc0a717210076b02926b02220074078931302c603d4bb680c1021e161405e801f01010446078931302c603d406081fb0001007607a80f108020074000410f921a490431080ff02162554325849281ff28a42918001092e2d1207ac9cd01e303c41eb8dd081e3581498980c1280a16ecbb6875d0e7a00a4935841d251208442af8dbd017a05c4028861709d6)) (q (ReplayFast.packedGroup 6 0x202c4078897240e003c0409356805f01e4043803c803700041f2801b004e005c04c401b87d60f9400c84790002007401b82f90706020402783350042485c41587bf00364f8c67440218056525412b907526ae098c0178021006620443aa8855078e0f0c0dd83871c7100de015801d07ca006415784790002095c03c831700863c3c146855705760c1c00090d1040a4262019c0010056095c573802f1fe20c0c0104025862e010c146855680174cbc2d1400180b6000403c800b002e53dc34f907a802f0c5c18d82b68003095c0228321003a002c059802b04ae011483a82f90642007401485a71016225c00c844527c6009404082af0016000405b834f006655b401b80390142000c03e861701e500061b48257002e00840428001005e1d542e581e101161da200bc25726ae11e400b85cb05e101160158df5003a002c12b833b000a00640158029004a11143b48037000e0332017c02b1d760a3484340218056401a005c3e500160c94043805480170f9402a83e50016020401780290032095c0108daf088a14dc9ab93e3009e0b84ac1856c804300842228036805f002c00e803907d20f9c00c803d005e01e417582c10586068c1ea81491ffe0a8406083590c1a1fec06c83a5037216bc252402f8056095c6a59267127d002e1f2802f001610ac024803d0056095c9ab80450a620a440258053191a272a024c6630856095c01581ed04be5ad4409886300a616d402440538a6e2872017c257007a007483a802b1b9a202c4078897240e00ba018c03100a5002e005803d862200f2005c00b08e901560158df480a7014c919400b8016095c83a8dcd1016204c407889710c6481c02a805905220a7a02cc25720ea00ac02c8045808a09fa02cc02b04ae07b4040840280ab00ac017c00f005e00c6148971c805f38ac75d84970191003e12b800f0522499c78b90f905d6064c850400f805600b47158ebb0516064c73882eb1cfd002e007800b28e60114486400b8056003c0058e431dce3f4441380008017003c00580310001002e00780bd08f2095c01581ed20ea098440987c707720b5400084a9297a002c01788271e2e518c7948ab91a6500be79a8b35216d002e12b907504c2204442488130f9e202c44b802b005a34647158ebb1cfe1b7436d802f0a3250d4a1c800b0e9a08bca03810b109a0dfc39386b6801f003c12b802b03da41d4130881310c614dc0708ab90091003e02a800f000224340774055801e01140778000801f12bc12b802b03da41d4130881310c6003c2548c8d009304e4b7188f71451003e23c8257005607b416a8001095252f40e385e12d2e2d140248e431dce003c7c240498056012402a81892dc90156106806e809300acb704045a482323407f404180aa0102015c04500560122022c13306e60022015c02b00e21f3408a83e50c5e112c022825700320a5c492822107d600340d381072a1e01640848063035a076c032806d2aa6144a032c02b00e21f3408a892508960a5c11083eb07ca00640d3926b00f2015c14b8257014900ae3e6844b004e027c93580d5026500765ce801d14ed008e00c802524d5007600e802b00ee01945ce801d0102249c0158adb171e008c00c807701a62e445cc8095172e56ac45b888303f2110a032c18103e500ae0158ac700ca00ac56d801d07ae0e0c5ce80671732025c1c1836901a6023c27996510121023e5ce8383027e2e2a033cb4b00ce04fc5a1406582e2019456d802b173a160400e808f01ee1e941eb8127256a2d5c2e482170ba2054c4ae8121032a0014a86864f017e4df4942969f0b6e12aa047cadb173a01942c080d30f3e030c04a83df033e023a032c01d173100ae00e8b9901ea00ac5ce8adb0b021da456d83e500ca05c2015c01d0055030e00e802b0eca2e3205ac38300f1027e224808c80cb01e40a8837b00c9026e1ea8078811f5d1445c87f50ba25abc10581130309019607b80870241017602e84e72b56160445d874f11ea1a4202ec237046a01ba025c4950259011e01b8018801f1984131880f240e204c3e7880b112e00bc28c9435287224440074037a7c6015a002c02908561114027804703d600142f7801908f206ec9f180570186026c0254005808e07ac01b808706420014014844500ba02bc2c58065191e00649f18057056a007c000807d093a48f2023c029015e00a401b805b07da2fa404f950d07d60da402e804717d212a42c5804f088a157c05a80c5043a023423b8ccb011d03162ae82290f1e169451d40b584461574a4c92d1011f015c066808f027a03ac054c07b0161027e0a19485121500de0149289006e0194222858b018a102490b96e927ea027c50c40658ce601940f181d718ce162c0be882a809700043e1807c806f50ec014844500ba00dc054805720da00ac5ce8d4714ed00de04380b502ba012ca1d8d3f0052111400c869f20ca4f8c01b40b5810e50ec69f80a3028200a422284a700321a7c9f1803702d6419201bc029287641d4222842b00ba021c17c89f1006e12a42e58e0f205500de4f888d5089e00dc000906d26ae02d2062d21301a102be012801880eb2bf403a837700f600b2043c019010e00940144087a5be01e4043802907ca0e14222801900b64f8c02b8c6d17aa061c99c8cf4810f4b7c03c8087003200a422293e300ae27ba043d2f9004e) (q (ReplayFast.packedGroup 5 0x24005857518b9002e05e84f3046e000400d8ae516ee05cc00a80210d323172004c007000a00044bc83eb07ca0fb4014800318ae066c34f80091732315405e87f715fa1b1c6bc802b18750026572859716ed001e002800112f20f94014802f0015001600280288007000c0008029001a00244bc800707d60fb405e87f70d8e00ac9e78057080a031c01d8c3a80130024000400d8052000c000802f12f2002e222800c8007000c1f2800580020014004cdf508fe00d2002c55f089602f4000801d08fe01d408884f30151000e3a5800101022092000c00107ca02d400e80cb07da0da4002926b20ea000c00480cd0ed2243c3b1869f0b761cbc00580112c4a003c11980b08023009c02b400f817a1e6c00180b102e604da005c0bd18aa01a401f8b01182e313c05d86e12a6201ec0d2859b238e46d2004d625000f007c3aa801a800b000401480b5003a032c1b4855f113a02bc2228003008e02c403d801680030004011808124d6227400c4001800237d4004887f021e04cc05c840b0021000600080ad0ed20224002811a800300a4222808d008e007405e80cd000202248dd8665242609ac074809b01560fa4009807d013a19bc012877b001617ec0268093014e01740a3400180521114023889d003a001c836800107ce0fa4007805f0bae17ea00cc01d1706309457a837d0059002e0058018805f0be4043402b91260062013cde300310096236801880430be4a7b40018002407a00fc00120b1006e000902e802f0004730401180024132007c2c30031003602389728003000417c800d005600bc6fa4001803a00ac00d8257001a000403980a30382525483a807907ae098c40792071016225c05e83d502e20f240a783b9002e004461a8c0f001e13c403f822f0f2e17740cb819f0732064c98040178036095c006800100e6028c0e0800d005600c2007c02b0036095c006800100e6028c0e0949520ea098c40792071016225c9ab800e801b00741f2800d002e01e400c801b000200a4222833527c60014013890d003d005e17c8087002d00361f28019000200ac12b8081001a013c012800100f20cd40138021006e006c4178ec723c25c3c12b803305ae06a42ce80832c4a108a01bc02b19b60a34020403382e201e40008335004e008400d804d00563b1c028950d00f62372006c3ed07d60f9400c825705820b0c0198027001a0182019c01905860b041f683eb07ca006c000802b04ae1ac4114803305f20c5c021838502b20d5c1568aba806700a401580790706569200dc00104ae006c051801b0002095c019802700e500ce015801b1bea11e412b9495003a00bc17c907504c6) (ReplayFast.packedGroup 1 0x1004600a2000c00300021c340354003817a000400283e512f2016c00484f300061a7c5ea4003800600141b483ed07ca00044bc805b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34289 : (runProg 6 (evenMask 217) (s34289,get4 s34289 0) p34289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h22 h42 h58 h76 h84 h86 h88 h96 h98 h104 h106 h116 h118 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7184,(R u1 Z3 1)⟩,⟨(R u15 Z730 15),Z4586,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u42 Z1723 42),(R (R Z5344 u22 22) u86 86),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2401,(R Z6624 u118 118),Z2401,Z2401⟩⟩,⟨⟨Z161,Z3672,(R (R Z7355 u98 98) u104 104),Z161⟩,⟨(R Z964 u84 84),(R (R Z4787 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z5577,Z1928,Z1928⟩,⟨(R u116 Z2685 116),(R Z6786 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,Z7662,(R u79 Z334 79)⟩,⟨Z1294,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),Z1294,Z1294⟩,⟨Z2109,Z5857,Z2109,Z2109⟩,⟨(R Z2961 u122 122),Z6921,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z567,(R Z4204 u84 84),(R Z7844 u118 118),Z567⟩,⟨Z1418,Z5186,Z1418,Z1418⟩,⟨Z2261,Z6188,Z2261,Z2261⟩,⟨(R u127 Z3248 127),Z7070,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3510,Z7232,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R (R Z5378 u22 22) u86 86),Z1812,Z1812⟩,⟨Z2493,(R Z6695 u118 118),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R Z7424 u98 98),(R u1 Z206 1)⟩,⟨Z1063,Z4845,Z1063,Z1063⟩,⟨Z1946,Z5765,Z1946,Z1946⟩,⟨(R u113 Z2743 113),(R Z6829 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3992,(R (R Z7695 u98 98) u118 118),(R Z379 u24 24)⟩,⟨Z1317,(R Z5023 u76 76),Z1317,Z1317⟩,⟨(R u58 (R u42 Z2144 42) 58),Z5999,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u127 Z3062 127),(R Z6982 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4290 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R Z5212 u84 84),Z1481,Z1481⟩,⟨Z2328,(R Z6287 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3292 127),Z7103,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7258 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4710,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1843 u52 52),(R (R Z5396 u22 22) u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2529 113),Z6737,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z249,Z3763,(R Z7568 u98 98),Z249⟩,⟨(R u88 Z1161 88),Z4889,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2019,Z5793,Z2019,Z2019⟩,⟨(R u63 Z2820 63),(R Z6856 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u76 76),(R Z7744 u98 98),(R u65 Z440 65)⟩,⟨Z1344,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1344,Z1344⟩,⟨Z2217,(R Z6075 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z7014 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4356,Z688,Z688⟩,⟨Z1519,(R Z5282 u84 84),Z1519,Z1519⟩,⟨Z2351,Z6512,Z2351,Z2351⟩,⟨Z3351,Z7124,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R Z7300 u104 104),(R u65 Z117 65)⟩,⟨Z888,(R Z4751 u84 84),Z888,Z888⟩,⟨Z1900,Z5472,Z1900,Z1900⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6757 u104 104),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R Z294 u86 86),Z3829,(R Z7612 u104 104),(R Z294 u86 86)⟩,⟨Z1260,(R (R Z4927 u76 76) u84 84),Z1260,Z1260⟩,⟨Z2041,Z5824,Z2041,Z2041⟩,⟨(R (R Z2882 u24 24) u52 52),Z6888,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4126 u22 22) u86 86),(R (R Z7780 u104 104) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1389 u95 95),(R (R Z5084 u22 22) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u42 Z2243 42),(R Z6132 u98 98),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3224 u118 118) u122 122),Z7045,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z709,Z4456,Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5319 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2376,(R (R Z6563 u98 98) u118 118),Z2376,Z2376⟩,⟨Z3417,(R Z7152 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R Z7192 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),Z4602,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1786,Z1786⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6636 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z165,Z3686,(R Z7363 u104 104),Z165⟩,⟨Z969,(R (R Z4794 u22 22) u86 86),Z969,Z969⟩,⟨Z1932,Z5628,Z1932,Z1932⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6808 u98 98),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7669 u104 104),(R u79 Z343 79)⟩,⟨(R u58 Z1298 58),(R Z4974 u76 76),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R Z2130 u106 106),(R Z5864 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 Z2978 58),(R Z6930 u118 118),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨Z579,(R Z4252 u84 84),Z579,Z579⟩,⟨Z1452,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1452,Z1452⟩,⟨(R (R Z2290 u76 76) u106 106),Z6203,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3253 127),Z7074,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7238 u98 98),(R u65 Z31 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4648,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1817,(R (R Z5382 u22 22) u86 86),Z1817,Z1817⟩,⟨(R Z2505 u104 104),Z6720,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R Z7437 u104 104),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4865,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5775,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2767,Z6834,Z2767,Z2767⟩⟩,⟨⟨(R u88 Z391 88),Z4020,(R Z7714 u104 104),(R u88 Z391 88)⟩,⟨Z1325,(R Z5032 u76 76),Z1325,Z1325⟩,⟨(R u58 (R u42 Z2148 42) 58),Z6008,(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨(R u58 Z3084 58),(R Z6992 u98 98),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4300 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R Z5234 u84 84),Z1491,Z1491⟩,⟨Z2338,(R Z6343 u118 118),Z2338,Z2338⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7109,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R Z7270 u118 118),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4718,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1854 116),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2533 113),(R Z6741 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z269,Z3769,(R Z7578 u98 98),Z269⟩,⟨(R Z1181 u95 95),Z4894,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2028 u104 104),Z5803,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6863 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4084 u76 76),(R (R Z7750 u98 98) u104 104),(R u65 Z449 65)⟩,⟨Z1355,(R Z5065 u84 84),Z1355,Z1355⟩,⟨Z2224,(R Z6095 u118 118),Z2224,Z2224⟩,⟨Z3175,(R (R Z7020 u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z692,Z4376,Z692,Z692⟩,⟨(R u96 Z1527 96),(R Z5289 u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u42 Z2355 42),(R Z6537 u98 98),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3359,(R (R Z7130 u98 98) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7332,(R u65 Z128 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4764,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1911,Z5543,Z1911,Z1911⟩,⟨(R u49 Z2608 49),Z6764,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3842,Z7638,(R Z298 u86 86)⟩,⟨Z1267,(R (R Z4934 u76 76) u84 84),Z1267,Z1267⟩,⟨Z2045,(R Z5830 u124 124),Z2045,Z2045⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6893,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4152,(R (R Z7801 u104 104) u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨Z2248,Z6140,Z2248,Z2248⟩,⟨(R (R Z3228 u118 118) u122 122),Z7049,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z714,Z4484,Z714,Z714⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5327 u22 22) u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2383,Z6579,Z2383,Z2383⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7217 u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z739 15),Z4610,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,(R (R Z5355 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6655,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3691,(R Z7377 u104 104),(R Z189 u76 76)⟩,⟨Z984,(R (R Z4798 u22 22) u86 86),Z984,Z984⟩,⟨Z1937,Z5679,Z1937,Z1937⟩,⟨(R u49 Z2701 49),(R Z6819 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z353,Z3885,(R Z7680 u118 118),Z353⟩,⟨(R u58 Z1303 58),(R Z4983 u76 76),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2135,(R Z5872 u124 124),Z2135,Z2135⟩,⟨(R u58 Z2987 58),(R Z6961 u98 98),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z585,(R (R Z4259 u22 22) u86 86),Z585,Z585⟩,⟨Z1456,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1456,Z1456⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6212,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3260 127),Z7095,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z7244,(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4684,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1822,(R (R Z5387 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u49 Z2515 49),Z6726,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,(R Z7447 u98 98),(R u65 Z227 65)⟩,⟨Z1141,Z4872,Z1141,Z1141⟩,⟨Z1977,(R Z5781 u124 124),Z1977,Z1977⟩,⟨(R Z2777 u22 22),(R Z6840 u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z406,Z4036,(R (R Z7734 u98 98) u104 104),Z406⟩,⟨Z1335,(R (R Z5045 u76 76) u124 124),Z1335,Z1335⟩,⟨(R u58 (R u42 Z2153 42) 58),(R Z6023 u118 118),(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R u63 Z3127 63),(R Z6996 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1495 u95 95),(R Z5248 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,⟨Z3320,Z7113,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3596,(R (R Z7276 u104 104) u118 118),(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R (R Z5411 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2537 113),(R Z6746 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3810,(R Z7586 u118 118),(R Z273 u22 22)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4900,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2033,(R Z5809 u124 124),Z2033,Z2033⟩,⟨(R u127 Z2849 127),Z6869,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,(R Z4098 u76 76),(R (R Z7757 u98 98) u118 118),Z471⟩,⟨Z1370,(R (R Z5074 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2231,Z6108,Z2231,Z2231⟩,⟨(R u58 Z3190 58),(R Z7032 u118 118),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z697,Z4406,Z697,Z697⟩,⟨Z1533,(R Z5306 u84 84),Z1533,Z1533⟩,⟨(R u42 Z2361 42),(R (R Z6543 u98 98) u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3380,(R (R Z7135 u98 98) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7341 u118 118),Z141⟩,⟨Z923,(R Z4771 u84 84),Z923,Z923⟩,⟨Z1919,Z5551,Z1919,Z1919⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6769 u98 98),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R (R Z7645 u98 98) u104 104),(R u15 Z308 15)⟩,⟨Z1283,(R (R (R Z4938 u22 22) u76 76) u86 86),Z1283,Z1283⟩,⟨Z2049,Z5834,Z2049,Z2049⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6899 u118 118),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u15 Z525 15),Z4172,(R Z7818 u104 104),(R u15 Z525 15)⟩,⟨Z1402,(R Z5155 u124 124),Z1402,Z1402⟩,⟨Z2252,Z6148,Z2252,Z2252⟩,⟨(R u63 Z3234 63),Z7056,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,Z4500,Z718,Z718⟩,⟨Z1659,(R (R Z5334 u22 22) u86 86),Z1659,Z1659⟩,⟨Z2390,(R Z6595 u118 118),Z2390,Z2390⟩,⟨Z3439,(R Z7165 u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7228 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4620,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R (R Z5362 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2477,(R Z6667 u118 118),Z2477,Z2477⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3706,Z7412,(R (R Z193 u76 76) u84 84)⟩,⟨Z1038,Z4822,Z1038,Z1038⟩,⟨Z1941,Z5757,Z1941,Z1941⟩,⟨(R u49 Z2717 49),Z6823,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3976 u76 76),(R (R Z7690 u98 98) u104 104),(R Z374 u24 24)⟩,⟨(R u58 Z1307 58),(R Z5015 u76 76),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R u42 Z2140 42),(R Z5989 u98 98),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3037 63),(R Z6975 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z590,(R (R Z4276 u22 22) u86 86),Z590,Z590⟩,⟨Z1471,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1471,Z1471⟩,⟨Z2318,(R Z6227 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3267 63),Z7099,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R Z7251 u98 98),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4696,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1829,(R (R Z5392 u22 22) u86 86),Z1829,Z1829⟩,⟨(R u113 Z2525 113),Z6732,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3759,(R Z7468 u104 104),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z4879,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2001,Z5785,Z2001,Z2001⟩,⟨(R u63 Z2808 63),(R Z6844 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4052 u76 76),(R (R Z7739 u98 98) u118 118),(R u1 Z423 1)⟩,⟨(R Z1339 u122 122),(R Z5051 u76 76),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,(R Z6063 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z7009 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,Z4340,Z669,Z669⟩,⟨Z1500,(R (R Z5275 u84 84) u124 124),Z1500,Z1500⟩,⟨Z2347,Z6476,Z2347,Z2347⟩,⟨Z3326,Z7119,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z7285 u118 118),(R u1 Z101 1)⟩,⟨Z879,(R Z4742 u76 76),Z879,Z879⟩,⟨Z1893,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1893,Z1893⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6753,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨Z284,Z3817,(R Z7592 u98 98),Z284⟩,⟨Z1242,(R Z4911 u76 76),Z1242,Z1242⟩,⟨Z2037,Z5813,Z2037,Z2037⟩,⟨Z2859,(R Z6879 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z480,(R Z4108 u76 76),Z7770,Z480⟩,⟨Z1381,(R (R Z5079 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨Z3197,Z7041,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4436,Z705,Z705⟩,⟨(R u96 Z1542 96),(R (R Z5310 u84 84) u124 124),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u42 Z2365 42),(R Z6551 u98 98),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3395,(R Z7145 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z156,Z3665,Z7348,Z156⟩,⟨Z940,(R Z4781 u84 84),Z940,Z940⟩,⟨Z1924,Z5562,Z1924,Z1924⟩,⟨(R u113 Z2634 113),(R Z6777 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3862,(R (R Z7650 u98 98) u118 118),(R u15 Z318 15)⟩,⟨Z1288,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1288,Z1288⟩,⟨Z2053,Z5853,Z2053,Z2053⟩,⟨(R u113 Z2953 113),(R Z6907 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4184 u124 124),(R (R Z7825 u104 104) u118 118),(R u79 Z555 79)⟩,⟨Z1409,Z5169,Z1409,Z1409⟩,⟨(R u42 Z2256 42),Z6156,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3242 63),(R Z7061 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z722,Z4574,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5338 u22 22) u86 86) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2397 u106 106),Z6611,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3455,(R Z7178 u98 98),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R Z7186 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4588,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1735,(R (R Z5346 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z162,Z3680,(R Z7356 u98 98),Z162⟩,⟨(R Z965 u84 84),(R (R Z4789 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1929,Z5581,Z1929,Z1929⟩,⟨(R (R u116 Z2694 116) u124 124),Z6788,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R Z7665 u118 118),(R u79 Z335 79)⟩,⟨(R u58 Z1295 58),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2121,(R Z5858 u124 124),Z2121,Z2121⟩,⟨(R u58 Z2966 58),(R Z6922 u98 98),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z569,(R Z4208 u84 84),Z569,Z569⟩,⟨(R u96 Z1421 96),Z5187,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2262,(R Z6195 u98 98),Z2262,Z2262⟩,⟨(R u127 Z3249 127),Z7071,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,Z7233,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4640,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,(R (R Z5379 u22 22) u86 86),Z1813,Z1813⟩,⟨(R Z2502 u104 104),Z6713,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,(R Z7427 u104 104),(R u1 Z207 1)⟩,⟨Z1064,Z4859,Z1064,Z1064⟩,⟨Z1959,(R Z5766 u124 124),Z1959,Z1959⟩,⟨(R u113 Z2744 113),Z6830,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3996,(R Z7698 u104 104),(R u88 Z382 88)⟩,⟨Z1319,(R Z5025 u76 76),Z1319,Z1319⟩,⟨(R u42 Z2145 42),(R Z6003 u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3063 127),(R Z6985 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4294 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,(R Z5222 u84 84),Z1482,Z1482⟩,⟨Z2329,(R Z6311 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3293 127),(R Z7105 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7260,(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4712,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1844 u52 52),(R (R Z5403 u22 22) u86 86),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2530 113),(R Z6738 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z258,Z3764,(R Z7571 u104 104),Z258⟩,⟨(R u88 Z1162 88),Z4890,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),(R Z5794 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2826 63),Z6857,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4068 u76 76),(R (R Z7746 u98 98) u118 118),(R u65 Z441 65)⟩,⟨Z1345,(R Z5060 u84 84),Z1345,Z1345⟩,⟨Z2218,Z6079,Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z7016 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4360,Z689,Z689⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5283 u84 84) u124 124),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2352,Z6516,Z2352,Z2352⟩,⟨Z3352,(R Z7126 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z7321,(R u65 Z118 65)⟩,⟨(R Z889 u22 22),(R (R Z4752 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1901,Z5499,Z1901,Z1901⟩,⟨(R u49 Z2551 49),Z6759,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z295,Z3830,(R Z7613 u104 104),Z295⟩,⟨Z1262,(R (R Z4928 u76 76) u84 84),Z1262,Z1262⟩,⟨Z2042,(R Z5826 u124 124),Z2042,Z2042⟩,⟨(R Z2883 u24 24),Z6889,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4132,(R Z7797 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1390 u95 95),(R (R Z5085 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u42 Z2245 42),Z6135,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7046 u104 104),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z710,Z4460,Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5323 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2377,(R (R Z6564 u98 98) u118 118),Z2377,Z2377⟩,⟨Z3418,(R Z7153 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z7195 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z735 15),Z4604,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,(R (R Z5351 u22 22) u86 86),Z1787,Z1787⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6639 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z174,Z3688,(R Z7370 u104 104),Z174⟩,⟨Z972,(R (R Z4795 u22 22) u86 86),Z972,Z972⟩,⟨Z1934,Z5643,Z1934,Z1934⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6811 u104 104),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R (R Z7671 u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1299,(R Z4975 u76 76),Z1299,Z1299⟩,⟨(R Z2131 u106 106),Z5865,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 (R u42 Z2979 42) 58),(R Z6936 u98 98),(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩⟩,⟨⟨Z580,(R (R Z4254 u22 22) u86 86),Z580,Z580⟩,⟨Z1453,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1453,Z1453⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6205 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3254 127),(R Z7075 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z7240,(R u65 Z32 65)⟩,⟨Z758,Z4676,Z758,Z758⟩,⟨Z1818,(R (R Z5384 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u49 Z2510 49),(R Z6721 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R Z7444 u98 98),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z4866 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5777 u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2774,Z6835,Z2774,Z2774⟩⟩,⟨⟨(R u88 Z393 88),Z4028,(R (R Z7716 u104 104) u118 118),(R u88 Z393 88)⟩,⟨Z1326,(R Z5033 u76 76),Z1326,Z1326⟩,⟨(R u58 (R u42 Z2150 42) 58),Z6011,(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨(R u58 Z3087 58),(R Z6993 u98 98),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4302 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,(R Z5237 u84 84),Z1492,Z1492⟩,⟨Z2339,(R Z6411 u98 98),Z2339,Z2339⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7110,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7272 u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 Z1864 116),(R (R Z5408 u22 22) u86 86),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2534 113),Z6742,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3771,Z7580,(R Z270 u22 22)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4897,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2029,(R Z5805 u124 124),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z6864 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4086 u76 76),(R (R (R Z7752 u98 98) u104 104) u118 118),(R u65 Z450 65)⟩,⟨Z1364,(R Z5069 u84 84),Z1364,Z1364⟩,⟨Z2225,(R Z6096 u118 118),Z2225,Z2225⟩,⟨Z3177,Z7022,Z3177,Z3177⟩⟩,⟨⟨Z693,Z4386,Z693,Z693⟩,⟨(R u96 Z1529 96),(R (R Z5301 u84 84) u124 124),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2358,(R Z6539 u98 98),Z2358,Z2358⟩,⟨Z3372,(R Z7131 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z7333 u98 98),(R u65 Z129 65)⟩,⟨(R Z915 u86 86),Z4765,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1912,Z5547,Z1912,Z1912⟩,⟨(R u49 Z2610 49),Z6766,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3845,Z7639,(R Z299 u86 86)⟩,⟨Z1268,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1268,Z1268⟩,⟨Z2046,Z5831,Z2046,Z2046⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6894 u104 104),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z512,Z4156,Z7803,Z512⟩,⟨Z1396,Z5117,Z1396,Z1396⟩,⟨Z2249,(R Z6141 u104 104),Z2249,Z2249⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7051 u118 118),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z715,Z4492,Z715,Z715⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5330 u22 22) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2384,Z6583,Z2384,Z2384⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7220 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4612,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,(R (R Z5359 u22 22) u86 86),Z1796,Z1796⟩,⟨Z2454,Z6656,Z2454,Z2454⟩⟩,⟨⟨(R Z190 u84 84),Z3696,(R Z7378 u104 104),(R Z190 u84 84)⟩,⟨(R (R Z995 u24 24) u52 52),Z4816,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1938,Z5702,Z1938,Z1938⟩,⟨(R u49 Z2705 49),Z6820,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z354,Z3886,(R Z7683 u118 118),Z354⟩,⟨(R u58 Z1304 58),(R Z4987 u76 76),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R u42 Z2137 42),Z5959,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3018,(R Z6964 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z587,(R (R Z4262 u22 22) u86 86),Z587,Z587⟩,⟨Z1464,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1464,Z1464⟩,⟨Z2295,Z6215,Z2295,Z2295⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7096,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z7248 u98 98),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R Z4688 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1823,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2518 49),Z6727,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3747,(R Z7448 u98 98),(R u65 Z232 65)⟩,⟨Z1145,Z4873,Z1145,Z1145⟩,⟨Z1978,Z5782,Z1978,Z1978⟩,⟨(R Z2778 u22 22),(R (R Z6841 u98 98) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R Z7735 u98 98),(R u1 Z414 1)⟩,⟨(R Z1336 u122 122),(R Z5046 u76 76),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u42 Z2154 42),Z6032,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3128 63),(R Z6997 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4310 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1496 u95 95),(R Z5268 u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2343,(R Z6455 u98 98),Z2343,Z2343⟩,⟨Z3322,Z7114,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z7278,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,(R (R Z5412 u22 22) u86 86),Z1874,Z1874⟩,⟨(R u113 Z2538 113),Z6749,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z275,Z3813,(R Z7589 u98 98),Z275⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4901 u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2034,Z5810,Z2034,Z2034⟩,⟨(R u127 Z2850 127),Z6870,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4100 u76 76),(R Z7759 u98 98),(R u42 Z472 42)⟩,⟨Z1371,(R (R Z5075 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2235,Z6112,Z2235,Z2235⟩,⟨(R u58 Z3194 58),Z7037,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z702,Z4408,Z702,Z702⟩,⟨Z1536,(R Z5307 u84 84),Z1536,Z1536⟩,⟨Z2362,(R (R Z6544 u98 98) u104 104),Z2362,Z2362⟩,⟨Z3392,(R Z7138 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z7343 u98 98),Z146⟩,⟨Z924,(R Z4775 u84 84),Z924,Z924⟩,⟨Z1920,Z5555,Z1920,Z1920⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6772 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7646 u98 98),(R u15 Z309 15)⟩,⟨Z1285,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1285,Z1285⟩,⟨Z2050,(R Z5835 u124 124),Z2050,Z2050⟩,⟨(R u49 Z2930 49),Z6901,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4174,(R Z7819 u104 104),(R u15 Z531 15)⟩,⟨Z1403,(R Z5163 u124 124),Z1403,Z1403⟩,⟨(R u42 Z2253 42),Z6151,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 Z3235 63),Z7057,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,Z4512,Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5335 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2394,(R Z6603 u104 104),Z2394,Z2394⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7229,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R (R Z5373 u22 22) u86 86),Z1800,Z1800⟩,⟨Z2478,Z6675,Z2478,Z2478⟩⟩,⟨⟨Z194,Z3716,(R Z7413 u98 98),Z194⟩,⟨(R Z1045 u22 22),Z4823,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1942,Z5758,Z1942,Z1942⟩,⟨(R u49 Z2719 49),Z6824,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3980,(R Z7691 u98 98),(R Z376 u24 24)⟩,⟨(R u58 Z1308 58),(R Z5017 u76 76),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨(R u42 Z2141 42),(R Z5991 u98 98),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3056 127),Z6977,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z591,(R (R Z4278 u22 22) u86 86),Z591,Z591⟩,⟨Z1478,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1478,Z1478⟩,⟨Z2319,(R Z6255 u98 98),Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R Z7100 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R Z7252 u98 98),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4700,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1831,(R (R Z5393 u22 22) u86 86),Z1831,Z1831⟩,⟨(R u113 Z2526 113),Z6733,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R Z7469 u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),Z4880,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2002,(R Z5788 u124 124),Z2002,Z2002⟩,⟨(R u63 Z2811 63),(R (R Z6846 u98 98) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4056 u76 76) u84 84),(R (R Z7741 u98 98) u104 104),(R u1 Z426 1)⟩,⟨(R Z1340 u122 122),(R (R Z5052 u76 76) u124 124),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2210,(R Z6064 u98 98),Z2210,Z2210⟩,⟨(R u127 Z3153 127),Z7010,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4348,Z671,Z671⟩,⟨Z1506,(R Z5276 u84 84),Z1506,Z1506⟩,⟨Z2348,(R Z6495 u98 98),Z2348,Z2348⟩,⟨Z3327,Z7120,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7295,(R u1 Z104 1)⟩,⟨(R Z885 u22 22),(R Z4743 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1894,(R (R Z5416 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u49 Z2547 49),(R Z6754 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z286,Z3823,(R (R Z7595 u98 98) u118 118),Z286⟩,⟨Z1256,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z1256,Z1256⟩,⟨Z2038,(R Z5814 u124 124),Z2038,Z2038⟩,⟨Z2862,Z6884,Z2862,Z2862⟩⟩,⟨⟨Z491,(R (R Z4116 u76 76) u124 124),(R Z7776 u104 104),Z491⟩,⟨Z1382,(R (R Z5080 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2240,Z6125,Z2240,Z2240⟩,⟨Z3201,Z7042,Z3201,Z3201⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨Z1545,(R (R Z5312 u84 84) u124 124),Z1545,Z1545⟩,⟨(R u42 Z2366 42),(R Z6552 u98 98),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3397,Z7146,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3666,Z7349,Z158⟩,⟨Z941,(R (R Z4784 u22 22) u86 86),Z941,Z941⟩,⟨Z1925,Z5563,Z1925,Z1925⟩,⟨(R u113 Z2635 113),Z6781,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R Z7653 u104 104),(R u15 Z320 15)⟩,⟨Z1290,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1290,Z1290⟩,⟨Z2056,Z5854,Z2056,Z2056⟩,⟨(R u113 Z2955 113),(R Z6910 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R (R Z7828 u104 104) u118 118),(R u79 Z556 79)⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨(R u42 Z2258 42),(R Z6161 u118 118),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3244 63),Z7062,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z723,Z4576,Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5339 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2398,Z6612,Z2398,Z2398⟩,⟨Z3456,Z7180,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,Z7190,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4592,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R (R Z5348 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z163,Z3682,(R Z7357 u98 98),Z163⟩,⟨(R Z966 u84 84),(R (R Z4790 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,Z5616,Z1930,Z1930⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z6806,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R Z7667 u104 104),(R u79 Z340 79)⟩,⟨Z1296,(R Z4966 u76 76),Z1296,Z1296⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨(R u58 (R u42 Z2968 42) 58),Z6924,(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩⟩,⟨⟨Z573,(R Z4218 u84 84),Z573,Z573⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5189,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2273,(R Z6196 u98 98),Z2273,Z2273⟩,⟨(R u127 Z3250 127),(R Z7072 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3515,Z7234,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4642 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,(R (R (R Z5380 u22 22) u86 86) u124 124),Z1814,Z1814⟩,⟨Z2503,Z6714,Z2503,Z2503⟩⟩,⟨⟨(R u1 Z211 1),Z3733,Z7429,(R u1 Z211 1)⟩,⟨(R Z1070 u86 86),Z4860,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5767,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2745 113),(R Z6832 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4000,(R Z7712 u104 104),(R u88 Z385 88)⟩,⟨Z1320,(R (R Z5027 u76 76) u124 124),Z1320,Z1320⟩,⟨(R u58 (R u42 Z2146 42) 58),(R Z6004 u104 104),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R Z3068 u124 124),Z6987,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4296 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R Z5227 u84 84),Z1483,Z1483⟩,⟨Z2330,(R Z6312 u98 98),Z2330,Z2330⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7107,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7265 u104 104),(R u65 Z62 65)⟩,⟨Z811,(R Z4714 u124 124),Z811,Z811⟩,⟨(R u116 Z1852 116),(R (R Z5404 u22 22) u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2531 113),Z6739,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z262,Z3765,Z7573,Z262⟩,⟨Z1167,(R Z4892 u124 124),Z1167,Z1167⟩,⟨(R Z2025 u104 104),Z5795,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6858,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4072 u76 76),(R (R Z7748 u98 98) u104 104),(R u65 Z446 65)⟩,⟨Z1349,(R Z5063 u84 84),Z1349,Z1349⟩,⟨Z2219,Z6080,Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z7017 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,Z4368,Z690,Z690⟩,⟨(R Z1525 u22 22),(R Z5284 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u42 Z2353 42),(R Z6535 u98 98),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3353,(R Z7128 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7322 u98 98),(R u65 Z126 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4758,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1905,Z5523,Z1905,Z1905⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6760,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z296 u86 86),Z3831,(R (R Z7616 u104 104) u118 118),(R Z296 u86 86)⟩,⟨Z1264,(R (R Z4931 u76 76) u84 84),Z1264,Z1264⟩,⟨Z2043,Z5827,Z2043,Z2043⟩,⟨(R (R Z2884 u24 24) u52 52),Z6890,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4140,(R Z7798 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1392 u95 95),(R (R (R Z5086 u22 22) u86 86) u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u42 Z2246 42),Z6136,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3226 u122 122),Z7047,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z711,Z4468,Z711,Z711⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5324 u22 22) u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2378,Z6571,Z2378,Z2378⟩,⟨Z3420,(R Z7154 u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7215,(R u1 Z14 1)⟩,⟨(R u15 Z736 15),Z4606,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1788,(R (R Z5353 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6647 u104 104) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z180,Z3689,Z7371,Z180⟩,⟨Z973,(R (R Z4796 u22 22) u86 86),Z973,Z973⟩,⟨Z1935,Z5668,Z1935,Z1935⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z6813,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,Z7673,(R u79 Z346 79)⟩,⟨(R u58 Z1301 58),(R Z4978 u76 76),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R Z2133 u106 106),(R Z5869 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 (R u42 Z2981 42) 58),(R Z6939 u104 104),(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩⟩,⟨⟨Z581,(R (R Z4256 u22 22) u86 86),Z581,Z581⟩,⟨Z1454,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1454,Z1454⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6207 u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3255 127),Z7076,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7241 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),Z4678,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1819,(R (R Z5385 u22 22) u86 86),Z1819,Z1819⟩,⟨(R u49 Z2512 49),Z6723,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R Z7445 u98 98),(R u65 Z225 65)⟩,⟨Z1075,Z4867,Z1075,Z1075⟩,⟨(R (R Z1975 u98 98) u118 118),Z5778,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2775 u22 22),(R Z6837 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u88 Z396 88),Z4032,Z7723,(R u88 Z396 88)⟩,⟨Z1328,(R Z5042 u76 76),Z1328,Z1328⟩,⟨(R u42 Z2151 42),Z6012,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3096 u52 52),(R (R Z6994 u98 98) u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4304 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,(R Z5244 u84 84),Z1493,Z1493⟩,⟨Z2340,(R Z6412 u98 98),Z2340,Z2340⟩,⟨Z3317,(R Z7111 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7273 u104 104),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5409 u22 22) u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2535 113),Z6743,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3773,(R Z7581 u104 104),(R Z271 u22 22)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4898,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2031,Z5806,Z2031,Z2031⟩,⟨(R u127 Z2846 127),(R Z6865 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4088 u76 76),(R Z7754 u98 98),(R u65 Z452 65)⟩,⟨Z1366,(R Z5070 u84 84),Z1366,Z1366⟩,⟨Z2229,Z6103,Z2229,Z2229⟩,⟨(R u58 Z3182 58),Z7027,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z694,Z4388,Z694,Z694⟩,⟨(R u96 Z1530 96),(R Z5302 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u42 Z2359 42),(R Z6540 u98 98),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3375,(R Z7132 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R Z7336 u104 104),(R u65 Z130 65)⟩,⟨Z917,(R (R (R Z4768 u22 22) u84 84) u86 86),Z917,Z917⟩,⟨Z1917,Z5548,Z1917,Z1917⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6767,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z300,Z3847,(R Z7643 u98 98),Z300⟩,⟨Z1273,(R (R Z4936 u76 76) u84 84),Z1273,Z1273⟩,⟨Z2047,Z5832,Z2047,Z2047⟩,⟨Z2912,Z6895,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),Z4160,Z7804,(R u15 Z518 15)⟩,⟨Z1397,Z5129,Z1397,Z1397⟩,⟨Z2250,(R Z6143 u104 104),Z2250,Z2250⟩,⟨(R u63 Z3232 63),Z7053,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z4496,Z716,Z716⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5331 u22 22) u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2388,Z6584,Z2388,Z2388⟩,⟨Z3436,(R Z7161 u118 118),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7222,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4614 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,(R (R Z5360 u22 22) u86 86),Z1797,Z1797⟩,⟨Z2475,Z6659,Z2475,Z2475⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3697,(R (R Z7381 u104 104) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z996 u24 24) u52 52),Z4817,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1939,Z5753,Z1939,Z1939⟩,⟨(R u49 Z2706 49),Z6821,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z364,(R (R Z3911 u22 22) u86 86),(R Z7688 u98 98),Z364⟩,⟨Z1305,(R (R Z4989 u76 76) u124 124),Z1305,Z1305⟩,⟨(R u42 Z2138 42),Z5960,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3024 63),(R Z6969 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,(R (R Z4266 u22 22) u86 86),Z588,Z588⟩,⟨Z1465,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1465,Z1465⟩,⟨Z2312,Z6216,Z2312,Z2312⟩,⟨(R u63 Z3265 63),(R Z7097 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R Z7249 u98 98),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4692,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1825,(R (R Z5389 u22 22) u86 86),Z1825,Z1825⟩,⟨(R u49 Z2519 49),(R Z6729 u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R Z7449 u98 98),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),(R Z4874 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1983,Z5783,Z1983,Z1983⟩,⟨(R Z2779 u22 22),(R Z6842 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4044 u124 124),(R Z7736 u98 98),(R u1 Z415 1)⟩,⟨(R Z1337 u122 122),(R Z5047 u76 76),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u58 (R u42 Z2155 42) 58),Z6035,(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R u63 Z3140 63),(R (R Z6999 u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4320,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1497 u95 95),(R Z5269 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2344,(R Z6456 u98 98),Z2344,Z2344⟩,⟨Z3324,(R Z7116 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z7279,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2540 113),Z6751,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z277,Z3814,(R (R Z7590 u98 98) u104 104),Z277⟩,⟨Z1235,Z4902,Z1235,Z1235⟩,⟨Z2035,Z5811,Z2035,Z2035⟩,⟨(R u127 Z2852 127),Z6874,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4104 u76 76),(R (R Z7761 u98 98) u118 118),(R u42 Z475 42)⟩,⟨Z1375,(R (R Z5076 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨(R u58 Z3195 58),Z7038,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z703,Z4420,Z703,Z703⟩,⟨(R u96 Z1538 96),(R (R Z5308 u84 84) u124 124),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2363,(R Z6547 u98 98),Z2363,Z2363⟩,⟨Z3393,Z7139,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z147,Z3661,Z7345,Z147⟩,⟨Z935,(R Z4776 u84 84),Z935,Z935⟩,⟨Z1922,Z5556,Z1922,Z1922⟩,⟨(R u113 Z2632 113),Z6774,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R Z7647 u98 98),(R u15 Z314 15)⟩,⟨Z1286,(R (R (R Z4942 u22 22) u76 76) u86 86),Z1286,Z1286⟩,⟨Z2051,Z5836,Z2051,Z2051⟩,⟨(R u49 Z2932 49),Z6905,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4176,(R (R Z7821 u104 104) u118 118),(R u79 Z550 79)⟩,⟨Z1404,Z5164,Z1404,Z1404⟩,⟨(R u42 Z2254 42),Z6152,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3237 63),(R Z7058 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,Z4556,Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5336 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2395 u106 106),(R Z6604 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3452,Z7176,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7230,(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4632,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5374 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2479,(R Z6683 u118 118),Z2479,Z2479⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R Z7416 u104 104),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),Z4825,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1943,Z5762,Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z6825,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z3986 u22 22) u86 86),(R Z7692 u98 98),(R Z377 u24 24)⟩,⟨Z1315,(R (R Z5019 u76 76) u124 124),Z1315,Z1315⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z5992 u98 98),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u127 Z3057 127),Z6978,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R (R Z4280 u22 22) u86 86),Z618,Z618⟩,⟨Z1479,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z1479,Z1479⟩,⟨Z2326,(R Z6256 u98 98),Z2326,Z2326⟩,⟨(R u63 Z3270 63),Z7101,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R Z7253 u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z4704 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1833,(R (R Z5394 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u113 Z2527 113),Z6735,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z244,Z3761,(R (R Z7472 u104 104) u118 118),Z244⟩,⟨(R u88 Z1158 88),(R Z4881 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2015,Z5791,Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R Z6849 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7742 u98 98),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5054 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2212,Z6067,Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z7011,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4352,Z677,Z677⟩,⟨Z1507,(R Z5277 u84 84),Z1507,Z1507⟩,⟨(R u42 Z2349 42),(R Z6496 u98 98),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3335,(R Z7121 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z7296,(R u65 Z115 65)⟩,⟨(R Z886 u22 22),(R Z4747 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1896,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1896,Z1896⟩,⟨(R u49 Z2548 49),Z6755,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z288,Z3826,(R Z7598 u104 104),Z288⟩,⟨Z1257,(R (R Z4923 u76 76) u84 84),Z1257,Z1257⟩,⟨Z2039,(R Z5816 u124 124),Z2039,Z2039⟩,⟨Z2873,Z6885,Z2873,Z2873⟩⟩,⟨⟨Z502,(R Z4120 u76 76),(R Z7777 u104 104),Z502⟩,⟨Z1383,(R (R Z5082 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2241,Z6127,Z2241,Z2241⟩,⟨Z3213,(R Z7043 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z707,Z4452,Z707,Z707⟩,⟨(R Z1551 u86 86),(R (R Z5317 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u42 Z2367 42),(R Z6555 u98 98),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3399,Z7147,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3668,(R Z7351 u118 118),Z159⟩,⟨Z960,(R (R Z4785 u22 22) u86 86),Z960,Z960⟩,⟨Z1926,Z5572,Z1926,Z1926⟩,⟨(R u113 Z2636 113),Z6782,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,Z7655,(R u79 Z328 79)⟩,⟨(R u58 Z1292 58),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2083,(R Z5855 u124 124),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6915 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7833,(R u79 Z557 79)⟩,⟨Z1414,(R Z5181 u124 124),Z1414,Z1414⟩,⟨Z2259,(R Z6163 u118 118),Z2259,Z2259⟩,⟨(R u63 Z3245 63),Z7063,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4582 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5342 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2399 u106 106),Z6615,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3458,(R Z7181 u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z7191,(R u1 Z8 1)⟩,⟨(R u15 Z733 15),Z4600,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1782,(R (R Z5349 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6635 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z164,Z3684,(R (R Z7360 u98 98) u118 118),Z164⟩,⟨(R Z967 u84 84),(R (R Z4791 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z5623 u124 124),Z1931,Z1931⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6807,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R Z7668 u104 104),(R u79 Z341 79)⟩,⟨(R u58 Z1297 58),(R Z4973 u76 76),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2125,Z5863,Z2125,Z2125⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z6925 u104 104),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨Z576,(R Z4220 u84 84),Z576,Z576⟩,⟨Z1447,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u124 124),Z6199,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3251 127),Z7073,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R Z7236 u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),(R Z4644 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1815,(R (R Z5381 u22 22) u86 86),Z1815,Z1815⟩,⟨(R Z2504 u104 104),Z6719,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u1 Z212 1),Z3735,(R Z7434 u98 98),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z4864,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5774,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2750 u118 118),Z6833,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z390,Z4016,(R Z7713 u104 104),Z390⟩,⟨Z1322,(R Z5028 u76 76),Z1322,Z1322⟩,⟨(R u42 Z2147 42),Z6007,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u58 Z3075 58),(R Z6990 u118 118),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4298 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z5231 u84 84),Z1490,Z1490⟩,⟨Z2331,(R Z6323 u104 104),Z2331,Z2331⟩,⟨(R u127 Z3298 127),(R Z7108 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,Z7267,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1853,(R (R Z5405 u22 22) u86 86),Z1853,Z1853⟩,⟨(R u113 Z2532 113),Z6740,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3767,Z7574,(R Z268 u22 22)⟩,⟨Z1171,Z4893,Z1171,Z1171⟩,⟨(R Z2027 u104 104),Z5802,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6861 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4076 u76 76),(R (R Z7749 u98 98) u104 104),(R u65 Z447 65)⟩,⟨Z1351,(R Z5064 u84 84),Z1351,Z1351⟩,⟨Z2223,Z6087,Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R Z7018 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4372,Z691,Z691⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5288 u84 84),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u42 Z2354 42),(R Z6536 u98 98),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3357,(R Z7129 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7325 u104 104),(R u65 Z127 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4760,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1906,Z5542,Z1906,Z1906⟩,⟨Z2594,(R Z6762 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R Z297 u86 86),Z3832,(R Z7636 u104 104),(R Z297 u86 86)⟩,⟨Z1265,(R (R Z4933 u76 76) u84 84),Z1265,Z1265⟩,⟨Z2044,Z5828,Z2044,Z2044⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6891 u98 98),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R Z510 u106 106),Z4144,(R Z7799 u104 104),(R Z510 u106 106)⟩,⟨(R Z1393 u95 95),(R (R Z5087 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2247,Z6139,Z2247,Z2247⟩,⟨(R Z3227 u118 118),Z7048,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z712,Z4480,Z712,Z712⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5326 u22 22) u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2382,(R Z6575 u104 104),Z2382,Z2382⟩,⟨Z3432,(R (R Z7156 u104 104) u118 118),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7216,(R u1 Z18 1)⟩,⟨(R u15 Z737 15),Z4608,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,(R (R Z5354 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6648 u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3690,(R Z7375 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z978,(R (R (R Z4797 u22 22) u86 86) u124 124),Z978,Z978⟩,⟨Z1936,(R Z5678 u124 124),Z1936,Z1936⟩,⟨Z2700,Z6818,Z2700,Z2700⟩⟩,⟨⟨Z349,Z3884,Z7678,Z349⟩,⟨Z1302,(R Z4981 u76 76),Z1302,Z1302⟩,⟨(R Z2134 u106 106),Z5870,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 (R u42 Z2984 42) 58),Z6960,(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩⟩,⟨⟨Z582,(R (R Z4258 u22 22) u86 86),Z582,Z582⟩,⟨Z1455,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1455,Z1455⟩,⟨(R (R Z2293 u76 76) u124 124),Z6211,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3257 127),Z7078,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z7243,Z35⟩,⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1820,(R (R Z5386 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u49 Z2514 49),(R Z6724 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R (R Z7446 u98 98) u104 104),(R u65 Z226 65)⟩,⟨Z1129,Z4868,Z1129,Z1129⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5779,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R Z2776 u22 22),(R Z6839 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z401 u104 104),Z4034,(R Z7733 u98 98),(R Z401 u104 104)⟩,⟨Z1331,(R Z5043 u76 76),Z1331,Z1331⟩,⟨(R u58 (R u42 Z2152 42) 58),Z6015,(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨Z3124,(R Z6995 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1494 u95 95),(R (R Z5245 u84 84) u124 124),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2341,(R Z6423 u104 104),Z2341,Z2341⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7274 u104 104),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4728,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2536 113),Z6744,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3774,Z7583,(R Z272 u22 22)⟩,⟨(R u88 Z1218 88),(R Z4899 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,⟨(R u127 Z2847 127),(R (R Z6867 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z459,(R Z4092 u76 76),(R Z7755 u98 98),Z459⟩,⟨Z1369,(R (R Z5073 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2230,Z6104,Z2230,Z2230⟩,⟨(R u58 Z3184 58),(R Z7029 u118 118),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨Z695,Z4392,Z695,Z695⟩,⟨Z1532,(R Z5303 u84 84),Z1532,Z1532⟩,⟨(R u42 Z2360 42),(R (R Z6541 u98 98) u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3378,(R Z7133 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z7338,Z139⟩,⟨Z922,(R Z4770 u84 84),Z922,Z922⟩,⟨Z1918,Z5550,Z1918,Z1918⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6768,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R Z7644 u98 98),(R u15 Z302 15)⟩,⟨Z1282,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1282,Z1282⟩,⟨Z2048,(R Z5833 u124 124),Z2048,Z2048⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6896,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R Z7813 u118 118),(R u15 Z519 15)⟩,⟨Z1398,Z5153,Z1398,Z1398⟩,⟨Z2251,Z6147,Z2251,Z2251⟩,⟨(R u63 Z3233 63),Z7055,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,Z4498,Z717,Z717⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5332 u22 22) u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2389,Z6587,Z2389,Z2389⟩,⟨Z3437,Z7163,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7227,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R Z4616 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1798,Z1798⟩,⟨Z2476,Z6660,Z2476,Z2476⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3703,Z7383,(R (R Z192 u76 76) u84 84)⟩,⟨Z1023,Z4818,Z1023,Z1023⟩,⟨Z1940,Z5756,Z1940,Z1940⟩,⟨(R u49 Z2707 49),(R Z6822 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z366,Z3959,(R Z7689 u98 98),Z366⟩,⟨(R u58 Z1306 58),(R Z5012 u76 76),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R u58 (R u42 Z2139 42) 58),Z5963,(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨(R u63 Z3025 63),(R Z6972 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z589,(R (R Z4268 u22 22) u86 86),Z589,Z589⟩,⟨Z1470,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1470,Z1470⟩,⟨Z2317,Z6219,Z2317,Z2317⟩,⟨(R u63 Z3266 63),Z7098,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R (R Z7250 u98 98) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z4694,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1827,(R (R Z5391 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6731,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R (R Z7451 u98 98) u118 118),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z4875,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1989,(R Z5784 u124 124),Z1989,Z1989⟩,⟨Z2806,(R Z6843 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z420 1),Z4048,(R Z7737 u98 98),(R u1 Z420 1)⟩,⟨(R Z1338 u122 122),(R Z5050 u76 76),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z6061 u98 98),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u127 Z3151 127),(R Z7002 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4336,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1499 u95 95),(R Z5273 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3325,(R Z7118 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7283,(R u1 Z92 1)⟩,⟨Z864,(R Z4738 u76 76),Z864,Z864⟩,⟨Z1892,(R (R Z5414 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2541,Z6752,Z2541,Z2541⟩⟩,⟨⟨Z282,Z3816,(R Z7591 u98 98),Z282⟩,⟨Z1241,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1241,Z1241⟩,⟨Z2036,(R Z5812 u124 124),Z2036,Z2036⟩,⟨Z2855,(R Z6876 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u42 Z478 42),(R Z4106 u76 76),(R (R Z7764 u98 98) u118 118),(R u42 Z478 42)⟩,⟨Z1376,(R (R Z5078 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2237,Z6123,Z2237,Z2237⟩,⟨(R u58 Z3196 58),Z7040,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z704,Z4424,Z704,Z704⟩,⟨(R u96 Z1539 96),(R Z5309 u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2364,(R Z6548 u98 98),Z2364,Z2364⟩,⟨Z3394,(R Z7143 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z152,Z3663,(R Z7346 u104 104),Z152⟩,⟨Z937,(R Z4780 u84 84),Z937,Z937⟩,⟨Z1923,Z5558,Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6775,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R Z7648 u98 98),(R u15 Z315 15)⟩,⟨Z1287,(R (R (R Z4943 u22 22) u76 76) u86 86),Z1287,Z1287⟩,⟨Z2052,(R Z5837 u124 124),Z2052,Z2052⟩,⟨(R u113 Z2952 113),Z6906,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4180,(R Z7823 u104 104),(R u79 Z551 79)⟩,⟨Z1408,Z5168,Z1408,Z1408⟩,⟨(R u42 Z2255 42),Z6155,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3241 63),Z7060,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4560,Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5337 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2396 u106 106),Z6607,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3454,Z7177,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R Z7231 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R (R Z5377 u22 22) u86 86),Z1809,Z1809⟩,⟨Z2492,(R Z6684 u118 118),Z2492,Z2492⟩⟩,⟨⟨(R u1 Z201 1),Z3719,Z7417,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),Z4828,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1944,Z5764,Z1944,Z1944⟩,⟨(R u113 Z2739 113),(R Z6827 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z3988 u22 22) u86 86),(R Z7693 u98 98),(R Z378 u24 24)⟩,⟨Z1316,(R Z5020 u76 76),Z1316,Z1316⟩,⟨(R u42 Z2143 42),Z5995,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3061 127),(R Z6980 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4284 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1480,Z1480⟩,⟨Z2327,Z6275,Z2327,Z2327⟩,⟨(R u63 Z3272 63),Z7102,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R (R Z7255 u98 98) u118 118),(R u1 Z43 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4708,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1836,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2528 113),Z6736,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z247,Z3762,Z7567,Z247⟩,⟨(R u88 Z1159 88),Z4882,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,Z5792,Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6851,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7743 u98 98),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5056 u76 76) u124 124),Z1343,Z1343⟩,⟨Z2214,Z6071,Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z7012,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z683,Z4354,Z683,Z683⟩,⟨Z1510,(R Z5281 u84 84),Z1510,Z1510⟩,⟨Z2350,(R Z6507 u104 104),Z2350,Z2350⟩,⟨Z3341,Z7123,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z7297 u98 98),(R u65 Z116 65)⟩,⟨(R Z887 u22 22),(R Z4748 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1899,Z5422,Z1899,Z1899⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6756,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨Z291,Z3828,(R Z7610 u118 118),Z291⟩,⟨Z1259,(R (R Z4924 u76 76) u84 84),Z1259,Z1259⟩,⟨Z2040,Z5823,Z2040,Z2040⟩,⟨(R (R Z2881 u24 24) u52 52),Z6886,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4124 u84 84),(R Z7778 u104 104),(R Z506 u76 76)⟩,⟨(R Z1388 u95 95),(R (R Z5083 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2242,(R Z6131 u98 98),Z2242,Z2242⟩,⟨Z3219,Z7044,Z3219,Z3219⟩⟩,⟨⟨Z708,Z4454,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5318 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2372,(R Z6556 u98 98),Z2372,Z2372⟩,⟨Z3412,(R Z7150 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3670,(R Z7354 u98 98),Z160⟩,⟨Z961,(R (R Z4786 u22 22) u86 86),Z961,Z961⟩,⟨Z1927,Z5573,Z1927,Z1927⟩,⟨(R u116 Z2679 116),(R Z6783 u98 98),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R Z7660 u104 104),(R u79 Z331 79)⟩,⟨Z1293,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1293,Z1293⟩,⟨(R u42 Z2084 42),Z5856,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2958 113),Z6920,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4200 u84 84),(R Z7835 u118 118),(R Z562 u76 76)⟩,⟨(R Z1416 u32 32),Z5183,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2260,Z6184,Z2260,Z2260⟩,⟨(R u63 Z3247 63),(R Z7066 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4584 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5343 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2400 u106 106),(R Z6623 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3460,Z7183,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34289 ok34289)
