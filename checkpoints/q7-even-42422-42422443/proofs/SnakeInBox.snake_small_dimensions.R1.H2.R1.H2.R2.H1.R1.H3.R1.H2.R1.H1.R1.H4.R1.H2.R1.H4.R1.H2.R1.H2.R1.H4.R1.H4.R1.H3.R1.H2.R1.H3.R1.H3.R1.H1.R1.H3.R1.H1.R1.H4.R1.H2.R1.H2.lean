import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s20625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667980976156) (lf 57349) (lf 57349)) (node (lf 1974447) (lf 990873288258060308) (lf 1974447) (lf 1974447)) (node (lf 1567303803656110108) (lf 972854491231846412) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3375405)) (node (node (lf 9887652990688889487364) (lf 1135002771931004974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 532543) (lf 1004410480452206634) (lf 532543) (lf 532543)) (node (lf 1925291) (lf 9002857866071852417044) (lf 1925291) (lf 1925291)) (lf 3490139)) (node (node (lf 14429642899) (lf 13825114190) (lf 14429642899) (lf 14429642899)) (node (lf 13490503876) (lf 1098987168514957382) (lf 13490503876) (lf 13490503876)) (node (lf 66528306077785) (lf 972880879511109670) (lf 66528306077785) (lf 66528306077785)) (lf 981874339434151964)) (node (node (lf 1269903) (lf 12818645000) (lf 1269903) (lf 1269903)) (node (lf 51132995624981) (lf 1098959680723648520) (lf 51132995624981) (lf 51132995624981)) (lf 9445859000902036996286) (lf 79170474704912))) (node (node (node (lf 7158066364012550996100) (lf 900805695434719260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2007219) (lf 107764957872164) (lf 2007219) (lf 2007219)) (node (lf 942183) (lf 8117333081340843999244) (lf 942183) (lf 942183)) (lf 3391803)) (node (node (lf 13892722831) (lf 14362001462) (lf 13892722831) (lf 13892722831)) (node (lf 1663171) (lf 1004421476105519154) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 9003001981259928535060) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 12550643867) (lf 131955757547606) (lf 12550643867) (lf 12550643867)) (node (lf 14698504331) (lf 972892981051457618) (lf 14698504331) (lf 14698504331)) (node (lf 16980599003) (lf 846770195413827626) (lf 16980599003) (lf 16980599003)) (lf 11678277678)) (node (node (lf 10805805200) (lf 765688908842614796) (lf 10805805200) (lf 10805805200)) (node (lf 103367511432038939215151174) (lf 1098971775351734280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3285391) (lf 1134986279256752144))) (node (node (node (lf 1006706695) (lf 95661806960684) (lf 1006706695) (lf 1006706695)) (node (lf 32439015923739) (lf 12818645028) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 9002902897670079692812) (lf 1990819) (lf 1990819)) (lf 3293509)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (node (lf 127007486189767) (lf 1004423675799896124) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255348851) (lf 1098976173398310948) (lf 8255348851) (lf 8255348851)) (lf 3506553)) (node (node (lf 85837127663781805736280084) (lf 12818645087) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113813078204559) (lf 122610042863704) (lf 113813078204559) (lf 113813078204559)) (node (lf 17249050869) (lf 9002902924058358759484) (lf 17249050869) (lf 17249050869)) (lf 13423370312)) (node (node (lf 10847144912192639614982) (lf 972854491702034444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 66526426882133) (lf 1098986069003108360) (lf 66526426882133) (lf 66526426882133)) (lf 3178773) (lf 138546786959384))) (node (node (node (lf 2885804043) (lf 109956800512044) (lf 2885804043) (lf 2885804043)) (node (lf 35738222026781) (lf 122609103093798) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1098959680723779604) (lf 7047274535) (lf 7047274535)) (lf 3342673)) (node (node (lf 1220629) (lf 7896134315027861192776) (lf 1220629) (lf 1220629)) (node (lf 7047028807) (lf 990899676537126980) (lf 7047028807) (lf 7047028807)) (node (lf 66528306159701) (lf 972888576092618788) (lf 66528306159701) (lf 66528306159701)) (lf 119857706909763)) (node (node (lf 8117414155484147122316) (lf 107758515421192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102158438020455122562727954) (lf 846753699786227720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 974943) (lf 972885278631592004) (lf 974943) (lf 974943)) (lf 16912769148)) (node (node (lf 24741897609229) (lf 860285395295158292) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398278219) (lf 666609713215078412) (lf 51133398278219) (lf 51133398278219)) (lf 3490079) (lf 1135017065582231576)))) (node (node (node (node (lf 90119) (lf 7379535384781250838556) (lf 90119) (lf 90119)) (node (lf 32439284424723) (lf 122605479460884) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980353181) (lf 765688905285812236) (lf 16980353181) (lf 16980353181)) (lf 3408175)) (node (node (lf 9731940491) (lf 117659421818926) (lf 9731940491) (lf 9731940491)) (node (lf 1564859) (lf 990896932791222314) (lf 1564859) (lf 1564859)) (node (lf 16980517099) (lf 882786897804951572) (lf 16980517099) (lf 16980517099)) (lf 3318163)) (node (node (lf 48929945329673) (lf 131955220676686) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663051) (lf 1004418179181199434) (lf 1663051) (lf 1663051)) (node (lf 13872496543863466164312) (lf 945863679390810150) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 10939187244)) (node (node (lf 1564823) (lf 134148203995144) (lf 1564823) (lf 1564823)) (node (lf 51133264076869) (lf 107756703219720) (lf 51133264076869) (lf 51133264076869)) (lf 8658067521) (lf 79170474786832))) (node (node (node (lf 2483101701) (lf 10469670940) (lf 2483101701) (lf 2483101701)) (node (lf 1548437) (lf 111063492804644) (lf 1548437) (lf 1548437)) (node (lf 1892581) (lf 7969795157547918180364) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 13892706439) (lf 102260219052090) (lf 13892706439) (lf 13892706439)) (node (lf 11953868501719538221060) (lf 122607492726834) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943823) (lf 108856349081636) (lf 16040943823) (lf 16040943823)) (lf 3482023)) (node (node (lf 12550627467) (lf 14630715482) (lf 12550627467) (lf 12550627467)) (node (lf 1663173) (lf 990907373118521426) (lf 1663173) (lf 1663173)) (node (lf 16846250203) (lf 972870984980430890) (lf 16846250203) (lf 16846250203)) (lf 138549404860470)) (node (node (lf 352291) (lf 1004406080392364044) (lf 352291) (lf 352291)) (node (lf 135804250415315) (lf 882808885621522440) (lf 135804250415315) (lf 135804250415315)) (lf 3350935) (lf 9664659472))) (node (node (node (lf 4764917767) (lf 109955995058220) (lf 4764917767) (lf 4764917767)) (node (lf 94905178124558541550600218) (lf 134148203995172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 8117513225325939146764) (lf 7047258181) (lf 7047258181)) (lf 3227975)) (node (node (lf 3422773267) (lf 1135017065582231616) (lf 3422773267) (lf 3422773267)) (node (lf 127007083520135) (lf 1099000917242314812) (lf 127007083520135) (lf 127007083520135)) (node (lf 7718199347) (lf 972880879511109668) (lf 7718199347) (lf 7718199347)) (lf 3375485)) (node (node (lf 121508719730843) (lf 105013292728328) (lf 121508719730843) (lf 121508719730843)) (node (lf 1071978770998050958) (lf 120959097700444) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549853) (lf 9002956967253887303740) (lf 16980549853) (lf 16980549853)) (lf 13826023502)) (node (node (lf 58827026571307) (lf 1004423672578670604) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526426882073) (lf 1098987168514752520) (lf 66526426882073) (lf 66526426882073)) (lf 3424537) (lf 442392))) (node (node (node (lf 11476770955) (lf 13825065004) (lf 11476770955) (lf 11476770955)) (node (lf 68723570860061) (lf 122610042732582) (lf 68723570860061) (lf 68723570860061)) (node (lf 135255904018630) (lf 1098959680723795988) (lf 135255904018630) (lf 135255904018630)) (lf 3277139)) (node (node (lf 10182981046450943836164) (lf 13422461000) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5973286981) (lf 122608700686404) (lf 5973286981) (lf 5973286981)) (node (lf 13724936101522781798484) (lf 990910671452045348) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 89619861864464)) (node (node (lf 778273) (lf 111063492804616) (lf 778273) (lf 778273)) (node (lf 133605092909203) (lf 990868890009567240) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105591) (lf 8117513257211776352326) (lf 2105591) (lf 2105591)) (lf 79170474541072)) (node (node (lf 1351112876580225036) (lf 882786897200971796) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 121510733439179) (lf 7231790286609372577804) (lf 121510733439179) (lf 121510733439179)) (lf 3227941) (lf 138546787287064)))) (node (node (node (node (lf 1138821) (lf 9297996768450533867548) (lf 1138821) (lf 1138821)) (node (lf 11289920813158002606098) (lf 12818104356) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778327) (lf 909804095509151756) (lf 778327) (lf 778327)) (lf 3227955)) (node (node (lf 10537246853) (lf 109955995140150) (lf 10537246853) (lf 10537246853)) (node (lf 11806492703664705601568) (lf 1098983323848310826) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974501) (lf 7969939277134040809492) (lf 1974501) (lf 1974501)) (lf 3228003)) (node (node (lf 3959660571) (lf 1135024762163740756) (lf 3959660571) (lf 3959660571)) (node (lf 12175256455500754599946) (lf 990902981514461258) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389615707) (lf 990910671452045350) (lf 8389615707) (lf 8389615707)) (lf 4496818220)) (node (node (lf 1318945) (lf 1004384090159480844) (lf 1318945) (lf 1318945)) (node (lf 48933972254741) (lf 120952453365768) (lf 48933972254741) (lf 48933972254741)) (lf 17249050865) (lf 8043681215233716191248))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 134153036513428) (lf 115455096930340) (lf 134153036513428) (lf 134153036513428)) (node (lf 1925351) (lf 7748479264659274694668) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 18143082815497) (lf 109963645616186) (lf 18143082815497) (lf 18143082815497)) (node (lf 15369576645) (lf 909832140706365500) (lf 15369576645) (lf 15369576645)) (node (lf 16040714415) (lf 846770192460890148) (lf 16040714415) (lf 16040714415)) (lf 3309941)) (node (node (lf 33537051025429) (lf 16912449656) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663117) (lf 122609640210514) (lf 1663117) (lf 1663117)) (node (lf 68727329235005) (lf 9002857882564526833714) (lf 68727329235005) (lf 68727329235005)) (lf 12483584058)) (node (node (lf 1315075282931302404) (lf 891789698409218060) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 135804116164807) (lf 972880879511109640) (lf 135804116164807) (lf 135804116164807)) (lf 3293449) (lf 900805692213133336))) (node (node (node (lf 108861718642823) (lf 102260219002924) (lf 108861718642823) (lf 108861718642823)) (node (lf 138001260109995) (lf 122607492284454) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 9002983962463372509196) (lf 6778560549) (lf 6778560549)) (lf 3162443)) (node (node (lf 12013707411) (lf 688192) (lf 12013707411) (lf 12013707411)) (node (lf 7896134315035445444742) (lf 909834883244310596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443662515) (lf 945863679390810148) (lf 16443662515) (lf 16443662515)) (lf 3539325)) (node (node (lf 103914386137229) (lf 14965571592) (lf 103914386137229) (lf 103914386137229)) (node (lf 7583948817) (lf 1099000919389798492) (lf 7583948817) (lf 7583948817)) (node (lf 9445872513900345000124) (lf 990895279094595644) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1597524)) (node (node (lf 90068884532266470469812234) (lf 1098983321835044876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526426767385) (lf 990907372917112840) (lf 66526426767385) (lf 66526426767385)) (lf 3375389) (lf 109955995140120))) (node (node (node (lf 13624500363) (lf 16107044908) (lf 13624500363) (lf 13624500363)) (node (lf 68723570745373) (lf 134153237332006) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196222757368004680) (lf 7969795161945964691476) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490135)) (node (node (lf 1237015) (lf 963880279473832008) (lf 1237015) (lf 1237015)) (node (lf 48933166948361) (lf 909835989198389318) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 1098999263142838308) (lf 8121147479) (lf 8121147479)) (lf 10939269144)) (node (node (lf 778263) (lf 115455096930312) (lf 778263) (lf 778263)) (node (lf 1089990970752647314) (lf 846758097832804360) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056439) (lf 8117540285406610391122) (lf 2056439) (lf 2056439)) (lf 702640711002193936)) (node (node (lf 61026049810471) (lf 909808494965243924) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029609626) (lf 666609717644263436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407) (lf 983064)))) (node (node (node (node (lf 1204359) (lf 85769960554524) (lf 1204359) (lf 1204359)) (node (lf 133603213598867) (lf 122606955348004) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827023) (lf 6936741460621285212172) (lf 1827023) (lf 1827023)) (lf 3359031)) (node (node (lf 3154239495) (lf 963880277192015926) (lf 3154239495) (lf 3154239495)) (node (lf 614467) (lf 909832140035276850) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 8117540251321749930004) (lf 1957999) (lf 1957999)) (lf 3211625)) (node (node (lf 6107389979) (lf 983124) (lf 6107389979) (lf 6107389979)) (node (lf 14698537163) (lf 111057654505546) (lf 14698537163) (lf 14698537163)) (node (lf 8255266875) (lf 7305757423382114566186) (lf 8255266875) (lf 8255266875)) (lf 1335340)) (node (node (lf 2214797329) (lf 105012756004876) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045589) (lf 882798990016725000) (lf 64327672045589) (lf 64327672045589)) (lf 3195139) (lf 8043708236831480463376))) (node (node (node (lf 10000375941) (lf 1080949680529866780) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 122610042732580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990891) (lf 9002857861673805905932) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (node (lf 98531217821735768226848834) (lf 972882535489667132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1657395039200723048) (lf 990885382684229668) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408249)) (node (node (lf 51129237020685) (lf 122610042732607) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810573) (lf 990910671653404760) (lf 1810573) (lf 1810573)) (node (lf 14020102025499227422780) (lf 882808888037507132) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 119857706909760)) (node (node (lf 10773348923200854310916) (lf 945860934504169484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9076798002144061571222) (lf 891820483057057800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293453) (lf 102258474057752))) (node (node (node (lf 9740205143286557491204) (lf 109955995140140) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9224227824150619963546) (lf 122608700391462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 882786895388770324) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 12013756563) (lf 16107044928) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 1004418178778546244) (lf 1646665) (lf 1646665)) (node (lf 16846315699) (lf 1098986069003108388) (lf 16846315699) (lf 16846315699)) (lf 3506559)) (node (node (lf 6936696433977169445004) (lf 105015306240008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728595) (lf 666609712007053320) (lf 1728595) (lf 1728595)) (node (lf 1056863) (lf 8117513256112264724548) (lf 1056863) (lf 1056863)) (lf 119857707155546)) (node (node (lf 1053937981793255562) (lf 122605478903828) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564376776) (lf 118754235842568) (lf 14564376776) (lf 14564376776)) (lf 3522845) (lf 109956800512024))) (node (node (node (lf 24740957921293) (lf 138546787581996) (lf 24740957921293) (lf 24740957921293)) (node (lf 139100906021021) (lf 860290894329774122) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 7453331363877431509012) (lf 7181262891) (lf 7181262891)) (lf 3227993)) (node (node (lf 5838675991) (lf 13422755912) (lf 5838675991) (lf 5838675991)) (node (lf 7047028745) (lf 972886377539240006) (lf 7047028745) (lf 7047028745)) (node (lf 16577781975) (lf 972870983906312230) (lf 16577781975) (lf 16577781975)) (lf 89620667007004)) (node (node (lf 1319055) (lf 122610042732552) (lf 1319055) (lf 1319055)) (node (lf 64327403610195) (lf 945837291111350280) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023663) (lf 1098993765584797778) (lf 2023663) (lf 2023663)) (lf 8043483056850111528976)) (node (node (lf 11745452175) (lf 972882532805312532) (lf 11745452175) (lf 11745452175)) (node (lf 51133398294557) (lf 882782497342259212) (lf 51133398294557) (lf 51133398294557)) (lf 3326247) (lf 85766202294300))))) (node (node (node (node (node (lf 90117) (lf 85767544553500) (lf 90117) (lf 90117)) (node (lf 1974417) (lf 1004423673115541524) (lf 1974417) (lf 1974417)) (node (lf 16980353243) (lf 990868890009763852) (lf 16980353243) (lf 16980353243)) (lf 3391789)) (node (node (lf 9887652997286160605194) (lf 109962840309806) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 516155) (lf 945860936517435434) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 7748515297854340235284) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 14429642887) (lf 8043744299713359953998) (lf 14429642887) (lf 14429642887)) (node (lf 118760746303684) (lf 1099000917913403462) (lf 118760746303684) (lf 118760746303684)) (node (lf 113643749955258445950943320) (lf 990895278289027110) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 10940022812)) (node (node (lf 1564827) (lf 6980100104) (lf 1564827) (lf 1564827)) (node (lf 64327135158341) (lf 2550431752) (lf 64327135158341) (lf 64327135158341)) (lf 2105473) (lf 9664036880))) (node (node (node (lf 1089541) (lf 9298059818845317169180) (lf 1089541) (lf 1089541)) (node (lf 12685041813) (lf 107758515421220) (lf 12685041813) (lf 12685041813)) (node (lf 942187) (lf 765688909446594572) (lf 942187) (lf 942187)) (lf 3506491)) (node (node (lf 11745222795) (lf 14630469686) (lf 11745222795) (lf 11745222795)) (node (lf 1728707) (lf 990896933328093234) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 1098959680724336660) (lf 16175194347) (lf 16175194347)) (lf 3408241)) (node (node (lf 14698127515) (lf 14362280022) (lf 14698127515) (lf 14698127515)) (node (lf 129207314800843) (lf 972892974609006674) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980598971) (lf 9002857878166480322602) (lf 16980598971) (lf 16980598971)) (lf 10939269174)) (node (node (lf 1335331) (lf 860285394758287372) (lf 1335331) (lf 1335331)) (node (lf 103367511432038939215151126) (lf 909824986230177800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443) (lf 117657408552976))) (node (node (node (lf 2617319431) (lf 11677319212) (lf 2617319431) (lf 2617319431)) (node (lf 67623924949035) (lf 6980100132) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 7969903243938975268876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 3422724115) (lf 109956800512064) (lf 3422724115) (lf 3422724115)) (node (lf 113812943986823) (lf 105015977771068) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 882808885621522468) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 85837127663781805736280076) (lf 105012755791880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405532684431) (lf 1098997069152944216) (lf 131405532684431) (lf 131405532684431)) (node (lf 141304224719069) (lf 7969903270327254335548) (lf 141304224719069) (lf 141304224719069)) (lf 109962102505544)) (node (node (lf 1400875) (lf 1004421473555382284) (lf 1400875) (lf 1400875)) (node (lf 48934106603545) (lf 945864778902454280) (lf 48934106603545) (lf 48934106603545)) (lf 3277077) (lf 95661806960664))) (node (node (node (lf 5033287691) (lf 13422362668) (lf 5033287691) (lf 5033287691)) (node (lf 68723839311931) (lf 115461539381286) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 846758097832951828) (lf 6912794663) (lf 6912794663)) (lf 3162451)) (node (node (lf 46731190542357) (lf 113263120072776) (lf 46731190542357) (lf 46731190542357)) (node (lf 4899528713) (lf 1004423676336767044) (lf 4899528713) (lf 4899528713)) (node (lf 68727597867093) (lf 972892974139195428) (lf 68727597867093) (lf 68727597867093)) (lf 1335363)) (node (node (lf 8117414157133615890572) (lf 122608700391432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102158438020456222074355730) (lf 882782497342062600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 909407) (lf 9002983993249698086980) (lf 909407) (lf 909407)) (lf 138549404860536)) (node (node (lf 33538124898317) (lf 1004400583371014164) (lf 33538124898317) (lf 33538124898317)) (node (lf 67626206978123) (lf 6272559594774731063308) (lf 67626206978123) (lf 67626206978123)) (lf 3522847) (lf 13825064984)))) (node (node (node (node (lf 155655) (lf 837755298235498524) (lf 155655) (lf 155655)) (node (lf 63225878470707) (lf 1098983322371915796) (lf 63225878470707) (lf 63225878470707)) (node (lf 138553297944732) (lf 846753699786440716) (lf 138553297944732) (lf 138553297944732)) (lf 3506479)) (node (node (lf 10537246859) (lf 11677925422) (lf 10537246859) (lf 10537246859)) (node (lf 1564847) (lf 990885382885965866) (lf 1564847) (lf 1564847)) (node (lf 1974507) (lf 9002893894868871446548) (lf 1974507) (lf 1974507)) (lf 3514795)) (node (node (lf 10330573015638421454868) (lf 13825409102) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 58829979639883) (lf 972888583004946506) (lf 58829979639883) (lf 58829979639883)) (node (lf 13872528070710259417176) (lf 972885277557686310) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 4496736300)) (node (node (lf 1564815) (lf 134155384815624) (lf 1564815) (lf 1564815)) (node (lf 64327672078421) (lf 108856349065224) (lf 64327672078421) (lf 64327672078421)) (lf 8658034801) (lf 102264245534736))) (node (node (node (lf 4630585349) (lf 85769960718364) (lf 4630585349) (lf 4630585349)) (node (lf 2007229) (lf 111057050353700) (lf 2007229) (lf 2007229)) (node (lf 1925349) (lf 9002812825677532119052) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 13892968591) (lf 12482773050) (lf 13892968591) (lf 13892968591)) (node (lf 11953940559313576148996) (lf 1098983324385181746) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943791) (lf 118753161691172) (lf 16040943791) (lf 16040943791)) (lf 3506545)) (node (node (lf 14698111115) (lf 138553095848026) (lf 14698111115) (lf 14698111115)) (node (lf 13624713357) (lf 1004423677276291154) (lf 13624713357) (lf 13624713357)) (node (lf 16846250171) (lf 9002983978956046925866) (lf 16846250171) (lf 16846250171)) (lf 102265520652346)) (node (node (lf 417827) (lf 882810539720867852) (lf 417827) (lf 417827)) (node (lf 119311441748119) (lf 891816085010481160) (lf 119311441748119) (lf 119311441748119)) (lf 3178761) (lf 138548129792016))) (node (node (node (lf 4765048839) (lf 442412) (lf 4765048839) (lf 4765048839)) (node (lf 103916399648939) (lf 134155384815652) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 9002956940865608237068) (lf 7047258149) (lf 7047258149)) (lf 3260743)) (node (node (lf 5570453523) (lf 13825065024) (lf 5570453523) (lf 5570453523)) (node (lf 127008023109831) (lf 891820484734795844) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577896691) (lf 990895278289027108) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 88521223348365) (lf 81370235961352) (lf 88521223348365) (lf 88521223348365)) (node (lf 1071978770998018190) (lf 120953259155548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549821) (lf 8117540273311982485564) (lf 16980549821) (lf 16980549821)) (lf 1135020366734786638)) (node (node (lf 32438613270539) (lf 105012756545548) (lf 32438613270539) (lf 32438613270539)) (node (lf 66526426865737) (lf 972888576092618760) (lf 66526426865737) (lf 66526426865737)) (lf 3490073) (lf 102258876825624))) (node (node (node (lf 11476787339) (lf 688172) (lf 11476787339) (lf 11476787339)) (node (lf 35738221912093) (lf 120959097602086) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642341) (lf 6936741465019331723284) (lf 66528037642341) (lf 66528037642341)) (lf 3293523)) (node (node (lf 10537312403) (lf 109959216529480) (lf 10537312403) (lf 10537312403)) (node (lf 7047028805) (lf 1098986074036666436) (lf 7047028805) (lf 7047028805)) (node (lf 16980549875) (lf 118754235842596) (lf 16980549875) (lf 16980549875)) (lf 10939924496)) (node (node (lf 221207) (lf 111057050353672) (lf 221207) (lf 221207)) (node (lf 1089990970954113218) (lf 81366276538376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2105583) (lf 945864780378947654) (lf 2105583) (lf 2105583)) (lf 981863889643962384)) (node (node (lf 1351112876580175884) (lf 1004410478975811604) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 9224371956933029675210) (lf 7748299120674179547148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260709) (lf 14362001432)))) (node (node (node (node (lf 1204357) (lf 900805692213428252) (lf 1204357) (lf 1204357)) (node (lf 11289920815357025861650) (lf 14965588004) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778319) (lf 972854491231862796) (lf 778319) (lf 778319)) (lf 3277107)) (node (node (lf 702640716170477700) (lf 5637668918) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1441222253865320480) (lf 860290894866645042) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 2072817) (lf 8117513229723985657876) (lf 2072817) (lf 2072817)) (lf 3309923)) (node (node (lf 6107144219) (lf 14630469716) (lf 6107144219) (lf 6107144219)) (node (lf 12175328513094792527882) (lf 990902975072010314) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389615675) (lf 6936777505910978658346) (lf 8389615675) (lf 8389615675)) (lf 113260637044780)) (node (node (lf 2214830105) (lf 105012755988492) (lf 2214830105) (lf 2214830105)) (node (lf 64327403610133) (lf 134148203511816) (lf 64327403610133) (lf 64327403610133)) (lf 17249042672) (lf 109960827043856))) (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (node (lf 30239992635415) (lf 122609640030244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990887) (lf 7969840193544191967244) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 1140957193) (lf 113262180548666) (lf 1140957193) (lf 1140957193)) (node (lf 13490495621) (lf 1004413780195098684) (lf 13490495621) (lf 13490495621)) (node (lf 8855513644349823500462) (lf 882798990016725028) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342709)) (node (node (lf 33537319477269) (lf 122605479125012) (lf 33537319477269) (lf 33537319477269)) (node (lf 1810629) (lf 1098993770618060882) (lf 1810629) (lf 1810629)) (node (lf 14020102025499227619420) (lf 1098976173398753330) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1135009371618508858)) (node (node (lf 1315106069726666786) (lf 909832137485139980) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 118211661586583) (lf 990895278289027080) (lf 118211661586583) (lf 118211661586583)) (lf 3326217) (lf 85767544340504))) (node (node (node (lf 13745036271623) (lf 12482723884) (lf 13745036271623) (lf 13745036271623)) (node (lf 7010609527555859234970) (lf 105015977410598) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2007269) (lf 9003001976861882023948) (lf 2007269) (lf 2007269)) (lf 3195211)) (node (node (lf 14161191059) (lf 8053751872) (lf 14161191059) (lf 14161191059)) (node (lf 8486430125394151096454) (lf 1004413780731969604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577880275) (lf 972885277557686308) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 121506572181645) (lf 12818104328) (lf 121506572181645) (lf 121506572181645)) (node (lf 7583899665) (lf 134153237332072) (lf 7583899665) (lf 7583899665)) (node (lf 1056891) (lf 9003002003250161090620) (lf 1056891) (lf 1056891)) (lf 138549404860500)) (node (node (lf 102816082649227) (lf 1098955282677751820) (lf 102816082649227) (lf 102816082649227)) (node (lf 12691900403601495457864) (lf 115455700910088) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3391773) (lf 5637668888))) (node (node (node (lf 7453250302387237781643) (lf 983084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11658900734477227884572) (lf 134148203995174) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925227) (lf 9002812830075578630164) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 1677910035) (lf 119860189937736) (lf 1677910035) (lf 1677910035)) (node (lf 57729259970569) (lf 909835982755938374) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 134148204068900) (lf 8121147447) (lf 8121147447)) (lf 119857706909720)) (node (node (lf 86441664369572614215221262) (lf 122609640030216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206034056095482002) (lf 882786895388639240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056431) (lf 9002984000946279481426) (lf 2056431) (lf 2056431)) (lf 7379400270195359711248)) (node (node (lf 11142328850567594852390) (lf 1004413777510744084) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956382669815962) (lf 9002677717688710758412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559) (lf 16912449560)))) (node (node (node (node (lf 1204363) (lf 1134992876326354972) (lf 1204363) (lf 1204363)) (node (lf 1089973376418857106) (lf 105015306240036) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 843877) (lf 7231889365801174908940) (lf 843877) (lf 843877)) (lf 3424567)) (node (node (lf 5301985295) (lf 13422362678) (lf 5301985295) (lf 5301985295)) (node (lf 680003) (lf 945860937054306354) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 972858890352525332) (lf 7584210991) (lf 7584210991)) (lf 3260777)) (node (node (lf 85232590957988797898440714) (lf 16912449620) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15772278987) (lf 122609103339594) (lf 15772278987) (lf 15772278987)) (node (lf 8255135803) (lf 7453331375972059414570) (lf 8255135803) (lf 8255135803)) (lf 8053612588)) (node (node (lf 4362346521) (lf 76972189597708) (lf 4362346521) (lf 4362346521)) (node (lf 64327135043605) (lf 909820588183601160) (lf 64327135043605) (lf 64327135043605)) (lf 3219847) (lf 113259361976336))) (node (node (node (lf 13221601413) (lf 1134992876326813724) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503480342) (lf 120959097602084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925315) (lf 7748515293456293724172) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 87970662170764) (lf 119859250413626) (lf 87970662170764) (lf 87970662170764)) (node (lf 98531217785703672605851654) (lf 972880879981101116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974511) (lf 93465468026916) (lf 1974511) (lf 1974511)) (lf 3424633)) (node (node (lf 51131384569877) (lf 118760074371160) (lf 51131384569877) (lf 51131384569877)) (node (lf 120959836651660) (lf 1004423677678944344) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980599029) (lf 9002893916859104002108) (lf 16980599029) (lf 16980599029)) (lf 1335360)) (node (node (lf 30239724199943) (lf 945832893937762316) (lf 30239724199943) (lf 30239724199943)) (node (lf 9076798002144061472918) (lf 945863679390810120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326221) (lf 4295327768))) (node (node (node (lf 1138699) (lf 5637668908) (lf 1138699) (lf 1138699)) (node (lf 9224227823600260169882) (lf 108864469516326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 945837291111481364) (lf 7449944167) (lf 7449944167)) (lf 3178833)) (node (node (lf 14161240211) (lf 983104) (lf 14161240211) (lf 14161240211)) (node (lf 4899528773) (lf 972885278027612228) (lf 4899528773) (lf 4899528773)) (node (lf 16309182643) (lf 909835981346619428) (lf 16309182643) (lf 16309182643)) (lf 3539327)) (node (node (lf 8117288054694580748428) (lf 105015977410568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033618231379) (lf 76968229961736) (lf 50033618231379) (lf 50033618231379)) (node (lf 1007735) (lf 945863680867319876) (lf 1007735) (lf 1007735)) (lf 1135026963804553306)) (node (node (lf 1053944578863022218) (lf 105013292875796) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14564376776) (lf 1098999263142838280) (lf 14564376776) (lf 14564376776)) (lf 3359007) (lf 963880277192015896))) (node (node (node (lf 24740957888517) (lf 11677384750) (lf 24740957888517) (lf 24740957888517)) (node (lf 16980091037) (lf 1004406082405629994) (lf 16980091037) (lf 16980091037)) (node (lf 1958123) (lf 7969840197942238478356) (lf 1958123) (lf 1958123)) (lf 3277145)) (node (node (lf 3691175955) (lf 138551887888456) (lf 3691175955) (lf 3691175955)) (node (lf 119310502125765) (lf 990900776048754758) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805928259798) (lf 1098976173398310950) (lf 135805928259798) (lf 135805928259798)) (lf 89620667170844)) (node (node (lf 1564833) (lf 120959097602056) (lf 1564833) (lf 1564833)) (node (lf 48933972369429) (lf 972858889278226440) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023615) (lf 990910672257384536) (lf 2023615) (lf 2023615)) (lf 85771570872336)) (node (node (lf 16040452267) (lf 972858889748545556) (lf 16040452267) (lf 16040452267)) (node (lf 68725718605853) (lf 891789696731217932) (lf 68725718605853) (lf 68725718605853)) (lf 3162411) (lf 900805692213264412))))) (node (node (node (node (node (lf 155653) (lf 10469425180) (lf 155653) (lf 155653)) (node (lf 16107552912) (lf 105013293416468) (lf 16107552912) (lf 16107552912)) (node (lf 14832853149) (lf 76972793561100) (lf 14832853149) (lf 14832853149)) (lf 3457325)) (node (node (lf 9887652997285959254020) (lf 113261375242286) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516151) (lf 972882534281707562) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 7969876226739257507860) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 117657878806662) (lf 117661569302606) (lf 117657878806662) (lf 117657878806662)) (node (lf 14497161414) (lf 945866985240674378) (lf 14497161414) (lf 14497161414)) (node (lf 13872528070710259515496) (lf 103361072824358) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1134996726765027356)) (node (node (lf 1826971) (lf 14966128648) (lf 1826971) (lf 1826971)) (node (lf 46734814781461) (lf 93461307228168) (lf 46734814781461) (lf 46734814781461)) (lf 8658067577) (lf 79172890624016))) (node (node (node (lf 872488965) (lf 113260167282716) (lf 872488965) (lf 872488965)) (node (lf 16443220147) (lf 122608700391460) (lf 16443220147) (lf 16443220147)) (node (lf 876579) (lf 9002776796880513089548) (lf 876579) (lf 876579)) (lf 3522875)) (node (node (lf 13892706443) (lf 16912449590) (lf 13892706443) (lf 13892706443)) (node (lf 1613893) (lf 1004423675128807474) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 93461307244580) (lf 16175194343) (lf 16175194343)) (lf 3441009)) (node (node (lf 12550627475) (lf 138552827412566) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 1004421478253002834) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315739) (lf 8117459198623085019178) (lf 16846315739) (lf 16846315739)) (lf 117658683621430)) (node (node (lf 303139) (lf 1004400582834143244) (lf 303139) (lf 303139)) (node (lf 103367511432038939215052822) (lf 990889780730806280) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3318163) (lf 119856431841296))) (node (node (node (lf 4764803079) (lf 102258474139692) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558541550665770) (lf 14966128676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 5570207763) (lf 13422362688) (lf 5570207763) (lf 5570207763)) (node (lf 127008023060679) (lf 122608163815484) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 891816085010481188) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 86322065875085) (lf 76972189384712) (lf 86322065875085) (lf 86322065875085)) (node (lf 1071978770998051014) (lf 1098997064119607384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249050845) (lf 8117477222917199183932) (lf 17249050845) (lf 17249050845)) (lf 981897979403911246)) (node (node (lf 32438747504683) (lf 990896930777956364) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426882121) (lf 972886377069330440) (lf 66526426882121) (lf 66526426882121)) (lf 3293461) (lf 11677319192))) (node (node (node (lf 2885902347) (lf 109959216431148) (lf 2885902347) (lf 2885902347)) (node (lf 33539064438813) (lf 122609640030246) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 882786895388786708) (lf 16040911047) (lf 16040911047)) (lf 3195219)) (node (node (lf 10182728842672787832836) (lf 963880277192114248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 57730333745223) (lf 107764958167108) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528306045013) (lf 990907372917112868) (lf 66528306045013) (lf 66528306045013)) (lf 138549404860483)) (node (node (lf 270363) (lf 108864469516296) (lf 270363) (lf 270363)) (node (lf 133605361377491) (lf 891789696731021320) (lf 133605361377491) (lf 133605361377491)) (node (lf 115457138689183988937637950) (lf 9003002007648207601732) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 702640708586242064)) (node (node (lf 33538124849165) (lf 860290892853379092) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608357357961242) (lf 6567707499954620760076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178789) (lf 688152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265050841116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289668611578869858322) (lf 1098959680724262932) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1826911) (lf 882782497342275596) (lf 1826911) (lf 1826911)) (lf 3162419)) (node (node (lf 9731940485) (lf 138550143057966) (lf 9731940485) (lf 9731940485)) (node (lf 1441187619047702560) (lf 1004423674591936554) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 2072811) (lf 8117459186528457113620) (lf 2072811) (lf 2072811)) (lf 3162467)) (node (node (lf 10330573015638421454856) (lf 138552290541646) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 58829174300683) (lf 972888576562495562) (lf 58829174300683) (lf 58829174300683)) (node (lf 13872528070710125199448) (lf 1098986069003108390) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 102259078152236)) (node (node (lf 1826959) (lf 860268902083624972) (lf 1826959) (lf 1826959)) (node (lf 51133264076821) (lf 111055640756232) (lf 51133264076821) (lf 51133264076821)) (lf 8658034753) (lf 79170474868752))) (node (node (node (lf 1409392645) (lf 1134992876326518812) (lf 1409392645) (lf 1409392645)) (node (lf 2007189) (lf 122609103093796) (lf 2007189) (lf 2007189)) (node (lf 1990885) (lf 7231970430594467725324) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 7600842263877932630150) (lf 102262634971194) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97926681115941660810297348) (lf 882810542942093372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911055) (lf 120952453382180) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 14698373275) (lf 16107110512) (lf 14698373275) (lf 14698373275)) (node (lf 1810635) (lf 115461539561554) (lf 1810635) (lf 1810635)) (node (lf 16846119099) (lf 990885383489945642) (lf 16846119099) (lf 16846119099)) (lf 927843788759089210)) (node (node (lf 1400995) (lf 882782499154460684) (lf 1400995) (lf 1400995)) (node (lf 135804250415303) (lf 909830483788398600) (lf 135804250415303) (lf 135804250415303)) (lf 3211529) (lf 85764859985944))) (node (node (node (lf 13355835527) (lf 102258876825644) (lf 13355835527) (lf 13355835527)) (node (lf 103916399583387) (lf 105014769303590) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 8117540246923703418892) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 10134659219) (lf 117653516222528) (lf 10134659219) (lf 10134659219)) (node (lf 118211393151111) (lf 1004411581708681284) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846332147) (lf 103361072824356) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 121506840682645) (lf 122605478772744) (lf 121506840682645) (lf 121506840682645)) (node (lf 7583948873) (lf 122610311299164) (lf 7583948873) (lf 7583948873)) (node (lf 139104664395965) (lf 972880880585080892) (lf 139104664395965) (lf 139104664395965)) (lf 119857706909780)) (node (node (lf 58827831877675) (lf 76972794044428) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972287513) (lf 111057654333448) (lf 48933972287513) (lf 48933972287513)) (lf 3522841) (lf 12482723864))) (node (node (node (lf 11476885643) (lf 14362001452) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311917) (lf 122610311200806) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642313) (lf 7969759133148945661972) (lf 66528037642313) (lf 66528037642313)) (lf 3342675)) (node (node (lf 10537312389) (lf 1135017065582329928) (lf 10537312389) (lf 10537312389)) (node (lf 4899512329) (lf 1098986069003329604) (lf 4899512329) (lf 4899512329)) (node (lf 16980549861) (lf 1098997064119549988) (lf 16980549861) (lf 16980549861)) (lf 1134996725959720976)) (node (node (lf 221199) (lf 122609103093768) (lf 221199) (lf 221199)) (node (lf 981902380672499858) (lf 765693303332175880) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105567) (lf 972886378143219782) (lf 2105567) (lf 2105567)) (lf 9663873040)) (node (node (lf 1433647) (lf 1004411578487455764) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 7969660049559096819724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861) (lf 14630469656)))) (node (node (node (node (lf 1335429) (lf 85767544635420) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 105014769303588) (lf 12550824083) (lf 12550824083)) (node (lf 1827035) (lf 76972793577484) (lf 1827035) (lf 1827035)) (lf 3309875)) (node (node (lf 3154255887) (lf 524342) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 882810542271004722) (lf 565315) (lf 565315)) (node (lf 2072805) (lf 945837292588253204) (lf 2072805) (lf 2072805)) (lf 3342691)) (node (node (lf 3959644179) (lf 119854821228628) (lf 3959644179) (lf 3959644179)) (node (lf 12175328519691862294538) (lf 1004423676739420234) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332411) (lf 9002812842170206535722) (lf 8255332411) (lf 8255332411)) (lf 10939433004)) (node (node (lf 2214830097) (lf 76972189581324) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 103358119854088) (lf 64327672045637) (lf 64327672045637)) (lf 3162371) (lf 927820693713305616))) (node (node (node (lf 4630683653) (lf 10469965852) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258023) (lf 118760074313764) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892547) (lf 8117414146134136815628) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 10035172900632860393480) (lf 12482936890) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1026930679425286276) (lf 945859282216828988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974385) (lf 945849385739436068) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 51129505521677) (lf 12818571302) (lf 51129505521677) (lf 51129505521677)) (node (lf 14832672909) (lf 1099000918718709842) (lf 14832672909) (lf 14832672909)) (node (lf 14020102025499227619388) (lf 7969876248729490063420) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 113260637044800)) (node (node (lf 10773348923200854310916) (lf 909804096918732812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9076798002144061571270) (lf 103361072824328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301) (lf 10469212184))) (node (node (node (lf 40133852274697) (lf 102262634922028) (lf 40133852274697) (lf 40133852274697)) (node (lf 9224227824150620029098) (lf 122608163455014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876165) (lf 1098955282677825548) (lf 1876165) (lf 1876165)) (lf 3244363)) (node (node (lf 12013723795) (lf 138546787287104) (lf 12013723795) (lf 12013723795)) (node (lf 8486466154191170060422) (lf 945863686705791044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880243) (lf 990899676335603748) (lf 16577880243) (lf 16577880243)) (lf 3383707)) (node (node (lf 121508719730837) (lf 14965587976) (lf 121508719730837) (lf 121508719730837)) (node (lf 184725470298184) (lf 134148204068959) (lf 184725470298184) (lf 184725470298184)) (node (lf 1056887) (lf 891820485338775620) (lf 1056887) (lf 1056887)) (lf 14362632278)) (node (node (lf 837765199679471754) (lf 1099000914021089292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564376776) (lf 1098993765584617480) (lf 14564376776) (lf 14564376776)) (lf 3473693) (lf 524312))) (node (node (node (lf 1155085) (lf 16912449580) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 134155384815654) (lf 12685107357) (lf 12685107357)) (node (lf 7449960523) (lf 7231970434992514236436) (lf 7449960523) (lf 7449960523)) (lf 3178841)) (node (node (lf 1677910023) (lf 9298140907827865796680) (lf 1677910023) (lf 1677910023)) (node (lf 7047159881) (lf 945864786217418822) (lf 7047159881) (lf 7047159881)) (node (lf 7986667575) (lf 846770192460890150) (lf 7986667575) (lf 7986667575)) (lf 1335320)) (node (node (lf 1319067) (lf 118760074313736) (lf 1319067) (lf 1319067)) (node (lf 51133264076883) (lf 891794094777597960) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056415) (lf 990907373722501202) (lf 2056415) (lf 2056415)) (lf 702640712344371216)) (node (node (lf 11142328850567594852366) (lf 945837291984273428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 76968364376076) (lf 1810525) (lf 1810525)) (lf 3227943) (lf 85765531205660)))) (node (node (node (node (lf 1335435) (lf 900805693018800156) (lf 1335435) (lf 1335435)) (node (lf 1548467) (lf 105015977410596) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 7748398199865981878284) (lf 942181) (lf 942181)) (lf 3506487)) (node (node (lf 9731956875) (lf 117653516222518) (lf 9731956875) (lf 9731956875)) (node (lf 1614019) (lf 972882534818578482) (lf 1614019) (lf 1614019)) (node (lf 7449960495) (lf 9002983966861419020308) (lf 7449960495) (lf 7449960495)) (lf 3309929)) (node (node (lf 10537361555) (lf 138546787582036) (lf 10537361555) (lf 10537361555)) (node (lf 13893197963) (lf 1098989367538212938) (lf 13893197963) (lf 13893197963)) (node (lf 16980599027) (lf 7969840210036866383914) (lf 16980599027) (lf 16980599027)) (lf 138549404860460)) (node (node (lf 4362346513) (lf 122604942049292) (lf 4362346513) (lf 4362346513)) (node (lf 1761367) (lf 972870983906312200) (lf 1761367) (lf 1761367)) (lf 3227907) (lf 981863889644453904))) (node (node (node (lf 13221666949) (lf 95661135872044) (lf 13221666949) (lf 13221666949)) (node (lf 1531963) (lf 120952655151140) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 9002893890470824935436) (lf 1925283) (lf 1925283)) (lf 3227973)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (node (lf 98531217821732469624815622) (lf 1004421476776607804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2105585) (lf 1098971775351734308) (lf 2105585) (lf 2105585)) (lf 3449251)) (node (node (lf 51131384569869) (lf 120959097626716) (lf 51131384569869) (lf 51131384569869)) (node (lf 5302214727) (lf 118760074444888) (lf 5302214727) (lf 5302214727)) (node (lf 16980599005) (lf 8117459208518689669180) (lf 16980599005) (lf 16980599005)) (lf 138549404860480)) (node (node (lf 56628540203047) (lf 1004418175020449804) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076798001593970114710) (lf 972885277557686280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457297) (lf 109955994976280))) (node (node (node (lf 2885787659) (lf 524332) (lf 2885787659) (lf 2885787659)) (node (lf 1548349) (lf 122608834625574) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 972858889278357524) (lf 7986815079) (lf 7986815079)) (lf 3211601)) (node (node (lf 14161436819) (lf 16912449600) (lf 14161436819) (lf 14161436819)) (node (lf 57729259987013) (lf 1004421477313478724) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056519836713138) (lf 990900775847247908) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620667195420)) (node (node (lf 8117414157133615939732) (lf 122608163454984) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 102158438020456222141603906) (lf 76968364179464) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1007727) (lf 9002956971651933814852) (lf 1007727) (lf 1007727)) (lf 16107462768)) (node (node (lf 8633913991695749628042) (lf 122605478920212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1777864) (lf 134148204068872) (lf 1777864) (lf 1777864)) (lf 3408159) (lf 13422362648))) (node (node (node (lf 80999653353768227677749252) (lf 11677466670) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 138551150198940) (lf 882810541734133802) (lf 138551150198940) (lf 138551150198940)) (node (lf 2056427) (lf 8117414150532183326740) (lf 2056427) (lf 2056427)) (lf 3342681)) (node (node (lf 3691175943) (lf 1135017065582624840) (lf 3691175943) (lf 3691175943)) (node (lf 118760746303684) (lf 1004423676470984774) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528440393833) (lf 882808885621522470) (lf 66528440393833) (lf 66528440393833)) (lf 927831143905607708)) (node (node (lf 1826977) (lf 120952655151112) (lf 1826977) (lf 1826977)) (node (lf 51132995625029) (lf 990873288056143880) (lf 51132995625029) (lf 51132995625029)) (node (lf 1958111) (lf 9003002018643323879512) (lf 1958111) (lf 1958111)) (lf 79168461438992)) (node (node (lf 1071961176664260750) (lf 1004421474092253204) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 909804095509135372) (lf 68725718556701) (lf 68725718556701)) (lf 3244331) (lf 10469343260))))) (node (node (node (node (node (lf 286725) (lf 837755296893321244) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 81370840555540) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 1098955282677268492) (lf 139103053766813) (lf 139103053766813)) (lf 3359023)) (node (node (lf 9887652997286160605188) (lf 11677630510) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 516143) (lf 972870984376451114) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 8117450179329202356244) (lf 15772246187) (lf 15772246187)) (lf 3277149)) (node (node (lf 18143619751945) (lf 119860592590926) (lf 18143619751945) (lf 18143619751945)) (node (lf 14497161412) (lf 945866978798223434) (lf 14497161412) (lf 14497161412)) (node (lf 13872528070710259515480) (lf 1098981670956531750) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 95662008287276)) (node (node (lf 1237135) (lf 134153237331976) (lf 1237135) (lf 1237135)) (node (lf 64327135158293) (lf 103358119837704) (lf 64327135158293) (lf 64327135158293)) (lf 8658067569) (lf 1134986279256424464))) (node (node (node (lf 1409359877) (lf 963856087936303132) (lf 1409359877) (lf 1409359877)) (node (lf 16443138197) (lf 108858027065380) (lf 16443138197) (lf 16443138197)) (node (lf 106994141370981130044981282) (lf 6936777489418304241676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277117)) (node (node (lf 11745222791) (lf 900822184887844922) (lf 11745222791) (lf 11745222791)) (node (lf 11953940565910847266882) (lf 105015306682418) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175194319) (lf 103358119854116) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 14698111123) (lf 131956025983066) (lf 14698111123) (lf 14698111123)) (node (lf 14832722117) (lf 990907379560972370) (lf 14832722117) (lf 14832722117)) (node (lf 16846315707) (lf 8117540263416377835562) (lf 16846315707) (lf 16846315707)) (lf 1335350)) (node (node (lf 319523) (lf 860290892316508172) (lf 319523) (lf 319523)) (node (lf 119311441748167) (lf 1098976173398310920) (lf 119311441748167) (lf 119311441748167)) (lf 3326211) (lf 131951059927056))) (node (node (node (lf 2617368583) (lf 4295409708) (lf 2617368583) (lf 2617368583)) (node (lf 94905178124558541550665754) (lf 134153237332004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 7969939272735994298380) (lf 7852597349) (lf 7852597349)) (lf 3211591)) (node (node (lf 3422740499) (lf 109959216431168) (lf 3422740499) (lf 3422740499)) (node (lf 118210990497927) (lf 1098983325056270396) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255332403) (lf 909830483788398628) (lf 8255332403) (lf 8255332403)) (lf 3219847)) (node (node (lf 121506572230805) (lf 122604941836296) (lf 121506572230805) (lf 121506572230805)) (node (lf 999912930287337614) (lf 1099000919121363032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17249050813) (lf 7969939299124273365052) (lf 17249050813) (lf 17249050813)) (lf 13825761358)) (node (node (lf 25841543503883) (lf 990868890211549196) (lf 25841543503883) (lf 25841543503883)) (node (lf 48934106505241) (lf 108858631045128) (lf 48934106505241) (lf 48934106505241)) (lf 3326229) (lf 109955995058200))) (node (node (node (lf 5033517067) (lf 1135017065582231596) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860077) (lf 118760074313766) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 945837291111497748) (lf 16577781959) (lf 16577781959)) (lf 3227987)) (node (node (lf 10182981044251920580612) (lf 981894675970031688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 57729259986953) (lf 107759119622212) (lf 57729259986953) (lf 57729259986953)) (node (lf 13724918087124272316500) (lf 1098993765584617508) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 734172510832263184)) (node (node (lf 270351) (lf 108858027065352) (lf 270351) (lf 270351)) (node (lf 120410953375891) (lf 972854491231649800) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105595) (lf 1098986069003403332) (lf 2105595) (lf 2105595)) (lf 79167790186512)) (node (node (lf 1351112876580225060) (lf 882810540257738772) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 104576584825608357357895706) (lf 6936642381429482881036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195173) (lf 8053751832)))) (node (node (node (node (lf 1106053) (lf 837755300651417628) (lf 1106053) (lf 1106053)) (node (lf 11289920815357227327522) (lf 1099000914557960212) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 778331) (lf 891789696731234316) (lf 778331) (lf 778331)) (lf 3195187)) (node (node (lf 10537279629) (lf 12482723894) (lf 10537279629) (lf 10537279629)) (node (lf 11806492703664705601568) (lf 105014769811498) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980517093) (lf 7969903248337021779988) (lf 16980517093) (lf 16980517093)) (lf 3195235)) (node (node (lf 1269787) (lf 14362001492) (lf 1269787) (lf 1269787)) (node (lf 12175328519692063694914) (lf 1004421477716131914) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2056315) (lf 1098993765584617510) (lf 2056315) (lf 2056315)) (lf 10939269164)) (node (node (lf 8191210140627507527822) (lf 666609717040283660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327403610181) (lf 118753161674760) (lf 64327403610181) (lf 64327403610181)) (lf 8657969217) (lf 9664200720))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (node (lf 16443220117) (lf 115461539381284) (lf 16443220117) (lf 16443220117)) (node (lf 1876131) (lf 7305757406889440149516) (lf 1876131) (lf 1876131)) (lf 3440961)) (node (node (lf 1187857) (lf 1135009369000771642) (lf 1187857) (lf 1187857)) (node (lf 11953940565910645915652) (lf 1004410481660166204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 6979633188) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (node (lf 14832722061) (lf 115455701016658) (lf 14832722061) (lf 14832722061)) (node (lf 2072701) (lf 9003001993354556440618) (lf 2072701) (lf 2072701)) (lf 981886984287633466)) (node (node (lf 1466531) (lf 1004410478438940684) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 945859281344233480) (lf 119311441649815) (lf 119311441649815)) (lf 3227913) (lf 85766202163224))) (node (node (node (lf 13355901063) (lf 900822184887795756) (lf 13355901063) (lf 13355901063)) (node (lf 138001394393259) (lf 105015306240038) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 972854492306014220) (lf 7852564517) (lf 7852564517)) (lf 3342663)) (node (node (lf 10403094675) (lf 119852807913536) (lf 10403094675) (lf 10403094675)) (node (lf 8486466157489772093634) (lf 909834889686761540) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443662547) (lf 1098981670956531748) (lf 16443662547) (lf 16443662547)) (lf 3441021)) (node (node (lf 121508719763613) (lf 12818087944) (lf 121508719763613) (lf 121508719763613)) (node (lf 5302198289) (lf 1098999268176199772) (lf 5302198289) (lf 5302198289)) (node (lf 16980353213) (lf 9002983988851651575868) (lf 16980353213) (lf 16980353213)) (lf 1335380)) (node (node (lf 90068884532267570048622626) (lf 122604942589964) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 66526426865689) (lf 1098989367538040840) (lf 66526426865689) (lf 66526426865689)) (lf 3162395) (lf 102262634922008))) (node (node (node (lf 13624369291) (lf 14630469676) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311901) (lf 12818645030) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282160193960349040712) (lf 8117333085738890510356) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424599)) (node (node (lf 85771907383428) (lf 117661166649416) (lf 85771907383428) (lf 85771907383428)) (node (lf 57730333745221) (lf 1099000917779185732) (lf 57730333745221) (lf 57730333745221)) (node (lf 138554908754148) (lf 120953259130916) (lf 138554908754148) (lf 138554908754148)) (lf 4496654360)) (node (node (lf 778267) (lf 115461539381256) (lf 778267) (lf 778267)) (node (lf 1089988771729391762) (lf 801722100888010760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105535) (lf 1098987168515031110) (lf 2105535) (lf 2105535)) (lf 702640709660016656)) (node (node (lf 25841409253391) (lf 909832138022010900) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675162) (lf 8117234002149041668108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326245) (lf 16107044888)))) (node (node (node (node (lf 1138823) (lf 10469507100) (lf 1138823) (lf 1138823)) (node (lf 16308986035) (lf 93464864047140) (lf 16308986035) (lf 16308986035)) (node (lf 1827031) (lf 1098955282677284876) (lf 1827031) (lf 1827031)) (lf 3326259)) (node (node (lf 3154239499) (lf 138546787123254) (lf 3154239499) (lf 3154239499)) (node (lf 581699) (lf 1004410480989077554) (lf 581699) (lf 581699)) (node (lf 138554573144292) (lf 9002956945263654748180) (lf 138554573144292) (lf 138554573144292)) (lf 3178857)) (node (node (lf 3959644171) (lf 16107044948) (lf 3959644171) (lf 3959644171)) (node (lf 99740291233317385788735498) (lf 111063493050442) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266907) (lf 7231970447087142141994) (lf 8255266907) (lf 8255266907)) (lf 119857706909740)) (node (node (lf 4362346525) (lf 122604942032908) (lf 4362346525) (lf 4362346525)) (node (lf 51132995510293) (lf 846770192460890120) (lf 51132995510293) (lf 51132995510293)) (lf 3187075) (lf 7896134284241535614992))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 118753631862820) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892515) (lf 846753702739410956) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 9731956877) (lf 1135009369000935482) (lf 9731956877) (lf 9731956877)) (node (lf 1630279) (lf 1004418178241675324) (lf 1630279) (lf 1630279)) (node (lf 8657969257) (lf 972870983906312228) (lf 8657969257) (lf 8657969257)) (lf 3375481)) (node (node (lf 33537050976269) (lf 107764958093380) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613965) (lf 990910678095855704) (lf 1613965) (lf 1613965)) (node (lf 114852675792889672658288700) (lf 8117450201319434911804) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 10939433024)) (node (node (lf 1315106069256880132) (lf 1004413776973873164) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8191327264458147414166) (lf 1098981670956531720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685) (lf 1134992876326060056))) (node (node (node (lf 9740205138888510980100) (lf 1135009369000722476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9224227824150620029082) (lf 107764957872166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547845) (lf 846758097832935444) (lf 16443547845) (lf 16443547845)) (lf 3260747)) (node (node (lf 14161207443) (lf 14630469696) (lf 14161207443) (lf 14161207443)) (node (lf 8486466157489704943750) (lf 945863680263340100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 107759119400996) (lf 16846315731) (lf 16846315731)) (lf 3441023)) (node (node (lf 121508719730829) (lf 105014769303560) (lf 121508719730829) (lf 121508719730829)) (node (lf 184723188547600) (lf 134155384815720) (lf 184723188547600) (lf 184723188547600)) (node (lf 1056879) (lf 7969939303522319876164) (lf 1056879) (lf 1056879)) (lf 14631067738)) (node (node (lf 1053944579064422562) (lf 105013292859412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1777878) (lf 990910671452045320) (lf 1777878) (lf 1777878)) (lf 3490077) (lf 138546787123224))) (node (node (node (lf 24740152582149) (lf 131949449314348) (lf 24740152582149) (lf 24740152582149)) (node (lf 16980091067) (lf 860285396771553322) (lf 16980091067) (lf 16980091067)) (node (lf 8255266891) (lf 7305757411287486660628) (lf 8255266891) (lf 8255266891)) (lf 3211609)) (node (node (lf 3691192343) (lf 131954818023496) (lf 3691192343) (lf 3691192343)) (node (lf 5973286921) (lf 1004418178912763974) (lf 5973286921) (lf 5973286921)) (node (lf 16577880279) (lf 882798990016725030) (lf 16577880279) (lf 16577880279)) (lf 138549404860440)) (node (node (lf 1319063) (lf 118753631862792) (lf 1319063) (lf 1319063)) (node (lf 48933972369477) (lf 909808493555515400) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056383) (lf 9003002015344788996178) (lf 2056383) (lf 2056383)) (lf 7895909104260166680592)) (node (node (lf 11142328850567594819598) (lf 1004418175557320724) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605909) (lf 846753699786424332) (lf 68725718605909) (lf 68725718605909)) (lf 3309863) (lf 837755296490553372)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (node (lf 1466517) (lf 122608163455012) (lf 1466517) (lf 1466517)) (node (lf 876647) (lf 7969759128750899150860) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 9731956871) (lf 688182) (lf 9731956871) (lf 9731956871)) (node (lf 1630403) (lf 972875382422962226) (lf 1630403) (lf 1630403)) (node (lf 7449927727) (lf 990873288862040084) (lf 7449927727) (lf 7449927727)) (lf 3342697)) (node (node (lf 10537361547) (lf 119861129461846) (lf 10537361547) (lf 10537361547)) (node (lf 15772377291) (lf 1099000918181838922) (lf 15772377291) (lf 15772377291)) (node (lf 16980599019) (lf 8117414162626811232298) (lf 16980599019) (lf 16980599019)) (lf 95662008434734)) (node (node (lf 10805813393) (lf 860280996711710732) (lf 10805813393) (lf 10805813393)) (node (lf 48934106587207) (lf 990885382684229640) (lf 48934106587207) (lf 48934106587207)) (lf 3260675) (lf 9664364560))) (node (node (node (lf 107762072780933) (lf 837765192095219756) (lf 107762072780933) (lf 107762072780933)) (node (lf 33539064487979) (lf 122610311200804) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 891789699013197836) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 1543675923) (lf 12483231802) (lf 1543675923) (lf 1543675923)) (node (lf 118211393167559) (lf 990896933999181884) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990771) (lf 972875381952888868) (lf 1990771) (lf 1990771)) (lf 3473785)) (node (node (lf 85835946946058649289785356) (lf 14966128703) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 131405532717255) (lf 118754235899992) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980598973) (lf 891816087292264508) (lf 16980598973) (lf 16980598973)) (lf 13423108168)) (node (node (lf 10847144907794593103878) (lf 972882532268441612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777753) (lf 107759119400968) (lf 1777753) (lf 1777753)) (lf 3490065) (lf 360472))) (node (node (node (lf 5033271307) (lf 8053588012) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026797) (lf 111063492804646) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 990873288056274964) (lf 7047274567) (lf 7047274567)) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 138546787582016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5973286983) (lf 990899682979577924) (lf 5973286983) (lf 5973286983)) (node (lf 2007157) (lf 108858631045156) (lf 2007157) (lf 2007157)) (lf 113260637044803)) (node (node (lf 8117414157133615939724) (lf 107764957872136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102158438002440724053245970) (lf 765688905285599240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1007711) (lf 8117540277710028996676) (lf 1007711) (lf 1007711)) (lf 1335416)) (node (node (lf 33538124898341) (lf 860280997248581652) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794139) (lf 666609713080860684) (lf 1794139) (lf 1794139)) (lf 3440927) (lf 109959216431128))) (node (node (node (lf 9887580933094851559428) (lf 95665565204526) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564735) (lf 882798991828877354) (lf 1564735) (lf 1564735)) (node (lf 1925323) (lf 846758100785922068) (lf 1925323) (lf 1925323)) (lf 3440987)) (node (node (lf 5838921751) (lf 963883575726997582) (lf 5838921751) (lf 5838921751)) (node (lf 118760746303684) (lf 122608834904134) (lf 118760746303684) (lf 118760746303684)) (node (lf 70926621122665) (lf 891816085010481190) (lf 70926621122665) (lf 70926621122665)) (lf 89620667334684)) (node (node (lf 1269911) (lf 122610311200776) (lf 1269911) (lf 1269911)) (node (lf 64327672045651) (lf 81370839941128) (lf 64327672045651) (lf 64327672045651)) (node (lf 1958079) (lf 1098997064119681112) (lf 1958079) (lf 1958079)) (lf 900799095143497744)) (node (node (lf 1433745) (lf 990896931314827284) (lf 1433745) (lf 1433745)) (node (lf 1567320846287716436) (lf 945832893064970252) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3309867) (lf 85769960390684))))))
set_option maxRecDepth 524288 in
private def p20625 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e235ac3c91b351abe6338df2816b065405a46a980563752345c2871bb90a3e140828e8d1306946e84681852a370a31bc0331b4106e622781b8836f06940db4293806a36f2106c1ab041906c60d281b083eb0a0414941cf850e07d20d4c1a9039d07460d481d0862f0a6418b42b9852e0ae215ec297057908ee142823a8383069c0e041bf834e06fa0fbc28703ed0c4e14c8312848b0a0c12241f3850e07ca0d9c1a50365084e0d58212841f06ac107428d85020a32155c29505550a9e14a82a6855f0a54157435f85360d7a15dc29705750d7614d835c86c70a6c1b143e7881e0f9a2edc6370bb518d631b86348c4b18dc31245cd8c6e17320b9c68b02e5175e34585d68c531a2c34045bf8d1616fa2e5c68b0b950036314800c8bdf18a42f745bb8c5216ea2d9c6290b65185e31486168b471a242d145b98d1216e2335c6890cd51a9e35486a68c0b1aa4302466f8d7a19ba350c6cd0d95188636686208c071b34301468f8daa1a3a2d3c6d50b4d187e36a861e8c331b5430c46958d421aba343c6a10d0d19ee350867a8c4f1a8431346858d6a1a1232fc6b50cbd195635a86548b6b1ad42da46778d8e19da32ec6c70cb9178e36285e282371b1408d45958d8a1652331c6c50cc5159636d85648d271b642b246918dae1592347c6d30ac9109e34884268d1b1a3c21345e38d1a109a2f0c695084d177e349842682e717840b945db8bc605ca2e7c5df02e5169e2ed81728237173c08d400d8b4e00322d1c5a30019167e2cf800c8b3b167400645998b3200322cac5950019091e141824684930a0c12443e5881e0f921d0c41107410e8e20883a2874b10441d2431185320c4218ac29906290c3e14c830e86c30a6c1b04dff835a37fa6fbc2891bed37961448de49bdf0a8c6f74dd388f2374a6e2c4db1b89369614a8da49b770a5c6dd41fd851607f20eac1ad03a907660d681d883af06b40eb43eb882a0faa192c2a106490d1e20c8346868b10641a2434b88320d2a1b5c2a306d5096e144825a84ab0a2412a42538512094a0edc1ad03b50dce151837286db0a8c1b642d5853e0b521dec41707790eee20b83ba8773105c1dc421b835e086a0eec1ad03b90b5e14f82d685a70a7c16942cf853e0b3a168c29f05a10dc61518370876b105c1da43b7882e0eda701c4a71b110fce20a83f287df10541f743ed882a0fb21f8c41507e137a61518de89bb306b46ec45c98d7a17222eec5dd02e5380601a82ac9a1b1874338c68b0ce1186e35e861a98cb31946864dff83f201ac0ec4dfd8b8a1ac2684c489091e110a053c0a701460082156c2950559319e633837907260e3c6414c6798ce0e1c1c18c8498cf32441cd8d5686df0a8c1b74c6598ca319c1cd8d0898cb0e1c1c18c649bf7065c1308111028137e61c38d589ab70e6c1c38d5a8bb318dc2ec4df78a4609526fac3cf07821faa5b4cd6119360e5c6bd44a3894a128c22146bb8d7a1aea5accdf516d204ec09e8b5896d32df409b8b689beb2dc45b08139176537ce6458d6306f63572456cca11aca0e146bb436f89b60dba407c8ad1032203c12f87fe9a1f105c27c82c5077534366348d0f070a34326a4cc811a920e1469d436f81ba0dba6f8c3f9125122b6456885f04c2215212bc28904ad37be06983709bdb105c1eb4deb843600840e9812904b137a620a841706d508460d58210915b099413588ac9bcf0a8c069836e9bcb148c12b4de39bc6316c1be8c5e9bc70e5c1c28ce49bc30a8c1b74ddf8d3a16c634485b09bbb02540fb4259851209626edc2890a4609626ecc48700e2076a257c44908e112ae25784ab08850aa614a82a89baf0f4447743c787920f1c47c4dd585e6112415645878b0e14da6e9c1a900ce0742320c6890c8137460628033070e36846ce80e68b8b1a242e245c78c52171a6e7cdcf07320e045ea4dcf97a20e1c5ed4dcd8ae615d415f83449b97126c143809503e90a3e2c4828e9b930a7c20c841705ad1836362860c9b8f028405d4dc581ba0dca11cc285047116b62d6863a9b8700ac1554dc1853e013405582d69b7f18ac303c6d50c0d174e0bd818b0175147e36685d28a3b147c28e844286931064055834882c70a2429584a30b0105860b0817502c536f61cd80c301d106de22581b69b77118c02582bc9b7306d46dbc0571b6b179c2d6c6c70b5936ce0d285e5036d36c60d281b69b5f02cc04041b9834a077c0dc4dad812605140a5818e8b4b19042d28dab8bda06d22d0c5a10d5e13a26d4c5e50369194632886c50c71369e0a980ee9b4b113401a839b055d368e1c380c501d1368622781b89b3f03a46cec5eb0b871a842e14d9b81f213c4086850b1b33172c34586c09b2f01a40494d95819e03340c745f19b2a17c21a4c4b1069117e620c83488b5316a42fc464d8d121932322c6c50ca1165e2cb8644800f001c0008461037d365636286968bf71b142fd46998c8e194a334c5a10cd1166e2cd86988c27168430946478b36191a6c9c6550d6a199a15ac29d056917ce2f986c70c1d364636385f29b1f1b142f84d8d8c2217f635a85fc8b7b1aa42de4d8b8202040c0104d89882a0c641a4429185020a4205ac0790169361e0bb817f02bd36160bc818102bd06d60d281b49b0715bc2b3812104ad36066c08d83004a00a45ef4d839b022dac0178b589b03009c016803316b5) (ReplayFast.packedGroup 6 0x104c04d817292a7030c6ce445d898a117249ac44f16a51f0e2d185ec88b705442a84041942239bc0208a57066e0ca44cc8a5f0f86266422d81b114211f0e22d805f0bda16e404080b312a5116e5088e7f03c22932020ca11006e11443e18a6b0082276c49a839514e208bc5298e8108b524d6508887f806e114442dce0d055d1fe62f78db08f8728443e1833314ae114401b845b836a17b4320885b05550ae602f81cb8bda16e4042410788be0ae2020c107008229c41cd8a5707320ccc535404188b63a4c50880330082072c2f285ed0c1a17140728453045608845298a4f04c2084c25f8e9909dd187603384790629116e22d8a670212254a22dc22b14a63a041108a4f020e038c5088e670bd6189c22d8a6b072e0e0452b8a6308ae133c277852f1cda09ca22dca6f142208ac5298e811cce17942cb8953020e116c53183850c39116e52d83d6820f3a4c0e585e50c1a17ac34a8a11006617b42e280e901ce116c3fc810714e11fe602081971d1613a4273826f0b12294c148862f043a186c527823b0421041e0838a6b08a615243fc485b85d629ba3fcca1100663a4c0e585ed0b8a03a42f2860d008208ac1108a53149e13bc13084bf04251f0e50882891d0239fc5298a4d03c2266438fc54f02ae09f2083ca110066041c538844f1b62041c5388e8b1422113c74980330bda17ac2e286950e3d041e7498a110066072c2f685c501d204ec08341cb942200cc0e5845b9422112c53741cb9b622842083c22b14a501060e58a53008208ac538404188b629ac5088a6f089601040838033036a17ac34a85ed0b8a3a4c74583990e3f03a4274852f1d29116e22d861d8666295a22dc45b14e20104083839b10b5116e0e58a5308b6172e0ab82890a9b153413e445b88b6295c19989990082041c070817b030629ac0ad81390ff11176280839309cd116e4cc8a1114de112c0208107006606d42f685b90396294c73f8a4d051219046d28e7d14e204bc2a5827c839b04bc74641cb8082041c070817b030609740e5899902b204dc3fc41cb8396293c0208e828397072c1108a70839709745088a6f089601040838033036a17ac34a85ed0b8a038414484df1d1608c47488a631b460e1c27482691099041e4ed8229043e294c7428a4e81fb18742e5810a80833a0452980410452276a020ce93142200cc73f8a4d1d02294c537844b034a24d413f828b12a636c42f2860d045608745388a4f1d16084c10882410486072c0e281cd0e3e178c2ca87c310fe116c22e804101fa041c27f86d29d2b04bc144813b1d293a662a58a53027615245354e97899e13ba74ac27d14a53a2e2628e8b149d3a4e06280c314c6293c748c2891d1f037426d821a9d1b14bc13e4e8b851212fc261821b01ba298a744c1b11d0f17a40404e859d020a244268e6d9cfe39b2740ca1103be3a02741c289109a39b473dc289051639ea740ca4d1cff0a241458e169cfb017404245e98b6a17a273dc06903a936760738d9d036d296e1ce83a714b639e6173845f008a0af273bc0e71ceb36746d84e7385160812738c3a71bcd39be01489529cdb08fc5264e6b898a139a47bc4cf1bdd1e4e47b88e306a21e4a26cc3690779135626c84d49cd3144c29c4e67806606c2732c17f07e536d602c8db51b610aa6021802b00b216b41544e63825a14b41f7409d813a027c01042478222144c1234e6184e2071470c4e5f840e137c1184e0784d2381a72ec0d70041396e1fd83f9123508ee07b84f30475375e1e483cf121d0f1e1e387f10fba0f143f543c7878e375c4914e59827604f45f64e5789e2141a06bc0db01ae063a18fc123063e0fc272ac19f0812023c05d827b1b091ea649687a906a2242a729c4b101560d2a702c25f038a3812727c2491c9e0a42728c2491c9f18843164e4d80d21812725c3310691181624081d88c03126c12f81c503d2180430286070c62073c0b38dac9b7f36fc0e74557838a097c0f486010c0a181c31881cf0aae0a42724c7a912160d3c47c4e47824237922eece41025a177412c4e4580860702721c5110a7138de71b81409c830c8409583f09c7f0c642b3856b1c7b0fc471dc1810bf138e62ec81429c6f175c3114e078222144c70381428dab010c23086d49c6b00e40494e3383020fc2718c0810b76190a2ffc5a30bfd38be2cd863a9c4f0a247134e2d9a9e31ec1cd8d349c57172431781f49bbb14846ee45dd83b2075424385dc8c270afc17e459f8522050c2eb863281eb382c15640f381ea03cc10886130b3d047608e811f004138a627b85809c4f149c12b84d589aa1602712c4a1039d388e2388e218b36179a70fc5e5098a178a6d4c5951b51387608882610285386e137828e9c33044428982489c2f12040eb4e158b12384e14885390d4218b2708c1c50491383e0918ddc9c1b36c4705c5ef0c85382629683f289eb13d407f83a48433149c092821904b5177609683f08a3f147c2ee4e078a7217662ec86d09c0b046428d82489be7048c1f84deb830202ea6eec31907e1375618c83489ba30c646e1c12d0a5a0fc26dec2bf069615e41dd4db9832e36b62c782909b430a440f586050c61366e08981428db7172c31941f7894207da36cc6690c7d1b5e03580710bf11b562d185de8da705cc34946cd894e0d2a365c2bf07751b1e0d78dea8d8b00e46d646bd8052)) (q (ReplayFast.packedGroup 6 0xbc0148b628a9b032c109854d036918462a68db08bff36442f341cd88a200dc6d8415785121c7a099c13302ae07344f345cb889e13146d882110a9b18342f241cd81a207344d5828904562bac1cc871f15bd07360318a9501860734262854c839b07342a6c22b15d50736019844f0399055e09980d100c6055c4c6854d0736172a2a6c54d0b9708ac4e8454d80c6268c0618451006e13140e6c1cd1b610cbe2d3862a82af0a2443f815713c20e5c1cd8aa30a9a2aaa0abc87f0bfe055c197839714090cbe43f85ff02ae28145a4839b0b962d4a0abc04108c2055c31389ff0c22114401b82950082069c2628db10bca178c23c832f13dd189e1ca86118456282a0abc397073618440ab822b169d1846144827d0a9618422cfc1970b3d1846144827d0a9e2d3a2ffce7b0512277c1cb839b15122a442a6c1570a99073614485ed0bd6171434a80e9039a13a2139ce7501d106a606581a8841711440eec037036906f62d282ae835313241b0413381a2018c0998aad134e279401b84511526030c6d885e50bda19044ad8e7b14f20a5402081a7008616540338ab103520bb415641a9872e0cbc55f413381a2018c09989ab1346263401b8451018606a40da85e50bda17ac2f7860d0b8a189c11881bd042612fc2298e2309de2714297813b04e506f606181bd01d20e141cb89b90d5a27120dec23f133e030c14a828b027609a413089c50a92225c440820b0082069c144828b037a06ec2f0859508e6016c0ee41a983be39fc4cf413381a2018c09989e7152a030c0198041034e0a241458e7b14fa077c11f83310e1a211441f8acf0376019c2ff8dd2826700dc22882311b6217b4320813313c20abc1c2839715361ab45514133806e11446d885e50bf621fc09981a903be18420d4c611047e374c19889ee826700dc2288db10bd6189c2f2860d0bf6010406183970d62077c11f820d0426108c25f81a903a207bc032845309de14bc13980e302661f2c2a4893c8d6339ec1cb838515062a24356c453099e3882308ce7b13bd17f631a86c281a3018c510899301a2286c35889d7158608b45238851089a00e450e8577051215bc11f85fd017a184407781530aa222da308c2890a6228ec0a9880b04de22a22fec23f098a084c308860d0bfa1ab43fb4851807225023fbc4e90a5e14c451d815310a2374c1988a288d63287450d817b0306038411886b1025e05742a487f6945f084c30b85e08fef00d40618e7b08a62854277823f097e133c1098a2f0c2a0e1452946b1943a1ac41cb87f714751f3e28386c30c6a07d23e5c041051209fc11981730c661f2c3e7858d03e91fde1448e7b142a08fc6ce87f701c61ee26cec54910a11ac650e82891cf6285411f86b1101609ac454485185122144408826d100d2146144826b04e222ba358c28910a103460318a211436369c14482290456275c52380c3006a131406886b10b8a03a40978d9d04f903462268035051213a4297827d025e03440744d9d948e131422680350a5e01862748d9d0d61011e0d38061008e00326d3c2290456275c1cd8a46966700e4593c0d301dd25061c18395145e28ec0698da68c5310e427740d18b8618fc157406385123a4403180d11442264c5178941148e089c268822513ae086c1c2801300362c9c0498041015e18a44a74b2d80863a32593c17b03060ce40ae494180c6264c4a08ac39cf628524a0c063144203444c989410512086c05e8e91145e0e0c2618ac292833a445178383098610e45998a1512822b0e19c8331147628a4033847907c20d846c9831492833a4451783830986001474a89d7044628744a0863f0d2a13a429883391475250651785b187060aba1f3c46115c903460318a2108922902031ce8b07ce03442d88e91140a2cb45618941006e018a561c22116a51ad605e8e988c53010c1768e8c87cf16c457240639b62130c1c380c5053601040d3827f0bca17b42f586630b8a1a541af83611b46039c27384e9079213c407c851107f6044c0c985850a161ad436080430c5205cc2ca806307cd03462d88ae5006e034442dc7f90d65034601b82271d2203444dc89d10706216a068c2231cde10e425f80d1044e3a4401c8b2716662d4c2748ac314f214c46d38a8895872b0c01b81b91d0317b46cec641055d2cce144828b1b392c9e01c8b3300720e0c1ca8da7164d2cce599837d1b4e2d3a2d8c5b1006e29ae0db85ed0c823a922d8c9ab0b6206dc0d9803313ce39ec1118e808b63257c2f3859b0bda16c402084610516010c01482f914d53a9e1f083149d4b0bac1554ea380ae377c2374ea19356078453e4e9f88be11ba34cc69906253a7600782b4949b00cc52689489d3736c4705ce0b055539b601b8e6c9d3303141448e91043613445994e958186031450d8e91145d3a4e02e805f14fa298c5674e8d80560ab42d680569d173a2c225844914413a2e572845114813a160aa827c9d070bcc2574e8194fa077c5564e6f8512034410d4d999b32042a736c02b129d388e2298e218a9213ba706c69509cd369607a8db09b3b01a40ee4a7180ba0202537c5ef036929ae02b846f015e12d41024a67805217940db4a6385120a2c52fc48700e2077252dc029036d295e710846e94a717140744a4f88f20c4a526c029004e275a22ec44708b928462258e23036d276e2278db09333) (q (ReplayFast.packedGroup 6 0x5f45848b0f162a0dd43cac0bb0cfe25b2348c075141606340be80bb0f2a2c244b6869101661e7c20b879786b61e8a3cac075031a05f405d8457007a0ad417d8a0b08321e54595868392fe1a0c57e479580ea06340be80bb08ae00f415a82fb1416106434883e10ef325cc57b80b3067a1e6a348c69100ea06340be80bb082a1de403c87a48ef301d40be8185082a08bc0af88308eeb282c03a818d02fa061420a8a0313e6056c4fb83e10eea1e544a680bb01661de23cac9f31406282c4fb83e100ea01e43bbc18d02fa105405d87a48eeb0f84348c41510dd0f9622582f1805e06d20d4c3e10351018635d8690808f0f945a0804714162cc403082f1169a0dd43b542f185e21faa3b5c919082e375a1f2c04705e22ba45058b31031a105c0be841907aa0bec4c28aff07ca2d3419a8327139e02ec58d868381660cf4149879487cb0bc4574833707ea011c4c283e5158a282c598818d082e05f40c28415139e057c05d80b3027a1ddc3bc835b0ee90f9602383e5045e282233fc0b30f3d0f960308ded168204244c242f1948a114401b804714162cc41f2837d169a1fdc50482f10672273c45b85c79c1606d21f2cded07c9131e23f83248097012c23182ba87cb105c0308b411bae2462178c41705b20bc41ea8b40808f011c5748337008e2ba41f2832916350f964c289cf008e2ba4263818d02fa02ec05985db0b8e0f92312c417082a0db46f48019086637222e3c3f507c2171c59845db882a1e922e3cb4d139e05f40c289ef1412056c09c8774898f2d5c2638a09073226a45a644c796ae27bc598837f07cb0ccc5a64293882e105420c879706b61e62023cb57132e22a40308417008e37b46eb8b40808f2d5c02384c3089a0abc706863e808f270c5ab844d055e18fc34a86390c1a190c030893f082e103420a8b3105463714554876b098a171c22682950526030c27484e70326044c263821304220fec1f2826901ee19fc341861b0c4a176c11d80471c31265e1cd8383132e28224eac0b3067a1e624e1c415122526a61cd87eb86662ba23b5c9ef14111da620a841901cf01c4243832480c31fac0c6817d082a018459889a9139e02ec4c280b30ed60d6c3b4406180c226a44e74061882a37a421c8419082e0db400d832516360a6421980191b922bfc4f78a0906de2aa40d580bd01ce0184297840b025e00b402f80e50b821654022898493530ce4073499793de2cc2178c2f113090186073899706660ce43f98ae9139e152401889ef16ae2cc422684c3070601824cbca0901ce0ccc19c8ae9139e1fcc204854f0fee2b1409b87b281cf039c5a68415132e1fb2073c0e70fe5269620b841513c106f601b81bc81cf2d342ba856d01ce26942a840e78a5e08742a5822915522d5c5048a45018613141cc844f0066039c6fe84e8934b105c2758de907ae2cc45a083750fc9265e1fb87e4928f026c71247eb882e1faa45bc41503ca2b142a488b6915300dc52246778cee18ea440c09b094236fa3fbc39b070a2d5c5058b308d3b105c0ee83c50796243a0eecb4105f225e201ac9cf08921fdc6f689c3006a1a740ee88a9055a190c31d859b0b66251c4e7841708322674230804308de016402b83c906a224120eecded138600d434e81dd139d1a761bb89ef1379077614a88810d3a19043548946806b37b44e189cf0fee11244c8803507220ab431d859b03ba2754280888083bb273c6f68991006a1fdc22489c307220ab431d859b1102264401a87f70892270c1c882ad0c8617bc2e389a50aea105c0c2822b0442039c07489a9132e095c1e481dd04ca22e24d2c417082a02f406280c3137a269426d837293df105c20a89ee9417133c6f449ef81a60db24f0c2a31b89277e2a788b782aa102a454c037132d2206224899d08c211c43fbc2f3128d1a26296812d04b119ae2c485111c25131e26385130425185e717846e8b6f05d46f5445f847a076a213c04b037d0d8602f8ea686bf108c1b0435986b2109c1af83331b9d0d7e1af8b93084e0314011801108be10742648ba70c2a2edc30b85b706522f3a30bc1e11742120445b45b786be109c2db813906662f6a2dbc05f0046109c06285b68c2b07943fb45b7810a03a42e185b688bf0d7c1948bcf084e0314011833317b604e41f0861501d10f662dc8daa86bf109c06282b300460044261838706520ccc22f81a506be04e43358da30b82170c30685eb0c6e07940f08bad173612040ed823d0496084c5d1435f889e0e1c26180c50c2e19b4359835f09ce0f6407386890b8207940f0860d11522eca1ecc39d07920f645eb4617834a130c06285c70c2e17bc440863717660784454cb9f0902076c11e824b04262e92335c3870986031409c83e11b4618561b086630b81117e0628b8d172204e41f083610cce1a142004427807a2dfc01e8b8109862dac22781a5056600ec0118011001e0a6c194833316ee2df402f83e106fe22a430a83150caa199c213835d08b2117c1ce82d516e91856261847308f22db40ed823d04962dbc0658213035219ac30a48a996e22d6445442bd86be002c15e494183ca06d245bc24b03b522a622781e5039606d244bc50107a5220609b8da290a314841f5480b889606d23fbc1371b3e06d2029c05300f91f2e09183f28e3f118402181be8d63117c173804505751ab62308e448c4f) (ReplayFast.packedGroup 6 0x1e5c5a8839316751e5e1cc838d168d1e463c88795871a0e04592479196560dec59d43db87b6284a2e6c1090fb10f6e1ed80b10b9a1af2341c5e31b65173614d83db0b9a01244ce89550f2217b432086a90d051e4652d89548d070cdc52c45cd816227bc5328a5d09fe29d41bc838314d2296417d87ea87b7105c20c85cd14d20f6c3c88a65070e0e141c08a750d06296417d84571d3a0b423c8c417082a282c1b68de914ea0064219839907363724341cafd06662b321edc5cd14d229744aa8029089636c42f68641082e1a0c20b82ad14b20bec1ed45cd92aa00a422581090b9a254c52889a514ca031473b45cd87260dec2e6477994ae36c23bac54b092d1dae16c82b488bf18340d585e3042611cc22f45cd8b9a29d2177c46105de0cd66f68a6885df1dac23082ef14ea140419a87e68ed70cd43b542ef88c20bbc2e6ca0b14c90bbe19a8461083608b417785cd0066031473b810912a90cd6230877514ea282c19a8a6506ee1fda3bac46106f20e4c3bc8a64866b11845058a6506f60dd40248775066a26723bcc9ef01611af64f78a648d27363c2d5467f843e02c22edc0371b4916ee03481d88b6316cc32745a5882a106448345998052010c6da44ff845a02c201ac035135d02c60238049132213fc16c80b113d6159622a83a089ff01244c8804713b213fc19b89ea89ff112c27ec0371d350e8601d82b486170bec15a42dd8406125a024c04905ba0ca41d0830b12a1139e00d801101dd0c2e059830a895f078c23bc13d01090c2e1948047061628941758ea50c8616cc02b8043142510961fd8912862b010c35e42dd805e012416e81e1008e112c194876914d62a0216ec02f008e112c18a86431d4a0b7218ac02f062a011a16ec4150092106423f832500b60ca4017804708960f643fb802f0896020416e842514ae06d2212c41907470d3c43442dd88320a4e1a8886882ab07941f2404b867a012a09ac2f30d01012609a804906660b741d0841513be0e8c0aa89ef1466011c199830b143e078c50c84250526292c31f838309861a5427385011bda28e2212c4810aea06142a48453044e125c12b820103ad05561d1804706660c2c20a81e103ca10942a48453081605547528a7b0c760bac240859b092e295425a847588c211ba212c1e50746011c199830b13de1054149842513be2b22212c047045218ec2cd842514aa1184741895c884b14046f68abc87470ccc20a8a2503ca277c557430b88960e8a16ec049026a0ccc023830b07420b741d1c44914490e86018802512c50b76024813506160e8432185bb07460ccc4f782dc87c712040ed43a3882a1524205812f010a017c51643a186160ccc0238ea514490c2e19989ef008e1054225802f06161524205812f0742190c7528ad300be02142f483e4874300bc18ac44b14dd0c2e017804708960ccc18585a505250c2e0178047034a087c1998ad315b22a5c14c805f01960f942f2859514b2010c4b142938526011a177c46114250b765128a4b14660e0c435429385ba0aac3cb829285bb0bbc155429395ba2d1c2d88b24826b012409a833313d504d602489f300be011c018844901620aac32185bb082a04d4205812f00fe02cc4a641358162112401882ab0c76166c2e684710a92283c2808ded13f902c6179894c8093011c20685db026a280c4f98933141e0a6402f8447052627ac0188395055e18e4321863b1b1e19142d985bb0b3616641df85cd00920c54212847508ee27744a6804305e602c42ca84af00b2070407d84fd09fe159408540498b9a0e542238031055e18fc34a86390b2e0a644998417081a10541f083e313ee0a8c6e289e30356131473584fd09fe178c23a830b0d2619c433f83a107460b7402482ba8cff105c20c89048b9b11844ee4599941e280c4f58395008e27f428089188527283c023829313fa14043cc4293852627dc1f08075031a05f420a8599129a02ec17c87908b3301d40c6817d082a106417d89ed129a02ec4ea4293853a017c14c8417082a37144f18de906da06ac21980bd003237244a689ed004a0cf402285990c8e1ac209ac5db00ea06340be84190cfe1a444f781350b9a1e543f582fb01761de42ed867f0d2204d42e687950fd61e8c1bf82928fd7105c1ea429380ea06340be82fb160602ec4c5833d01660a4a3d1c5db0cfe1e8c09a479593de10543ca87eb07c20dd448a47eb966a1e661c589188f2b10545a38b2506fe1e622e6c67f0bb604d44f78ded0b991e4605987908b9b10542e68b47166a0dd43f545cd808e1404592837f0f4504d64f78b09163e0dfc03a818d02fa1e52058c031026a02c403f45658b9a159215ec423083e0af23fbc46114b11fae1f089128f330f8448a467f8bb619fa3cbc4170d070b641ed467f96a227bc5958b1500ea06340be84190f2e2b8c01e8455056a19fc59d82fb01761a0a33fc3790cfd1e5e03a82a506751dd62308a6c8bb71dd42ed86908eef120424b469180ea0cea2edca0b0d221e642ed8b2b0cfe01d40c6841702fa105405d897f01661e5c3d2467f80ea06340be80bb0cfe25fa2edc457007a0ad416c8a0b00ea06340be87770bb602ec33f89728bb7017c03a818d02fa299405d89730086009405980570bb616bc1fc85b500fd1dde1f087a306ea1ddc05989788eef01d43bb47a387c2270a3ccc075031a)))) (q (q (ReplayFast.packedGroup 6 0x2994598827703ae0bf41ee8d271677078467449dd82ee061c05d47278b1a1d744ee872696630f746a54a658a9e0ccc1ee8cc91a6a35345d88a651a02112c4b14839851a07d42c7883892ab255451984b908da1f7258dc877161f22c44798e0511052bfe2eb87cd1bf61ed2444c86d111222e40e281e885fb163457e82fd111e22c44ee88bc95fb1634402881f13ba20ca43bc58d1096218c4ee8870907320e4135887695d311b425c47bd8f7a038c4304acd8336065c3da4ac99592098c137880c9593230413088368283144c08881410a712b16496890b069a23e24c8c46513210cbe07b832e9587343c2214a9b8b1a2a6a3b8c19b03261dc22e3c5c700412afe06e8370956313cc4ae4aaf8152362c166805088bb11743c74a3394660f441e788e88bb315cc2bc85d8955331740178bec9537161446e4a978fba0d343f145c78afe15f406a85c6952700dc0198c84951316341484435853e10d2540c817115609a446e4a7b874e0c0221ac2a1086a29d6050834694df163446c495d8b1a257204fc09f00a129ae0148db7036129a653482f905c22f12534cbd905c635b2532cd4d1a6a0bcc5d84a61879e0f2447243c18fb21f6c1e087de94bb234452cc3f911ad29565eb82f91af529462148a50913303e407b889894a71f540c9881694a310ac259443b8afe15f42bc8051077a0a8c72e4435886a10ea525c03b0125120e24181d8948b01b40c74a3392320f3447c4a2d879e2342514c1ad035e1ce44b9872a944b163450d4a1f879e2822338c6710c65286e13580e307f205aa2d4c5a90e3d28666cc850a942716140c983cf01c6138c4fb493384ea085c4994a0f86ca1372147c19704de0a3c2fe89e082d7064c0b582909413038c0cd826f07fa0a3c0b5c62f0c6617242eb816a93ef03dc279864c91c309544708256930b04a40ec45cf930a173a3cbc7971cf11436439850d10d510ee21d84b293e711ec24b416b82d6042a4f6c3fd13d7091c13481111c6d278e0148db70fed0c9e256832693c31614271850693bf0e5464249dd88da021a4ecc03901dd2756151829f076915560d782a309b6110a286c3cf0f7d142628685550a1114de2718536939f100c1f849c380d607622ecc3f302fe0ef20a0c5d9028109162898244935f09bc3fe4407880e37ca326cd990a0d16c60228e790b62015a213c64d084d26a607b8238933b0fc41f581271bc10e9627883a49333038c468494d808a253474f4997869a232a4c8c2bf0965171e06c818e88c700dc2e3442788c6109a1ecc02f07b229c2041c02f07b2020a4c5c1131c72390a0b5c16b0281261630d823892e704b412d496d971e0be46754963808616b22f8c4610e3e17c4237495d852217f428549558fde0f3c48b49538b56015a4a8c4f301ee1b4a326c5f70c9a36ea4a6cddf00ad24fe00d80928beb16d42fa408789e6142a041c0870006020a2d6c02b00ae16b434049338242095a030c0610a151a9635d86a4826b190409a49158c322452349c69300ad248e30b82aa922b1adc28348e180da07622a6c4c90a9910fe27b843e895f01742574615805e18522eec52d0bb90cd66fa8334837b11440de477588a61dd2157c031055d22de14389988f4711443d148a984d636e23fbc0291015189e01b862689b313dc26c424784d2091a18fc405063d1fae0cb8e1a8fcf100c6ee47a7880a383a354c2950d5118de0d286368f4700dc1554135889204d23cdc451072e06f2029c29900be014c2ca443f888210fc6c58021058e0eea18ec31d014a0d1a11cc4f304711e4e35e879287df048c1f747998f320be41708bc28f3335ac1718bd28ecb14943b2479182fe05dc0ad476582460d9420283ee8d7b1af41a7835312111af63cd834d0f4d1ac62028370820715fc2bc841702060eec026c04d031d1176465834f11890f6e22e86b107b60b845df46b18d621176176845c8d630f6c5dc45e3818609ca2e6c461037d117617c82e31aa90f6e17582db178d0e7e0cd810a86c3065c0ce819b0ec90d7e2088922866b1fc41e18922864f12a422143258ae617e2186c06903b50bf60cb8e1c84e700cc13942e588a612043ba4297852e0cd215ec3e106be0d8214bc3db05ca0bf414b8a59057a0c342e68954857b105c20c8049016226744f7832b14ca29841cf833d11c10a5e1ed82e505de112419383250162284c0d286bd052e0e7c1bb82ad0c72165c33182bd0bc6130c2648a75044e2942192c32708920bf41ed82e5082e0c34156863f0d2a0c94532839f11c90c9620b841506490c9e01b8a12864b0a8c6e28a0b14a2117453a42fd864a0f6c15b83bf05f90c96192833713390c961938a6107b601241868324864f0f6c1df82b70d620c9c17e46b187b60adc1df8791133a1ac4024479186560bf2358c3db077e0adc18682fd01c229b40be8185065626740ad813910510c9620c833d12010c361868a0b082e0c941c8838507ae2c92192c30d14161e4456c837b1bda2b72186c79900661e441ed82ef082e105420c86b115de0e1c56c836d1bd202f400d84bf08720c94569830d12c51ac620b839b07220f5c5a3430d8896069414b80451b6217942cb85950bc60c3435847998f221e64512839b14951e663cc8a0b14651e663c883db070a0dec56e82b7082e0c041ea4791866637b43c847978c9a17b23c8c7911416) (ReplayFast.packedGroup 6 0x2bb45998b1d169a196c2098455066e1dac4e98357016626225a6c413081e1914188805f16830cdc4e9476b94922bb401e876a95870a741588ac296632cc44c44b3394920ca45764a499492262427e8b3185f22d5208ac5fb00ca074408a859496370df40de46d7804a015a2e7c4a70dae181205fc0c1017e030c2e74aff89f20eea57ec4d709a61602566c4f70b02135c1de4ac986fe334255fc395155f0e0c672463d8cbe18f2549c4cd09961602540c19504e201e40a14a6f84da0a420fbc0eb01da029a04dc09b03ed2996715810a94c30afc365818706950e9607c83c9074928b610280ab096228b252ec2bf1ca5295603a815894a703b40488160949f119c2c04a33867628be22a82b4945b0d246ec81fc93bf10a415a4999833a0a424cbc4530c5318a424b48b7916e359a4c8c4290862125a4c5c19504e201e44c5416788fa125a0b2c25f038a163c24d8165039e059c0b68e4e82cb182430386210c5609240b28dac852f0a5c02347c3834a010c3e181b0930b2b2454040f5873603d24aec8fb118a09bc40f495582a62cca12cc52304b11dc60cc87709267162c537492d8a4e24ca203c521080d136608084d8863f14a418f427984f2391a029c02500a523c60d58a2e81e703dc07947c5805e1f1219ac3351232375c3f248eb9a6a13f466448359be220d2444c6af18ce0e441bb8c968db7333461b81e11a41043608686db051921de44488eb10ee078c5ff8383180d23ae0f281df183a0e0c61244fd88a213f245fc387187522ae5fa81e3194922264558888916f35e41c28ca29157077c0f28c1a901b22ac4068c6091570e0c1cd8c5a914303dc07c88a0914f112c17380450f991a4e01286928e4f0e9c06f40db81b61c9a44fc067149d223e22787d286f70dec1c68d7691170e4c1c583791925222665981e317f1220e0f281df181121f66198cc903c2347243dc1df16bd21de65e8cb3070632d2427c1e31709082e6728c5f070e33c207ac20b08a200dc07a4839889a33ca197c09b065d0ece1d983f2901f203c5b98b7907062e02407c80f07360e145ea480f97820e1c5dd480d870a339a274c4c309d120266688c59070e3362402c44b06291fc63f88bb505d62ea23f8c2f905da34e23e9c0430f991f3e021844b0f9b00a46db8db08b8f06bc2e347c989b62afa3e2c05d03c23a22393c727102d1a96352881310b2099445347b1874e0f523a1cacd14a51c9e455826510b91a96352826b04c2213a352c7fb04be202212cc27704b11a5646d8a2d0fa918c60e289468787067c05d43c18782298447583c311e118060cd81970f6113c66498383190d1266228896288c7112c17e443594661f743f283cb0fe10f662c781f482d71144231408791b2265c462407b80f6080c0ff8e5508f6021c0b583bf060a264419a88d3145a1f4a0b5c8db02d611ec21a83d903ae15cc2b5885d11b21f5443e8895102e22ac2c584f301ee071424c855104521f5423d85730d2a234419b832901c616dc63783f114b912660c984df133219320b5c54f02d5021e04381f391b607cc3ea408791b6126446c8895118a162c236808683e70f444624087810e1a9425c407b9caa01ea06dc727101a097c3fe407b89e20b6406d8acd03fe080c21a849910720f64315862d0c62203c30386030d4e222c439892d106a22fc2c784b9038a18040f981e700f6118450844f189e2036c5668203093220e431886a7125a23e42c782f509711c9e135826110a513c606d849503fe080c21a847b015e1c9c3a1827704520f744458873125a20d447c88bf0c0213c452a47438ae615ac2a884eb04420f74284880f1a9a2ec456282f90e860c9a393ca6510e609ac41a47258b1a13cc3e7469586020c1c4c883d682d715241998695060d036e06d8acd040607fc23d816b077e0c144c884b39bae37d43f2416b88f610d41ec81d70b1a07d4315861f0c5e1aec24a80af0ae615ac0b58307060a0ccc19b832908ca26442db84b307e21c942a882290f9220043e280e317da32746368c5d09ca0bf2392c4df09d6141c72b832709e61c920b5c43507b216340fa862b0c3e18cc31786bb0b921c9c12e854f08f615cc1eb899106020cdc19485b707e21f2440087c501c605ac1cf83f901ee228a3e2c7c50f7e1fb470287cc900321ac45a89131c0a221a3e4c80d10621ff470288008e4f11ec21a83d903ae163434a84df045a141c27987c9113e2014425887b111e038c13581c518d51a5623d85730ad6154419983d713220c021ecc49508f615cc2b582770a1206bc10b82210886154423283330601036e2c68acd03ea080c2c684990c621a9c4aa80da85fb07841ec40db85fa080c56681ff01b514266fb89851bc9036e1fa862b0c3e18bc35d86330b1a10d4297887715fa09ac284827704520f7439380db0b6e1a543ee888311362c6c45880f70fce044445b88e28d2b10ec278c1390983326c17c8b7a8877313c17c8b6681b718b4301862f0d7618ac2c6828108f6126403a8337011202dc05c808d03d62a4c06d8889082213c472b895d0d1e111c0db84c10bd61a54274839913bd036e2bf857d0af2362c21d818f0772119406d84b3155e0082393c7270e7d14262b9856b0aa2137c284850707ba13cc5d882f9113505ae2c6816b15fd0bf6101862f0d7618cc57e887704d6175c0ff847b015e)) (q (ReplayFast.packedGroup 6 0xc26013830b02aa1004196847f00b2104c20889ad15c211c456589610ed6196c331898915ae0e9c18489d288e3104c20782e1020e192c32486870cbe193a200c32d08021984196840115c20dfc56b839913d2034c4d6841308221b641ab865b0b2e041c56583a706da0c644824401888e0bac1ca89c700620aac31d865d0cc90556185802702aa1004196863d08e22b6c1ca8b3888e3111c17a867707162b82200c44708020bd433b83d3935a2b444e686530cba1dac4b04155888e0ce419883d305ea19dc570838b02aa00e4511847113d10f4e2238413081e2b6c5868b3905d60e544e982a71b8618e432283110cda016c1f18a8682ab111c20982f50cee0f4c5688ae10cea19e4322865f0d0a19b41ab815514fe02bc4ca463d8616009c22388e515b62704175863d016625da472c32d08fe0c2c013844700b2104c20782f50cee0f4c57086790cbe1a14327c35507fe12d42d4c52f092d100656d89c1161a0bac34d430b92060cdc19983290616270458689cd0ca619743b589768617016401384010b52196c2cb8645061627344e383990c9d0c2e2088b1312d60e6473c89f115e600f418545a980b210040138665073216a432986470c9e1dac4a5803d056a0b6417d810712cd193e2088945131e39e401e830b136116a6209840f11fe26d44a2898f062219b417c803d00b6268415a82fb1362041c302864f03da16a44cd4665938e1dac4be440180b2009c20089890cca199c32e86550d0a239447fc76b139a25aa472c413128a0be447f44018826104420089bb128a0be447289b1020e192c32486870cbe195447fc355096a23fa200c41108022734583896b05f21dac32d85971cf2239457944018cae194c343865d0ed625c44be840f080204bc09c894b007a2c9a3b5c4130ed5239617d88e48ed70be43b5430d8826103c18685bb1b860d244834995825e365a481c33706660ca417a80270826240c1c589c716262734329865d06ae02cc4be490385ea0164013841307a619d433c86450cbe1a141ab8355096a23fc4e680b312d523fe209840f138e26d41ff830f0a5e11cc24b4897857e243a3fcc47f08851dae05983568d3700c44e68651055519ee1c7839b070619ea33ec4bb0b0119ee21c847f160e2bcc5868e7113e119b6209840f132912e6209840f0822247c15f890688e3111c1c9803307a61fe433e405988aa0162222cb3f05ee260a215c01901dd0556207815487a7104444b41558716100202cc05902aa0f4c1968ad087a7288c22283d3139a0ce44d643d38cb217bc19c89ad005e36c202cc15515ce055402c802686bb0dfc1cc8ad71ce227a202ccae10ed61114209840f0822288c02c8adb0a020e2c1e986750cfa19e433d86450bde197c342869b06ae10041ae89ad00f20f921aec413081e0cc4568830f083e11c202cc76b15c2288c21584450826103c20888ff15ae130c1bf835d0cda199433385ef0cba19543428357080212e448189ad0662285c02c8ad0920701e40da48ff920627d4216876b0826104447f810715960e9c184836a91ff1dac20986490cbe23fc1ab49f593ea0cea513c647020e2b2a4facad112061dac511842b088a27d44f48a1713f629fa50bc30d1b86274a4fdc0330826103c03383110ff219624facad1085a10ac209840f01a639c41b88acb1b86041c186864914fe19544cac0670621240e216876b15c210ac209840f073227a46f78e711596041c324865f0caa0d5c47f8ad11b86273418889ad00ce0c3453f48ff866226b436cc0b312c112e6209840f000600bc18889ad06622b420aac027097226540aa4309863223fa0aac76b088a104c20789f50c72165c322810702aa0c24188805b00ce13f4209844513ea18e42cb81070cee10ac2078411146e289c36c8a17074e076c0ec8dc30692240a4fac7a3054e0e5451e41558ed6055427e8a2682ab11143b5867702aa27d44fd8a430db200dc156833113751b6655f8a3113121b6415349fb866227024fac4fd14550556222876b0cee01d401882ad0556190c31f85ef0d0e27ec0aa8a43067505562078a31165205541ca8401156a04e411489f493f7103c51b8b3902aa0e542008abb027208a44fd4a43874e10b4214836b1bc2006418c82d6932b12e4013876b085a11145218995006219dc15682ab0c72165c3228107139a28c45138a2b146e0fa41d3836a932b290c19c899494e719242cb86550c720c4400182aa94930e9c487467788220e3c28082a70cee0f4a521c76b09f92736209840f163912e625c80268d5726ec4c789b11ce22702351c4c5041d12e63b584450ac6104c207816f02d215644c18a4916960e54340863d0c72190c31f863b016619142f786870cba27341ff840106aa290c25c85310d561a8c2eb8603066204fc58c86370622019c0f44a49888a1dac01582ad165e10b45068def140e0e6c4e94a0d8826103c1f48b190d0218e4322831100be0ce44e649d3881e244a156c383055a1b644c4c40f0822130c1ae463d88260d5c31e82a68ed71dac17682eb13051dae573866185f2258202cc30f08f229fa013c027131229245768b3108260d5c0598b40804f29cc5988b550cb6165c0838b010cc216cc3b58a0d1312009c5248aed0086015c02c80b30212274c5a282fb0ac9041e2098411020d23961d388e4963b017c188476b9492) (q (ReplayFast.packedGroup 6 0xc08383b51202009c59f838b06662d2a1e9c379165d049e0938020876b041c18382a685c30b8459f42df880a2c9a153c413054e238c083800308890a9e166810700b2009c15382a3076a0d9416f873f11d20c9c18582cb08860c8c2fc81810fce23ec27188f886170c9c1a2834b0646061c57f844285bf0a9c16683b506ca0a8c083805906160b7c15a8319002a0c9c1a242df85be2b6c16d8af885bf0b7c1748aca86170b3418c83b505960a9c16683650546016418582b5002a0c9c18785f903020f2e19983f0876b041c0018b3f082223bc17b800313050d061a08adb05da25da1a0c2f705d22582153c4110682000c02c8027054e243a192c17f030e0c941f94341859a041c18e83410af20d5e2b9833f1cca0ee21a0c2cd0682061c6c44341820e0c7416683b90ae2362418dc18106820fca166c40f020e0b34208891f0826241c18e8003081e12e418d431d876e0ed40c3857906950c6e49488f30fda0f4459f430b820e000c59f82e915cd0b861c78ae6859b103c16688f3020e000c489840f167e0f2c49442cd820e01642078413120e12e4208891f0eae0a8c18e82cd1b160acc17f42cd95fe1b2c2bc84f7068a0ab618d8442820f000c209840f08220efc1708107123e241c16683a7068a129c4938929055a235a166c2e10826103c08389070822247c1ff800300b2009c16684b9054f2cbc1c18387054d0b361a283470af205d60c383bc820f0b840018027061605d41668107068a0d1c2b9818107e50b3618582e106ae0d14170830b06ae149420182cc86af05d416c83ff0006009c17d8ae7130611341ca8a0d16950b3618583ff00b2009c20882cd124a138c1af42cd85460d94193875f09c61d820bac30b05c20164208835702ea0a8c16683d5124a1d841e943d586160b841ea84030a490f563d88174859b10442fc834503020e9c3f3892482eb0d5c18582e100b20f54188829f02ea17e41aa81810ec214841f9417586160b841ab850b02ea100c47d417585c215cc1f9830b06ae0f5418882cd0a1610041a984030f561d840ba440185c20c2c25383570a16100c49743d58a161044201892486af0f5417085a909ae01641ff830b0a520c4414f835706aa1cc437a847f080a1c0a1abc2e1061616a418883ad053e135c1ff805902d215cc3e583570e7e207c458832709ba1f7410380e313d90d5e02c83ff06160b8429483f50b52135c188829f075a15cc3e5835707e60b341a985c702ea1cc4381847f0de905d6093812b02ea0a7c200802086af129c2b981690eba22f4419832706ae1fba2e3c57302d21bac3bd878b064e1db41abc4dd01c60d5a2d4c05905c20c2c15183d5074e0d941a28a75094e0c9c39f86eb06a61d72294c50b0f6214961a283470ae638ca285c3eb07da15cc71d430b87fe009c209830b121a138c485447f87fa038c23f44d7825a382223fc1690ab209a40a0430b87fe0b840018413080e209420983bf0fc6038c185890a88e31d3c3a8891b06aa1484193836508060faa1ffc40f1226104c480805905c20d741ff8345053e1d3c1aa43ff894e15cc2bc805905c20d741ff874f11d21d4448b832706a60d943cf85d907e6137405082cd02ea04ac2e38401811a371a1ffc413081e24043a789130ea20afc1aa85d907a70d94193435d8822243a1abc20713d50d561a285f9074e0b2c0c0830f07e50c462ec8344861f14942948442861b129c2fc4309889e0dfc29884e885c30c2418c832d0006009c5a5841305c22402185c56102d205c42ac8a1886130cb40018b4b081e009c48982e1872a0ca457342ad8ac205a42ac850b0bfa0f62153cae7140e055601e82b4820f0b6417d898315ce2cbc015844d0559000e18581550006041c330800306720c2c0aa810715c20cc456880270826103c15382e108e610e4187835d144e194a170c30b02aa000c083802706722b84153837f15ae0e644f480d306622b4402c8413061a29fc33686530c8e1974170835706aa2b2c05784b506ba0e9c24b84d706da101c7208e34854f0c2c0018155020e0cc419c8059004e0a9c5708ad10826103c1868a7f0cda195c32986870cba193a153c33115a2111c209840f08e610e4240830f14fe195c32986690c8e26241708ad7159639c44f489fb1445041e1988339004e111c1758107054e190c2f7830912d6296c515430985d6104c0138447020e0a9c31d865d06aa12d431f86870c72191402c840f061e19b4239830d092e2a2c29783fe820f0bac223839507360e0c5898a011652041c1708afb1ce210e4186897d15161a04328866c820f104c2078a72800705541858027088e104c2078309067611c41e982eb08fe100408386490b2e195431c82ab000600c418889b488ff009c22382eb070611fc1df8413056e0e9c2d484b506aa197431d82ab0d0200c44a245a9804e111c175838308fe0e6c02c85a90d36263c35580d308720db420184968b53009c1cd80590cf627c424b80d308060db223fc9bb0d362c1a238c30b061211c41e942e185c2041a238c30902aa009c223841105d60a9c31c85970cc6041c4c4840108e229244dd447185d60a9c31d865d0c72191447f440193621a6c579430982aa0c2c01384010612009c1758447054e18ec32e832d0cca0bac2098027088e0a9c31d865d06aa12d431f868708fe016420785a907fd) (ReplayFast.packedGroup 6 0x9e51f810715c60cdc4bf89c900b22d442278027162a1da4546806981660bf202ace310d01009e02c8b51089e272402f829900d200bc02a81a5036a17942ca80270091016602c8069808629b202cc9c900b22c543b48a8d00ba282c595829b00d2009c0658141140501664e4829900be01a401380588283089c5524069805e01540d2859d0b6a36ba02cc0491391015602a810715c5015602a804705f225fa02ac05514162cac14d81a5066e272401781e103ca2a34560876909021dd458a84b5008e0a5c024805f08960bbc23780270d2e01a42ca405580b22a340f089c9151a0cc458a847905322d4402a844f034a25fc0148168820f13f4176897e80b32d443b48b15020e01644e4805f0066009c22781a51b661da458a82990b2a29b4034c04312fd01665a88107004e01643b48b1505320154227806902de2a940b8814108bd05c6019844f1b6505be03480330ed22c5414c8055089e069412581db08e605a6341814185de011a093c44f10b613a2083c0470092272419b8ae3020e13f202ccb510aea061456081e5139201a424081db04ae269459580590cfd041e16c82eb0aca2b8a02cc055089e009c01983871b6209cc2f582710b41009e06280c3004d015626284c3004f2a944d28b2a8007104c0138055104a000c3f184131202242c26f856102d205c42ac805881a704ac093405981c60f3c3264055804e104c2078907080a015400180270826103c48380591166034c13a816081a714b4091822f044e095a02cc4110826009c48287470006103c483816f02fe1d2418f844309f2048c2af840d02d2156402c822f02be05ec46580d3121a150429084930b02242443484ab02ca2212069c00309be157c0b4855904c60d5a02cc4df02c209742a588cb06ae243202ac003004e104c207890702de05fc198840709dd009e02c8055004e000c0bf8e3f0a8613ba02cc343004e000c26f8561081e05a42ac8411123e034c4798059077e141c361863503ea235a069c343020e1afc35380270006137c2b1855f081e05c42ac80d315d2249a069c5911256034c46b41078006137c2b085590a0e0bd428240d38d6e1ae430c86a10a6a09741378263106222ec6c182070472228a02ac1410006133c013856b0ad2103c208891f020e0afc47980d30772061c3f685f900aa103c48983cd12ed0156207805506821e9419589dc81a7050420780270ad215ac00184cf0822247c06981068283009c2b3856b0006133c18c8345063617e2083c1750695034e15f83dc804f000c2af816901a6041c0a083f5004e10b426684cf0996091c4e987cb09ae0c941dc8471105222d41348e1511a1091e069840f0632244a013c10701a60ab415080270e9e05fc193831906a9009e08380d30006009c22b82470c2623a2013c107055a0a84069840d0e9e009a150c2a305420a7c1884027864e009c185830f08860c8c2fc818b063a1602156c0d313a50506069840f0282244a123c00308ae0d020a0c10701a6000c18c850b0a4a0a8c26782bf05960e9c3a788e902820ab471e4141800612a41668340820f0d74069c0d30006103c208891f06c6041c0a0882f05be05be26684cf07dd05062088925081a0ff449e8141094e0b820a0c411081e247c2af816f02d2248449284df0632374428588b9099e09a427783b308ae1a42083c0d308220d8c492840f123e0cfc00184df0ac2157c0b4855907ea388c29984bf099a133c36786c90d76187c1da882f06320ccc19c83f309ae060445c8e0304d2381c0a082471242041c1c883850a062c1c235846d0d350ed6266840f08221e9c48f43b39c72161a1b1c0d3000615242078411123e148418c899d099e142a1afc12d0a5a095a1abc5350da218d4148433f86be034e069833f0687103c494433f81a6103c19f83cf0fd90cfe069800309be103c0b488a30e4a235a18ec57107620c6a156c453061d034e15680d303021f9c0c5840d00060b8654982df88a613ba156c57901a6061c1a183bd0006133c1dd81810fce13bc22b830107b9034e15680d3057e0c641a342cd88ae0ad400a844281a70f7406942ad81a6000c26f8561081e05a42ac83dd077e0afc49486cd124e141c361863507b2235a083c40f08222b4456b89ad01960d8c6c989cc81a7000c207841101a6041c25484b1055a12fc26884cf063a0afc19f88f30fda0f345868b23153e032c1b186670caa19b44e68a870b762702156c57913aa000c1668453064d041e0698003081e10342fc834b020e0afc16582ad068223ca166c40f0ead0ab61508457056a005415642a78542114c3fc40d381a63622083ca93099e132c0c483b881a7000c2298003020e133c2bc89d5095212b4069844282ff114c00141078af20d5c18e40d38ae6034c0bf831907660d1a069c0150af21b2c15a83410e7d01662b5856914c1009e219843705960c2a001c1070006009c06982e1076a0a9c208889700b20ed4083841107a501661da82cd020e016420882a305be0ed41538411112d0b7e48783650e9e0c2a069c107076a0a9c06982de87a70c7448742df8822225c18240d387a6009c02c8107059a0ed41ea82a70006034c59f8393140d034e18c829d082200f406982df0a4a0afc161875500420c3c72042df807a0b7a1e9c02700060f4c0838003167d0f561da82a7020e0b0418243b58826))))) (q (q (q (ReplayFast.packedGroup 6 0x103c1fd82dd0dd2024c1508079053a302c1198c2685bb10bc21e82dc848f0c5c38c81af035a09b413882e1048e1bea18bc719035e06b439e831704be09ac39982470e090c5e39e87290dee1d8c0cd858d151218bc08583cf0ea50c4628785110a2628a2185c9990dd508de31586070c660a1c04a819d0d1608dc0b943098b1226643f586e685ff002c0d681c504ce33d2005c72104021d740ff86eb0e42002c1a8874685fb1d5c38183f90e9d0b86387873d04ce1caa0b7c74d0dfe1c5439b875300f205ba166c07904e205ba131c2631331002e05584b100150abe08c86d2854707845cb412d825a0a8a107c1af035a09dc6fb410b89e603dc2e4861b0d76042c4d4850701c2397a0e0c043005207042f28db1083a106c10785f31c8907066c7860d03821084107424191f6207c1fd88f2846b319c357823504810ab61c783791ab10aae1c5838906ea3572152c3f907fa24aa0cbc197032a1e3a151c1af035a14b412d42a1832e065437442698b6e0562130c26904c21d0214fc5730aa10a7604a851f15010a6e2b8855084ff220c4554269853a0a7c1804261853a0a7c1ed424b84de05ba109c4c9042508fe03c859e8427032c11f82131b1a374a123c12104a500360068659062d06960d2802f00be36a2121c05f1795090664e83851ae508d61df8888845f2d8443d8b5a844f35c46af83831af9089610081d88447138c1e789f6841b151429e858083e3098c73441ef88f611f42c0417182e231720e8c4cf06e1028e71680a318ea0e3c64040a387220e4c69d406f8516028c037818e839b322c1c58c86837b00c415541b980be02020dbc29f058a04041dc8369088506d62248461124504c622885da823701c424381d8822b2bf41b840bd84c236e2031c0bd153a3a445908063166e045455c811b13f2089c51a8b430612113c35985ef036a06ca08dca35017a2a747488b2100c62cdc1c08115157204ec062803301d2170c2f581b51ccd045605e821d153902f605e8a3480c7018c19980008183017c23b40bd841a02f455c81b50082069c49d828904fe0a2c11f870d109a20fc42281ef03e208cc11a81bb12ea1ee459e88550052066c0db858d0bca07d431786330c5617240b9868f0216019408a81310182145c08d41b583be083205ec22900c6000405e829906522c2a05ec0bd137e28d473f8a8503c201744fc80c3006601043e18974817b018c19b800080c70a940dc8063017a08bc09940bd80c639fc5428a3503c206e405e8b370f3608bc4fc40bd946a39fc54281e108a200dc0da85ed0c8216e42f286450446227c538834f0555018e0dc8a3500c62a7401b8451157207340de820d03ca06d42f2860d0bf6017411f81d10a9a374c2118b211616084c26783e9017a0dc20e6c1b9054a08b409941bd966e28d40dc803708a215dc0c181e5036a2c6c3cd85ed164227e42dc88f7095e0fc45318a84837328d45a181b9037a2ae40e6820d9cfe2a120e6c451006e08342f68641039a2cdc2f285fb03ca018c54e823f1ba6088e1968b0a837b2d0c01b8451051239fc54281e1036a17b432081cd166e153c0de839b1d0a27e20dece7f150a07840de41cd872a0aba0dcca35006e11444df81b91572055c59b81cd072a3a020dcc28b1c9a2a140318a9d006e077c0dc823f0bca17ec6e983311615018e7488b21044a2d0c1c182a500c609041118ab903ca06f2120ce91164208945a18383054a018c22889f9018a185410e8ab8844b3a4459082a500c6114426f822713f21ad41c282250c2a2ae211cc4171c51084626a821a841b113c4a0417f814236f415f89dd05fe0cac53a4175922e24041a8879e82e305c41cc838d19d905c6678839319d105be2c4811307f6167a0b4c2611b720444728414183aa01ac5224107833638aa07dc4c70675031e224883880fb00bc0da85e900f9002e0d681fc800b04740ac4001800200140a08132800300045108937008209fc145816f152a041c41e8847001626ac0998e7b01c229f411f824103de2ab4117815115d61fd422784c5032e06cc09f85e50ba218342d380c70421002e510802f036217946c780fb0016041c0b4804081f728840178e93020e1c2c07d410782de2a540008a21126e010413f828b0412041c55682290456279c0998aeb00663a4c31b85e502e205d414c8707159e298c53e8241048607c40f786ef0e36066c2c6895082eb288407dc0fb008105c602081a705161c4442081bb0b29041e000823f020d05be0b7821f13cd05be1448e8f15aa0a6c5108063005e3a4c02080c501f71f0c4af4001944201040d382890516000407d89e7026600cc7498005107e1c340dd81b10bca165406180c5152a3a3c56a40fb800201041458289028220fc0dd816f1d26069c510802f0e1a06c42f2859501f62134070822d15ca1ee442a8aeb033616342808a6482df0a240a08a210aee15bc4d58063152a3a2c4af802904522ab42a68ad5045a25545758adf0aa214c442b4141828208a455640018512211400280630266000454a4005944201d473f8ea080030014144884502822ab45108041045e0834575860f0b963644000816987ce0702002c289108a05045568169000a2a520b4c2891d1e088c56a80c513cd001651080050186279c1178aeb089e184435141419442077c083ce7f14f901660cd819d0ed9) (ReplayFast.packedGroup 6 0x5bc1528493124d05be20a883082d30fdc1fc8837092620ca0b2c16907f2169208cc15d082a10640b283f9120e0d344798119067a05bc1bf837506fa2c0c5a382fb15dd046658f8119072a0cdc569416582ba00d420b841502d20d344178831103e0d6c0b7833d163e2c244f7816482df05bc1c5839502ca27bc5928af705f62b620b7cb350c4a2c0a0b4c419104905961cc80b082bb15d42b683f5006a050c48d8551092615f40c6841510d609dc4148913122e234445a851b02d205940e181fd110d050e01a8829082a109208cc9b70272012201ac0350456046209fc033142104666f68118825b105c1e083c5121d046601a821d023204bc20b8335168e27f451c8aa10732113c2f14121872a2b6208cc229006b00d41fa817d030a05744f780e102be046455b812110d604b448d4121866e2b641ca84ff1669046601a818507ea04640be815f02ba1054090891307c20cc44358ab3025b09b4468412181c20dfc1be833709fe2bba08cc417082a2494495835b123500d61fa817d030a05740af83370aea15b4070804909fe116c01a411389ba0922087c27f19ea302c0f08ca6819712f433e40c989161244124407986a2245a027c21b043a1a2200ac0150196032437640158192032c00a819d0e790056065800d002a1ccc09682750eb61c14089871d00f21cf4006825d021e18cc2eb804e821f003412e828c809f050c1fc816e802b032c38e804f027e043c08881190e0a1d6c39e800b012a155c220801f002a01d418c87a7080a0484519413f801602540ca800300160a1c0b9813f0e51065600581c5001a09743058623039e1574708413f81ee1bda065c6eb0a5e0034065813f04fa04b4119413f801a09d437187190e76068c3984121827e0fb2065c04f019604843d3850f0e76003412e819d1c2904fe6e68de082431cec00681210e2e1b8413a81a30e5d04860ce800d04ba19aa065c52f001a097413e80cb025a048437d866b0e010486006852f04fa04b412e81af035a04842a9850f0622144412d8717021e08fa090c73b0196003412e8e1481970654381404f801a013c107827b0e8e1bac006825d00161c6439881c5128e182c2eb80cb02421bec0ca8237048e04fa065c6eb033a003412e800b052207142a989470c12188470881110e05013e006804f04ea1d84065872d0dd61c4c39a86df0347002c0e2809503e218ac30381cf093a127c006825d0c3e091431686a10c06144c2c4819d0346155c0f3853500ee113c70f89da81971bac39d87190e6206742c48290809f003412e804f0df61c142c483090c5a09f435086ff025a1c041fb8e42809f1bac006800b088206bc00f801d035a00540e086e504fa024c02786f70ea603bc11e812d00f2038c1b88be317d62f845f28bdf17e2072406584c908c2112c47841c18dd60b34006825d063a08f409683230c1618cc184801d002a024c3758195001602540018287035e007c387873900f20fec089809b15020a74378824701de175407b8be517be16f40e080b486470654006825d0bae0c8c387873900f20fec6cd4323801a0974027807904961bcc0b78a1f0eb10c7613e800c859b1bac006827d025a1c4c37e874b0e6a0b343a24291801a097400581c511020a4211bc0790e31013e006827d025a002c14387170df21c74389870f081e144408987eb09421624315868f046e1c22026c04f00990c6e1fd898a815302a4010430f88ca293a130c261061d034e13080d2800b0984002411d84c204720fbc26103ed0c5e1308326813b098404e42ff84c212aa170c2611a110b7613084a2855b098436342a184c21472131c2611b15008613080208493098422142478de21bec071873683370bac0de410d83360432104c3d7060907c62c4826283770e2c15641ab8b1207c20b6c521139d031e22880c6814f09840f6800b014d03ce0d580f2822f0b9c2d8409787260dea006c16d022e025c0478097001a36141e18116801b025c204800c814302842fc416d89260032090c72b02221bea04bc719012e06bc0d6800d1bee002c0e28730812f025c38c4117801602660f68204812f06bc0d6800d1bee1cc43818265022e002c101873b0dc61d74454849b02ca18ac28c85150c0e073c04c8097035a32c40d78d1319ea068c6908b9708c2112c01485df0d1a168c6c882091c89045e00680c9801607b42498204801b002c0d7801d034606b400a8719062e091c09082a105c20b7404982330e761cc41ef85890612071417f85130c5618b46898cb11832181c30f86a1005e251c73082490a6a1b7437e816d0192045c2e58319039e06ec68d849d00190c2e217843d092d0b86217843d092e080c39d831b035a091c005871905c20714658843d1a42112c2178497035e344c18b851305fe0a841fa81a30b120c2c315862d0c3e180c3508e05049207a429a80c9022e01d401785cb1b0a36c40dd8e030bca1b842ca431b8e32002c17081c5048e0c5c39d8589061618ac30389470e8d0b860908730854304843988247062e1c64005842f087a06b40e282ff1962347c24b8333096a345c2288d2108c20bac30b87a284670a84381412185ba08cc18b8589035e06b412982550a1e04840968247061218b435087030a720a861fd8756846706bc0d68253021e04840968247062e1c640058287003a005439c87230df6)) (q (ReplayFast.packedGroup 6 0x10aa066c9d909ce033c066823f1c6910be27e8d62884b07ec24143fb87f61e92211c31706890bbe17781cc881b10e4206414f829e330a1b1ccb106c6329a1abc4e306ad10864068808883f112c20ec4610ef1106e49787ab06a2243219fc0f7113904463fe811110a50ab66718c5d070e33b213fc0d50559053e68b87c5185905260a7814902590866092821881b309fc43540d581aa0362170c3210541068e17081a307320cfa20cc453031a14ec24b4417952e1fba20acc4d026e3262209cd6119360e6c6bf42bd857a04ea208c37d1ae5020e2258082841f207c1078832881b10b424b42a7854e0cea14bc07b052d00b6554802d180106f617581bc844716141114005801a00121b6c2e706d90a46101829083df149c206412b825607ba064c0c904060052207c48f0912080c00a824880ab00ac02a41a58532069216ec2dd08d10c96137885e85df0e2419241cd881e0bbc0e6440f9abe358c1cc8c84864b0e3c192433f87020cfc6ae40d981b204b2206c21704a9101e10a825286af16241ab440582660592201c16f046d0cae13183b885c322b41958df9034508e6247859105c20a8411c4323864604ea1f7c3ef10b91006267823087ff07d442e43df87be21721f3c3e70f7509be3ff826f10f10fbe4d7887487d703ac076802087d316342c4887887cf1f0413787ac8177067c04780ba87cb2ec417c8d4c87c32e1c0b58ba8825304a411f40b1805e02c2094c11d02510f7e43a87bf10e621ac50f87fc87b70fdc43743d5888e0912069c0d307d908460c1821087a7300c0f18cb8879b07940ef8c20808f0e0402343c5985a330c0f08d16876739fc1d943c39a3e30d40f08cca878321f41e08c1f03be30021e0c1e303ca32da1dac45302d10ece50e89a703c229e21d7c5b706850e8e09f80ee872f232447e87e111da23d4512882285af173c302801705ad05a60b484ee87270f5c183439189f211a21c6c249064313e419043859a4e2cec626437b881603ea1bcc44b04890dd621882d686db112c014894c825304a413e436985da12621b1ccc700963312133c25f0815012e23c804a84bf09f410e834e8097019c19e8699009508ee11d825f100e099c40d4265808a010c67f425f84be09b4408423b84d609c413288ae82cb05a40b2823081fb03dc07e823a86bb00f4517435b86b609f20dbc43f036e1362193c32704b50c961778ca0854b396c1528912853b087411480de82870a2409d81430649050614e814086b7087412d4355831a125a1a6c48506990d3e2968972820b005c082434d849e075a1a5c16f1bc10b5601382d48687067c0ad428f89e60a3a1a0c99d06d50cfe1cb81a28657068c1cd88ac864f11f4192c52704910c8e11c84f904910c6e2c2831a86430b14234431d96d20bac17c8bbc8433086412d852b04910af621882bc862709845074311870a0e6c625430f82de035e06b8de086132fa45f9838317d5039e72980e685df0e441c9838d1ac90b360c782d2857b10e427d42a989020922082c01b0209076e0f6800b0516076c131829c849b093403683e2853b093409640a78302061c05387271b810a5e29f854702750a5613887d6852301ec4f9428786020ebc183427f84fe09b4135882c84ff23541388814824f0e1c09342738a8205a2123c449124506f622486170379091602184611d4508fe05c80b7025908f60c0818701bd08ce1198782846f09841f541cb839606c2119c3a310c508462bb83f0837300bc0dc420f869a2092106c90d069e1eaa0f8c26107e1011e0628139005a011c2e080e883df0c841f6412982520494010409d813a02ea0f3c6890f9107760598bb6839f0bfc0e4c0a703f9070e22387cc8383113470041a38346070464b8395190507061be837f1915068e2788ca0833b129c2fc834913850656036812c809b15e423380a105a5009e013804c831f009c18740cb804e032a037c02700dd063601381ee822b009c08a4185804e08320a0c027028105f6013821082e7009c566416f804e2bf20b4c0271525059601384d481af009c06b4163804e389a0aec0270d89050e0138162827f009c6ca413b804e1602096c027031d04862c285368233046c6e140bf883e0c4a058ce8707c901f609b81e500f9009e6f680b1017e009c56e40bf83ba13f451c40658bce166c74f403580522842013c0350666009a024c01b03b5011e3228663057900d66f6812102320a5c0d3804705de012401a84df081a1a740968add127225e414a86a90892010c01582a90c7218ec7468d8f0b360664356871f08de03dc27980950b16193428380bf0d821adc2ca81730c0e01946e5412d8242012401a83070259048601a89188093011c0248ded147202c620b83348093046422b8143031a05f420c80b1056a00ec249804901761af2058c2d90093112c02480b11bda00d408c8a0b02422c940628273045604ec55e4121809202c41778417096604fa03cc079120101260708120806b00d40b281191416050c0c6817d0832124c0ae816915b20cdc19489bd16120cf457b804901761e5417d879282d30464505815d071237b4592415d8702048627f8119882e105420c8119098e0ca400d836d02ba048459a837d15dd04861bf8120828700d40b48143123505a620a82a502d20fdc41b4169882a0a944184119806a10540ae811902d2) (q (ReplayFast.packedGroup 6 0x2e3c6558ceb0166009438f85f500fd051e0038306822f370c2908e4107c5044e69181e1199d042e1e0807881f7001c1998306819f02cc1f0408398ca10843e9880e80f321c4149878280a30f341e983c2800f020c02883370672001c3a183bf08f60f5c4ec82bf074e068c46889170f520f642c780790c5e1db408587888107014419b830080df0a7c4f9405182260f5c00381a1077e0b6400a820514ba01bc22a82fb05660ca402887a90106087c0778117019e059c3bb83ed04ae26140ba840302ba0fda041c2d9073a08140f68083002a08c407d848103f60c8411b8249042e05d406d814702ba120c1fc87a482bb13241bf81dc828f12fc6a88d3d026b229c5d9410197de314c1c38c4881f707b41ce801501f605740878427026a051c08083bd0536106c11d84e31a81051e10d81c9053e103209ac82911a209ac03c8c2f0f8a346207dc217039d01461458b27075612c411884811bfe136c0ca805104fd01be1eb8a5d03da06841df82d906760c0414383a700de03ec7318dd90f52057409a837710ee13f40a34135905223441358079026a053a0aec9330e860bd4425810b0c5e0ffa0acc1e709021552089c33307ae001c00a820514ba056411884e706020b141d383ad0226102c1af84a307c626140ee8d23199e1f1461c4113891a125429e811282b30f5c1028a5d06660b6410f80c706020e9c0ba84210612203c2438c64828f0e545d44117891a125414f829b08d20a8408940fd909e2e1a060c02f0395001e1eb820514ba001c19c833701160a1c180815d010b0e9c038c1a302e9001e1eb820514ba07b41ce812f077e0b6400a8159028e294c0b08d8701c203ac03882fb065201440af80210322016c0038083010a030407e8b6508b630fa07ec1e51a8234fc5d582650166070a060ccff03ca303a042c427010a2e540f28b5c810b011404281f7182902160f280b31a0a070c6834083810632a45fd8b8b098e337a041c42717ea2e0c65780b3022d001e3d4886b018203f4213808309ca06cc2f285ed1b1e16e41118bc716ca001c04242238e3e00a40428c3e810731046b78083179103f642587a901fa0bd2060c3890446109c6628bfb1716336c66f80250e3e17d4060422397ea2e0c05984ee83ef1e5c52d407187ae051c0b080eb01c2294c00a820502b2297416c833b06020b1c1d3815f00e206440fe829f0f52106c0fb817510ee0ddc27184fd1a7507de20d884b10d6088c17a4147802a08140ac8a5d05160b641998409050e0c042c98147074e0eb411881f703f601220fbc1f7094605d443b8d4883ef128c0ba847108e6126a0aec28b002a07dc0ae44ef8ece1df407e8784822f009408b44c78e3e010c059869282bf04740af444380e20cea161c443040901c66ec80710236398c26380210586394a274c48d0a11137e1a48204826b04c45c38ca7026a333226cc4810a12385a024c049027506162a2853d086e061226ac7bf0216212a259c4b304090f361e683c288ff15a423f44cd97da31441c38c4689932ebc0598c30897f30d40598bb2896737040fe44b1964e079c118412798f6351c6a781271991100e69e8d451a3e012c68142c1858212b41a2411f895205d2039c11f00e508462198211080507760ee8c38895f0be43b944ab9992353c680888f176112a664c8d7d070e35c2041c0b301050e2666e84271959031e1c480c719b2111c66b44a7947604e44eb44a382ea106c27187a88657139c593832a85b7000416d82ed12c90d461a882eb05da2f721e4c3c90f65127e1e782f482b307dc0ac43f78f3e1eac1fb87a4893b0b841914485890a3322226c44d17210dbe1b782ab0461113666e811719dd05660c0817902b105360a6844c86a32f0417c8d6685ef0d4446542f58eda1f8c1a887ee81530294054429f8ad60a7a174c21f09b90a6e2b4829a829b0bdc17482f5177d051e0a681470259126e632817d101e2014210400582f60012243c0b30fa5104611881e7046901f602e80af00f91006059894e844f089c24d4395890e053a1c4c0c7089e112c6b3437d8fa2204c4638a1311210b862b982e086ef0ddc1be8388855705bc6f341bb855606ea1c4cac919b10dde6788aaf19a90aae1558377072a10021bbc2ab0822358a113c22707120e2c69d42279a9e0e5469a41bb844e06ec6b283771aed126e6a58d53071e34da091c12307d9122641b83f71061121e0598c2c839f08540e7437d872a0df4673448599c632dc6708213197d0f261e4882a890720cc3bd8351104911fe2b885790af60c8a200c37f1aad079e0f38e8e87e7063c12443718f9210041b842518332088a0bec8b71ab632541c18c8880931214128804902f90c4613083f286130c2418888bf18790fbe1f7847f11ba09c440b447f84da09ac41b431f863e1d9412441959d1e14b43e4406b80d6065223ec00109fa034223dc013127d11de4e1814088db0d3c08d84d6852b0a5423687ae852b09ac14a44738166203a21bc3ad086d11c6603816b187911b613687b688d7385448d446589fa378a1b5c16f06d50f261e4882688bf07845ce41358e3e04d42fb445b94b617fc38f44438962110a226c44d17b20bac5de444d85f20bb46b04445989e3004609843f16cd110e05581fc887f112c52d846114ad10f601c80cd01d6022c01044378276063c27d442b801e) (ReplayFast.packedGroup 6 0x5f40c2404d860e0ac41828329056e16dc03d827704f60974050816d0a9e0a5c70b8217025202f40c282fd0709007e0578435003e0ca40a0401f846210d42db827b0e8601ec13b825d040602840b680bd0a9e0a5c519800f003e013453441858a8e14fc246832280df01bc0c2417d80161cc431887468253214409488d102fa12a2094c0bd0e860a34317866f040607dc09484a907f220d43da83a5105d06160578435066e0506063814d028104a64438185038a22d2088c01d03fe08c40dc83dd07ae04a4118854f07ba0bec15883d7073a01ec2db8d81046209dc13d80af0a8e14fc14b848d1c2e0ca41f883a9093a0bf43a78213089a04040d587c51a5d02f63a1820300061efc43888531096210c3fe885d10d20444141832f0179007e043801f051906e6118801d066e0f741eb8129846e0c0200fc62b0c3e2c3a00ec1ff015e007400f8129075e0ccc0dc4129815e04a40dcc0c703670c1c0d1c14d086a05060a084fd1a161f4c5de414199a632ac4b18b8e825308c410185b704fa264422a830b0eee0c9a090c1b10bda16e404081b9001229ac5e641198162002402f89e31795007e118825d040602dc05c8089011a023c13e8337060e05342c9801f0e7e099c0a081d8803f10d40d98119086a0904090401d83fe08c4101812913ba16dc00f803f04320f741eb829d06020afc00e819f0616027200ec25d04fa1d0c236840b06f6068c00e844304b6143c468846b01f6396c4894193909621b427a86730c6a0a3442e4085832613f404287c50fa62e620c9c4fd010a1f4c5b1401f803e0ccc1d7401f8b6e08c413e801f069e14b408d83ca803f08c413e89dd0406164c20583dd07ae0ac417d82230ae215cc12783bd0642007c08a4121872e064c1be8601051a18bc31686bb0d4208e4090855b13c108e63ef8a091041064e3ec881d1186239c0c9866a844716dc1018777044504a60ff8231011e09f419b8129043211b2094c337011e023403a8231081608641ee83d703460c041438239058e04a20a0c263028108e63a9874d0dfe092c39b4237875a0a5a10ac01b042a0f8a08cc119069d07661a681d90281088e1a1835a83b3041421282bd03b107c60b6899103e1027e131809e84330f5c53d83dc81af0eac06b40ff91321f6c07f87c6842f0ec423384d309f5084e6b48bd11aea229c67241fd8082261c18a8a4683f30b44167800f13bd06ce430884910b221943fd828f10cd06ae1c3837f18be327c5be88a71919066643a83fd0ff904d669e8d51026a332a0cac45702a906164688901122e20a444388811b7105f652c881682bb11fc1de414789b21dda00bc1d503ae005c1ba413f8ae2159c20c413184de09b4135883a81bf016406f81990f1d037e02c87d4814f12941904085981a078467b407188be2e3a002c005002a01c404284530a8214ec2758205060e0c0414582ff086e0612049c2bf084502160028147045201c42a78277060e0c04516808507ad01c6002840d05be0c1c0028147045208741eb820506020a1c52e83a700e20a2c4c88339012600fc0534093865a09f42058a7b09ad02463c782f711b10016002848f06020c1c25d84b505b200541c982c504720e9c1d682e1081e0004736813109d60ba40be400589220c1c1df8301097a12ec10084b505b200541eb82bf058a0b1c1d383ad0192050c002828100b202441168229043e0c4c06f84b90a1e15dc21e81b30126229444687ab0fe624c448688c1125613cc04a84a101ee2a6c157409384da04fc0e7862b07ee187c0ae8800812300540ca87650126024448d8421101e00a40be40918b1207d4315862d0c3e1a840488800812708ac1da8405030605ec52a409183460fd419c81ab1b0205f445a4005802a12ec25e8491060e0c041eb83ad058a050c06483a7058e0a1c25a82d9000a038446887d5112a1e3c46d825111b9001600a8195000a01d4048808b080a08740494005807e3604002822b02fa2342002c00502c9065613e816503060004098819508c907de49487ed074a247a0eec91d0fd20e9448841db91a623543c688cf063620520bec0c702f9072e46988cd11261f940e583a48367217402c81b2839f09b470a41cb9a1a26a20d9c85d10e60fa442e81f509aa18ba098c041000204c452081b301a1037e16283a709ba0322049c0150042037c0494185831a0fca0a4c1650309029e0538148839311ec4ec41c38f021dbc3be87870f0a284c3b3417d884205f420e8c64836f0d843d741b388c206f208ec11d186506b615280fa832b0cb4188840a832307f411e81c882cf31fc62b8c6b16e22f9c2258068823b30a460f8c470426310a023cd4b1a8e30cc6a1804718f5037e08e80de82171634085415f877e0bba00fc01f043104fe2c48a6e824f06b4154411f85de0c7208bc42d036d044e0ed81d882170f3c50d40fb891220a203fc113187101be19b8306800f03ec003814708aa0cdc159832900de08141a4828b0342057c03f80ef027e07e4085407f840a0d2414582311b02042c2408dff0eee0354297811706e2049c241811f02ea04f4266406f828e115407d800700de0ca4159833705b204bc6c2816101d617e410281ed043e07243bb827907c6016c03f815f8f52127c0ba407f80f201fc6008b67189e116c609407f80fe07946a68d4f1a022ec4223848680ff)))) (q (q (ReplayFast.packedGroup 6 0x10401584b5021101f60a38040801339fc03e800105da0024068813300c6269c4cf81df02d500260008041019a02940598009148101f673f8981000239b44ad894f12ae077c40585ed0c8201f40318149128501f64a7895b1cfe255c4c08e8b000204cc4a4807d0082118473984b50379029603a814101490526224819a828f0334520414183ca0eca054c0a9068d018614284f300c1019e14c80670da9042617981b481f303e419f40978212025c1cc83811ae504de17c8102826b2f9c63f810318c5046e101877e81cf376408d835f01cd015621a805a808b011402a41178872045a08fc54b023d04960928406826312046ff41198406046208bc441022d0406080813101320e04625413186fe0e645f5412d86fe2de2094c20b025231841c08ce682530dfc1cc8c5a823307fc7268119011104862408e7f08ed047e73f827309a207ec26c411983fe0b942298221028d02961d980d103c62852042cc051976078c36d4059895a0d1416582c100b20534214834901420adc2fc83c7014a02144b684c10232047c09083a10875047e0978197149610ec08f813705f22e740f081928243047c17c8bcb173a078405b411f97b201a46944119889e112c6bf83330aca08ac02d40598582016408ac8f90b1a231202cc4ad058202841a282b7059623bc47c87dd118a0e943388058810b12b4218811b0109042604b84a880130bcc224800881332e04651809918c1015602f8025016602fc4a940098b5a002402a409980520be463484610896010c0848bf30166091402b84b50b56363c0df81ed0131042608283371915041617c84fc820702cc1ea40fd830205e40ad40bf8c8a165c022833d017e0aea076c26302b902c624882dd01910086010802704c6040c058406f86061e4a031c06f02ae01d419b80d1045a03b403780fd020a00041c780630706010473983dd015e255416c849912dd0416000807501a211445638e7b1ce62a44057835103be07f207ec075066e034419b887f000101be0768e73045208b4076833700ea15dc2bf856f0aa22644047833108fa028416c806f05b503b6076806304060cdc002843481db080c19b800507b9037619b800481af0f6c43a402f805e0784538406b820a01aa063c457074102f61cd81c081330be42258205015e1f4a01accc119f634cc22580d7174e00a417c8043006a30ac05986d7048a16ac25a8d8f01321c7a01ac03518e633046998cfb08c22e9c17c844b017a34c406e84b508de17c434f81ed0bde1fdc0ef80c681bb34cc5d38cc119f6010c06e81ed0b9a363c53340dd81ae081201accc11a6633ec5d382f90896118452d8599006a17942f381091b1e166c722846f135213cc25b891481af2aac00e40cd81660da2063ce4d1a29019622587f705ce019205ec1511556033202cc05903e902e606b812c816f00bc15c82f080b70f0402d40b187760edc2b4857107e2045202dc16100b61ff204fc5490769027618c833b1c7a0b0415882608113174c00e4085938617e2037c42b05a5012611780fd03ca0a8a00ec01d00de08a40068049033e03ac076809c8093007410f822903fe01bc05784e70c0a16dc129808905b2021406d8048810b087c11485b704a600341018333065211540f880db007a2c9c4ee800d015e02c404283350a1a0cac04f8050816302bc1eb82fb077a04d404fc29b0359022610f8229015e0d7404f80890091027e1ee814c811b023c066408992ba13a4352406f811e033400e405b80b6396420a405b98f630cc09c8d4a8093031c00f804909fa329c0218b8680931fc400f85ad09fa2e1a00fc0bd1985007600e821d0092007c00e821d040e02bc04489dd0b6e07fc037805b05b20c1418382b706520ccc0b6829b0f920ee419a8085011a027c15681e50999027e0e5826b105102366c080af10d60ab426681190241016e057805b018e068a02dc495091a16dc4ee807b06520ccc050816d0536016c1dc8a2f086a07e40088a690c0a020e1e0886280b70a6c3a185b713ba081c1018e8f09b603741b985550a4609641dd818f0c0a160c02d808303e607d4317861b082e2b141e889a91135020e10180af010a021c1078e5904d635ec67480b1189901be00e801f011207fc4ee807b043a0f74046830100de15140a4406f818e0b642db80af0676086408d80831bb621ac06d806e811b125417d833304120e440ac829b077902260578089011a0cdc06381b3003a06bc1ee80b70172027a026c8c504d6207a00fc01d043a007c024c08f0099007e00e821d0092007c1f785b7035e080c0578085086a143418382b106520ccc0f8877701f706b4028408587ca12aa00fc049010a036400f8339066e03560b881cd023e13f2042c01d043a012419c8337044e0c1c0a688e880930fbc1eb80d507ba0b64101859303fe007410e81af015e0f7c07d80c7060208641d682bf06aa2944024814f00de021440640fb8b6e0b6410180af05620bec194833303e21ddc09a80fb06c6043c36d87cf16b104460cc886a81ab0f7400e81af016e02e4044808d013f035401083d7058e027a05eccfd0fa62ea2037c14f010a043c5968b86809b067c134401f803e0a541e7813111be09c440c401f864a0f3c1f3401d846209740ff801d04f61d0c088806f003e013434a828d0c56181c19a817f0a1a0c1c158807b04ee) (ReplayFast.packedGroup 6 0x2140ef81e51845005e00d80170411006e0448005002e023401e8455002a006c24584bb097a11fc1148037009602c201bc177030e361c066401b845a00da00bc089000a023417d8017058a006c25e859280370014116803d08aa005400d848b006f08a4003401b892e11fc12484bb008a045c1dc82291b0e139a00bc01b015a122c04480050652067425d84bd018a12d417d808d05b20804112801705ae04ac219805d049e0b7c19a806907ee00dc2228077016601040f28b8e80d331346748d7b17ae3444012841e803702b425d8089000a12f40628329011a0bec100801b0246087c114822d066a0f0401b8485023a35f45eb8d27089e01a2056c089000a11543bb899113e612ca046c0dd011302341168088814f120c03c826b0121027626f879280c3264420682a68083353c6808d4d186604dc5d8401b897612f4002848b066e0ca419982b308aa0054030809d04220924053899d0ae202c416480d30172006c05681a10081018625d84bd000a122c19b833308aa0054037806104fa02040d6833507ae0e141ef4081864211fc0a1406f817a01141c64061897612f4245800506660acc22a801500c2261406c812503de03bc04082490042029c1eb4061800a0cdc19980610222332c68f8d51186a12fc2314061800a0cdc19980fa80a3014402480b300ad00de06b886a806305d41e787a8805700c4015803716b5015e3bd83fb0f55010e2a4854b00de361429d806100ae02ec102853b0a820184021845301e901be0478337000a01ba07ac4eb001501be29d854100c2010c02b808f0a96003407a879280c3152c2a48061045a0582030c08f066e0cc424984cb0af2152c00684530a76123404b847f068a0f5c037400b83da002c17f40038006018207ac4eb09da0c5a074c78310c60d4c43840d582be0352072c8fb103e0ff4474409788a61504246805d04910086010809711160262068cdcf013204b45be4021812e12a404c837f192100060008020819b00041d1406b800201aa04fc001013d0236000808c819700040c240c780020ed2062c0010555030e000836e817b00041b540b980020d2a05bc001027d02960008322810300040b4407d80020592033c00105a9019600082cc80c7000411f405d8002063a02bc0010195014e000818c809700040b94045800205ba021c00102750106000830e806b000405c4027800205141f5814b004d00be27584ed049100a65b8802917ce0cdc63a8c7f05e613f462b402998ae01d40b38119026200bc04c8c7f05f200a422a832918f2011463b80350eee0ccc14f8c7d0bf21e4c0ba82fb071631ea01acc7f05f2009403a84b5026900be0598c7f05f200a422a844b004a01d40b3802f18ee01141948c78805f000463f8c63048a12d409f8777023e15040c78126805331fc0828c74803b0074000c035005200040178195148205ec0c1894f0082264c19984a702b6174c20084ae8083000401780c6805300a401a8001005e065422b82b50742260452680111286112c6d885ed0b7201044a18001005e06544a482890516075402b804b12ad00a6000803508ae00bc144828b056a0e84008802903aa01044cf822b03be0eca020c22b028100a60178001006a115c1d08221032a05ec0c1805702b600a43fe898d13fe04f411589e48053000422b802f0742014c3fb85ed0b72112c01482890516010455189a3027239f405b8a7714be2a62020c7f70bca198c00080410652000422b802f0742271415a80130aee060c4d983f103a226e41c081a88083030c3fb85ed0b8a112c000802f08ae0ad400980290082010c2bb8183034a018c58883f10272074407483811609014e0148041000200bc0ca81a705120a2c5028aa71396030c0d885e50bda17142dc8057169204e473e80e500a62a3c52f8b1680af0ccc000404b9cfa04e44bd403b820e0e7a01ac035005e28bc000403580020104011803b00ce12d401a8993129e291c09b8a40806b019c00083290046000401d803d096a012c73f818b061a00d2025c041131a28144a48137013100d602b80010076008c02081a7009600d40618db10bce17bc2cd805d08c211d417c898712d2255c262829908f2178202ec001007601044e58981162e2a3c02181e10349015e2258934806b01044d18959154e04dc01a404b800200ec009800f005e01041448e910436015c10e843300ba0504169804300962c5c0328af0809701040d280c515062bd43cc804a80cf000401d85d31ce5015e000803d0076008c02081a7128627444e5898d1366267c4dc844700ae11e4261806680bb00041ac896e80af030c06289a31d2226e2017c02f066e0002017c2d9008201f42e9802f1ce612d44e5843f132500be2e98e7300fa02cc012804100860b6402b85af0b6a12d473f80b3004a010402e8379005e2a3a02ece7f016600940208a41142a040c02e8a47010208ac0f183b280fb250c2e9898105b239fc4ab8e73096a01f434f85ef129e112c0f082f080fb010423a844b129d018e19480008013065c3b881b6800301f44c080a500c601f40048001129e25240c4817b051604841158957130e078417580f4814b08a4004406380fa04cc031894280fb002403e8229026501f6745804100860004015800900fa0bcc05280af00ae16cc321822904561f344eb80bd148d0296000807d1ce6)) (q (ReplayFast.packedGroup 6 0x124c0008229000600140a68009006d00060038003000a12d400680210022003c0098001045a009421a801d002a23ec475800b0a6210ba00ac00d001e000c0028013086a000400880830022001c0108003000a004c47d821f0406037c10085cf0056218c28781cf08b9004e00384bd001a003c0088003000a12ec03e8013013e08c44748411046a08543584013800e003410081611c9a003c008802100060014004841111d1003e001800e801b001c249800c8023000c0a6800f800a0f72006c003002600340038201001e139c302400f800e000c002895d001a080c0e48003004a001400384b5001e0044067811a80270fbc3f840118036043c0da83c4801b0fbc0018005001a1fc4072802e801b001c0018005040212ec25e820303420fbc3f8832d001a1204098860503ae002420588e900da058c26b80350145003600180070672009400284b50fe2002400f40038026120422a8011000e080c00a84bb097a008400183330402075c2ee8081001a0cdc00b8d8105b212d41eb8335035a35ec688841f19d1004e0108009000e004400b832900060b64101800d066e12ec25e84b5004e0ccc00c8013002a008c06983670185008e6c08125004626140074027804200240038203001a0cdc00880171b02000c16c84bb097a12d403e823103ce013c1998023001e040406c402380a21ff40e180b316b1002600384bb097a031a001c021001a0f7c0038203001a004422a8201097612f400a8003090218140eb8081034201aa001c333001a001c10180210012097c13e82290456000c12e801108aa080425d84bd002a122c040806f01a2221c0ed8023051a025431985bf016a1ecc1e4807a8043124c003400384ba00440038203001a0cdc22a8201097612f400a84b50926122c194827d04be020403783330012360416c80030166015c011802105f601da011c05703b61e7433587a0800700240118101110e076c146862f0c5618b433786070c0607a40f581c7004e113c6d885e50c8a01a430e889f03ba144412584a10136162441588030792107c00140239822311420f8bfc803f00a400f80490036043c20f8040803f1ef43fe4011800e122c22a82b50022089424981550666003419b83dd086a016c1ef825f035a0e12007cbf7007a30da006c01f001a09742b284550666018a006c0070406007c25e802d01be159422a84bb002a12d419982b502aa124c2458329001e004401180fd02c20894186843504563924119845d0066003428780a500ca00c2019c07116cd00360068c4f05f20072006c0b3001a083417c835715621e22018c3c714d2218c006801c805b0f7400fc00709260ccc00f4027982e107c62a401f800e080c06e8007002e05843c880fd065236040978455040212ec25e8203002a12d424582b304ea08ac0eb8073003e0bec1eb80ed07220c7c037401f85b2005401c8335003a00340058783018202cc121401d989e300420f8c12801b002c0f08b9d1a5633e40818d28801732ac5c78ceb020633b2003c01d000a003422a800b132210343bb849713e6164c00b89970566014c00384fb043a01741d482170609002e006801d000a115400a801f000e09ec01683bf05f6009c24182f501221ea403c817507ae042c246804b1266038c23f803b040a03c407b800b077a0d94451402d803a003400f800704f608741148005066e0ca4019803f09060bd404887a902ea00c449980e3005a0264647803b17da31c4270829900be03ca01fc2bf004d00ce006801d066a007c003827704f628b424182f501221ea40ba893301c6228401d401f801a0074002832908aa0ccc05b822b045a010c2758337003e00cc19a83d7008e08141a480a6803f005404982f5014e120c0ba80e30051007600f800d040a00747258792803b0034102801d016e0054115822d044200fc026806109d6015404b80e71465013622985491d2e1ddc4f98190803b00740068793040a0d2419882c3049a120451681d30156394c00f822904ee09d40d0803f1322044c033401f801a007a00ec00d003a007e194809c803b00343c9800d040a0d2400f8a2d06be03a411883dd029a00746f78435125a0134475401f801a0b0c102834907ba053400e8dd5042a087c1b8401d865a06ec474400d80fe023c08c801d0442003403f80b70456095422982910aca01d4057874301b61fc408a83310142218c0438da109fa34e4225801e80ff0074006811900fe152c2a4805587ba08b402a407f932e007203dc0f9021901de09480d1020207840598d2d06da3492031c15502c101760c88204800b00340024039856601dc561400d801a0072017cccb09fa34da006c02f0072152c006853b0a82114c2468062805f00e42a5800d0a761504182805d091a00ba031c07b014a0f5a01cc453040618a2013c3010652137a000c22d003a000406e808b01d605440068039004e1e4c19880a88003018c075807f007205440068153028a052c198808b000101fe1018063045a0cd419b80dd029a045407f833702a6038425e84bb018a06ec3ee803b1185018e1eb8063066e0a1c1ee406387ba051403180dc80ef13dc08b406985c602fa025c4950195010603f813717ed00f620f8c0a8057120447081d6802f0ccc00b40258056189c5c4802517f100ce2678340805b2aa4019802c806f0354474401b8db6) (q (ReplayFast.packedGroup 1 0x8a40078003000a053400688e9046a011420988fb0672009410184b5065a032422c8059048e39242718d628017003c005400d8006001421a400b800e) (ReplayFast.packedGroup 0 0x384bb097a0004005854f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20625 : (runProg 6 (evenMask 217) (s20625,get4 s20625 0) p20625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5098 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6155,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6912 u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3527⟩,⟨⟨(R Z270 u38 38),(R Z5463 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6312,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7127,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3739⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6599,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z3085,(R Z7348 u83 83),Z3085,Z3085⟩,Z4170⟩,⟨⟨(R u79 Z748 79),(R (R Z6018 u68 68) u116 116),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2143,(R Z6747 u68 68),Z2143,Z2143⟩,(R u127 Z3263 127),(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5155 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6194 u82 82),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2515 49),Z6942,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3591⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5639 u48 48) u91 91) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),Z7169,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨(R u79 Z647 79),(R (R Z5857 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1906 102),Z6654,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3153 127),(R Z7441 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4354 u48 48) u112 112)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6043,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2210,(R Z6792 u68 68),Z2210,Z2210⟩,Z3324,(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5316 u86 86) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1464,(R (R Z6222 u82 82) u116 116),Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z7008,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639⟩,⟨⟨(R u1 Z411 1),(R (R Z5704 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1797,Z6520,Z1797,Z1797⟩,⟨(R u49 Z2917 49),(R Z7226 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3863⟩,⟨⟨Z694,(R Z5943 u116 116),Z694,Z694⟩,⟨Z2016,(R Z6680 u116 116),Z2016,Z2016⟩,⟨(R u118 Z3214 118),Z7704,(R u118 Z3214 118),(R u118 Z3214 118)⟩,(R (R Z4576 u48 48) u112 112)⟩,⟨⟨(R Z941 u20 20),Z6083,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2245,(R Z6847 u68 68),Z2245,Z2245⟩,Z3412,(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5375 u86 86) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1503,(R Z6264 u83 83),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z7052 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3696⟩,⟨⟨Z459,Z5762,Z459,Z459⟩,⟨(R u40 Z1824 40),Z6555,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2968,(R Z7267 u82 82),Z2968,Z2968⟩,Z3955⟩,⟨⟨Z722,(R Z5991 u68 68),Z722,Z722⟩,⟨Z2108,(R Z6720 u68 68),Z2108,Z2108⟩,⟨(R u63 Z3242 63),(R Z7760 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4718 u48 48) u112 112)⟩,⟨⟨Z1082,Z6118,Z1082,Z1082⟩,⟨Z2300,(R Z6885 u83 83),Z2300,Z2300⟩,Z3465,(R Z5020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5128,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1247,(R Z6160 u116 116),Z1247,Z1247⟩,⟨(R u102 Z2394 102),(R Z6917 u83 83),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3538⟩,⟨⟨(R u102 Z277 102),(R (R Z5495 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6334,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 Z2781 118),(R Z7134 u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3756⟩,⟨⟨Z580,(R (R Z5832 u48 48) u112 112),Z580,Z580⟩,⟨Z1871,Z6608,Z1871,Z1871⟩,⟨(R Z3095 u28 28),(R Z7356 u83 83),(R Z3095 u28 28),(R Z3095 u28 28)⟩,(R (R Z4262 u86 86) u91 91)⟩,⟨⟨(R u79 Z752 79),(R Z6027 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2147,(R (R Z6754 u68 68) u82 82),Z2147,Z2147⟩,(R u63 Z3268 63),(R (R Z4831 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z6202 u82 82),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u113 Z2525 113),Z6966,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R u79 Z344 79),(R (R Z5656 u96 96) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1734 u38 38),(R Z6440 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z7179 u82 82) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5864 u48 48) u112 112) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6659,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u127 Z3164 127),(R Z7480 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4466 u91 91)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6060,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2218,(R Z6829 u68 68),Z2218,Z2218⟩,Z3328,(R (R (R Z4899 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5342 u86 86) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1471,(R Z6231 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z7023,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3645⟩,⟨⟨(R u1 Z423 1),(R Z5716 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1801,Z6532,Z1801,Z1801⟩,⟨(R u49 Z2932 49),(R Z7243 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3873⟩,⟨⟨Z707,(R Z5958 u68 68),Z707,Z707⟩,⟨(R Z2027 u104 104),(R Z6690 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 Z3220 118),Z7722,(R u118 Z3220 118),(R u118 Z3220 118)⟩,(R (R Z4636 u48 48) u112 112)⟩,⟨⟨Z1027,Z6088,Z1027,Z1027⟩,⟨Z2252,(R Z6855 u68 68),Z2252,Z2252⟩,Z3434,(R (R (R (R Z4987 u48 48) u76 76) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1510,(R Z6276 u83 83),Z1510,Z1510⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7067 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3703⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u40 Z1829 40),(R Z6560 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2990 u26 26),(R Z7283 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u15 Z730 15),(R Z5998 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2125,(R Z6727 u68 68),Z2125,Z2125⟩,⟨(R u127 Z3249 127),Z7783,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R (R Z1100 u24 24) u54 54),Z6131,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2326,Z6891,Z2326,Z2326⟩,Z3491,(R (R Z5041 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5137,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1259 u26 26),(R (R Z6170 u82 82) u83 83),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6924 u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3557⟩,⟨⟨(R u102 Z291 102),(R (R Z5598 u91 91) u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1630 u24 24),Z6346,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z7158,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3769⟩,⟨⟨(R u15 Z621 15),(R Z5842 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1893 u38 38),Z6614,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3127 63),(R Z7388 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4271 u86 86) u96 96)⟩,⟨⟨Z758,Z6032,Z758,Z758⟩,⟨Z2151,(R (R Z6760 u68 68) u82 82),Z2151,Z2151⟩,(R u127 Z3292 127),Z4863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5183 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6211 u82 82),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2530 113),Z6986,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3617⟩,⟨⟨Z364,(R (R Z5668 u48 48) u112 112),Z364,Z364⟩,⟨(R u102 Z1750 102),Z6502,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u127 Z2852 127),(R Z7191 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩,⟨⟨Z677,(R (R (R Z5871 u48 48) u112 112) u124 124),Z677,Z677⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6664 u116 116),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z3196,Z7587,Z3196,Z3196⟩,(R (R Z4498 u48 48) u112 112)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6067,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2229,(R Z6834 u68 68),Z2229,Z2229⟩,Z3357,(R Z4911 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z5356 u86 86) u106 106),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1491,(R Z6244 u83 83),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z7030,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3661⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5734 u48 48) u96 96) u106 106) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1813,Z6539,Z1813,Z1813⟩,⟨(R u113 Z2947 113),(R Z7251 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩,⟨⟨Z714,(R (R Z5964 u68 68) u82 82),Z714,Z714⟩,⟨(R u40 Z2040 40),Z6700,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3226,(R Z7727 u116 116),Z3226,Z3226⟩,(R (R (R Z4660 u48 48) u106 106) u112 112)⟩,⟨⟨Z1048,Z6098,Z1048,Z1048⟩,⟨Z2262,(R Z6870 u68 68),Z2262,Z2262⟩,Z3451,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1520,(R Z6290 u83 83),Z1520,Z1520⟩,⟨(R Z2671 u20 20),Z7102,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3722⟩,⟨⟨Z512,(R Z5777 u124 124),Z512,Z512⟩,⟨Z1833,Z6570,Z1833,Z1833⟩,⟨(R u63 Z3024 63),(R Z7289 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u15 Z737 15),(R Z6007 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2134 u106 106),(R Z6737 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3253 127),Z7833,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4757 u96 96)⟩,⟨⟨Z1142,Z6139,Z1142,Z1142⟩,⟨Z2345,(R Z6898 u116 116),Z2345,Z2345⟩,Z3498,(R (R (R (R Z5052 u48 48) u76 76) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5146 u96 96) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1280,(R Z6176 u82 82),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6935,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3572⟩,⟨⟨(R u15 Z317 15),(R Z5611 u91 91),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6418,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z7163,Z2806,Z2806⟩,Z3794⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1899 102),(R Z6619 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3139 63),Z7435,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R (R Z4298 u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6038 u83 83),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2155,(R Z6783 u68 68),Z2155,Z2155⟩,Z3319,Z4878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5190 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),(R Z6216 u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2534 113),Z6991,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3632⟩,⟨⟨(R u88 Z393 88),(R (R Z5694 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1786,Z6514,Z1786,Z1786⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7198 u82 82),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3859⟩,⟨⟨Z689,Z5934,Z689,Z689⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6675,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R Z3201 u54 54),(R Z7694 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4534 u96 96)⟩,⟨⟨(R Z889 u26 26),Z6078,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2238,(R Z6839 u68 68),Z2238,Z2238⟩,Z3378,(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5363 u86 86) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1497,(R Z6256 u83 83),Z1497,Z1497⟩,⟨Z2594,(R Z7043 u82 82),Z2594,Z2594⟩,Z3670⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5747 u48 48) u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1818,Z6548,Z1818,Z1818⟩,⟨(R u113 Z2956 113),(R Z7256 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩,⟨⟨Z718,(R Z5978 u68 68),Z718,Z718⟩,⟨Z2083,(R Z6713 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3235 63),Z7755,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4702 u124 124)⟩,⟨⟨(R Z1072 u86 86),(R Z6104 u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6875 u68 68) u116 116),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3458,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨Z261,(R (R Z5417 u86 86) u124 124),Z261,Z261⟩,⟨Z1536,Z6306,Z1536,Z1536⟩,⟨(R u49 Z2719 49),Z7120,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3727⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5784 u48 48) u112 112) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u40 Z1837 40),Z6583,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z3061 127),(R Z7302 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z744 79),(R Z6012 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2139,(R Z6742 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3257 127),(R Z7841 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4763⟩,⟨⟨(R u88 Z1158 88),Z6150,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2355,(R Z6907 u82 82),Z2355,Z2355⟩,Z3506,(R (R Z5077 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5120 u91 91) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6156,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u102 Z2382 102),(R Z6913 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3528⟩,⟨⟨(R Z271 u38 38),(R (R Z5469 u48 48) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6326,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z7131,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨(R u79 Z556 79),Z5823,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6600,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z3092,(R Z7349 u83 83),Z3092,Z3092⟩,(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R u79 Z749 79),(R (R Z6019 u68 68) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2144,(R (R (R Z6748 u68 68) u82 82) u83 83),Z2144,Z2144⟩,Z3264,(R (R (R Z4795 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z35,Z5156,Z35,Z35⟩,⟨(R u90 Z1320 90),(R Z6195 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2518 49),(R Z6943 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3595⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5643 u48 48) u91 91) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),(R Z7171 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3827⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5858 u48 48) u112 112) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1911,Z6655,Z1911,Z1911⟩,⟨(R u127 Z3154 127),Z7443,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4426 u91 91) u96 96)⟩,⟨⟨Z811,Z6050,Z811,Z811⟩,⟨Z2212,(R Z6810 u68 68),Z2212,Z2212⟩,Z3325,(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1465,(R (R Z6223 u82 82) u116 116),Z1465,Z1465⟩,⟨(R u113 Z2540 113),Z7011,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3641⟩,⟨⟨(R u1 Z414 1),(R (R Z5710 u96 96) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1798,(R Z6522 u116 116),Z1798,Z1798⟩,⟨(R u49 Z2920 49),(R Z7238 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩,⟨⟨Z695,(R Z5954 u68 68),Z695,Z695⟩,⟨Z2022,Z6686,Z2022,Z2022⟩,⟨Z3215,Z7707,Z3215,Z3215⟩,(R Z4582 u124 124)⟩,⟨⟨Z1023,Z6084,Z1023,Z1023⟩,⟨Z2246,(R Z6850 u68 68),Z2246,Z2246⟩,Z3417,(R (R Z4955 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1504,(R Z6270 u83 83),Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z7057 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3697⟩,⟨⟨Z472,(R (R Z5764 u48 48) u112 112),Z472,Z472⟩,⟨(R u40 Z1825 40),Z6556,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2977,(R Z7278 u82 82),Z2977,Z2977⟩,(R (R Z3959 u48 48) u112 112)⟩,⟨⟨Z723,(R Z5992 u68 68),Z723,Z723⟩,⟨Z2109,(R Z6721 u68 68),Z2109,Z2109⟩,⟨(R u63 Z3244 63),Z7762,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4730 u124 124)⟩,⟨⟨Z1084,Z6120,Z1084,Z1084⟩,⟨Z2303,Z6886,Z2303,Z2303⟩,Z3467,(R (R (R Z5032 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5131 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1248,Z6166,Z1248,Z1248⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6921 u83 83),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3542⟩,⟨⟨(R u102 Z282 102),(R (R (R Z5504 u48 48) u112 112) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6335,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z7136,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3763⟩,⟨⟨(R Z588 u28 28),(R (R (R Z5833 u48 48) u112 112) u124 124),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1885,Z6610,Z1885,Z1885⟩,⟨(R Z3096 u28 28),(R Z7357 u83 83),(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R (R Z4263 u86 86) u91 91)⟩,⟨⟨(R u79 Z754 79),(R Z6028 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2148,(R (R Z6755 u68 68) u82 82),Z2148,Z2148⟩,(R u63 Z3269 63),(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5176 u106 106) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z6203 u82 82),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2526 113),Z6970,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5659 u48 48) u96 96) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1735 u38 38),Z6446,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7183 u82 82) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩,⟨⟨(R u79 Z659 79),(R (R Z5865 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1957 102),Z6660,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3165 127),Z7482,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4470 u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6062,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2219,(R Z6830 u68 68),Z2219,Z2219⟩,Z3351,(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5348 u48 48) u86 86) u91 91) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1478,(R Z6232 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2545 49),Z7026,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3647⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5728 u48 48) u96 96) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1808,Z6535,Z1808,Z1808⟩,⟨(R u113 Z2940 113),(R Z7244 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩,⟨⟨Z708,(R Z5959 u68 68),Z708,Z708⟩,⟨(R Z2028 u104 104),(R Z6691 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 Z3221 118),Z7723,(R u118 Z3221 118),(R u118 Z3221 118)⟩,Z4646⟩,⟨⟨Z1031,(R Z6090 u116 116),Z1031,Z1031⟩,⟨Z2256,(R Z6858 u68 68),Z2256,Z2256⟩,Z3437,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1514,(R Z6278 u83 83),Z1514,Z1514⟩,⟨Z2658,Z7071,Z2658,Z2658⟩,Z3704⟩,⟨⟨(R u90 Z491 90),(R (R Z5772 u106 106) u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u40 Z1830 40),Z6566,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u90 Z2998 90),(R (R Z7284 u82 82) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R u15 Z731 15),(R Z5999 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2130 u106 106),(R (R Z6731 u68 68) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3250 127),(R Z7784 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4746 u76 76)⟩,⟨⟨(R (R Z1102 u24 24) u54 54),Z6132,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2342,Z6895,Z2342,Z2342⟩,Z3493,(R (R (R Z5043 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5138 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1260 u26 26),(R (R Z6172 u82 82) u83 83),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6927 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3559⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5601 u91 91) u96 96) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6406,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z7159,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3773⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1894 u38 38),Z6615,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3128 63),Z7412,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4282 u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z6034 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2152,(R (R Z6763 u68 68) u82 82),Z2152,Z2152⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z4864 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5187 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1355,(R Z6212 u82 82),Z1355,Z1355⟩,⟨(R u113 Z2531 113),Z6987,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618⟩,⟨⟨(R u40 Z366 40),(R (R Z5683 u48 48) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u102 Z1751 102),Z6504,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2855,(R Z7192 u82 82),Z2855,Z2855⟩,Z3849⟩,⟨⟨Z683,Z5882,Z683,Z683⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6670,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R Z3198 u54 54),(R Z7631 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4510⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z6070,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2230,(R Z6835 u68 68),Z2230,Z2230⟩,Z3359,(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5359 u48 48) u86 86) u112 112),Z146,Z146⟩,⟨Z1494,(R Z6250 u83 83),Z1494,Z1494⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7033,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3663⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5736 u96 96) u106 106) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1814,Z6540,Z1814,Z1814⟩,⟨(R u113 Z2952 113),(R Z7252 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩,⟨⟨Z715,(R (R Z5966 u68 68) u83 83),Z715,Z715⟩,⟨(R u40 Z2049 40),(R Z6706 u116 116),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3232 63),Z7729,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4670 u106 106)⟩,⟨⟨Z1063,Z6099,Z1063,Z1063⟩,⟨(R Z2263 u48 48),(R (R Z6871 u68 68) u116 116),(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3452,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨Z244,(R (R (R (R Z5413 u48 48) u86 86) u112 112) u124 124),Z244,Z244⟩,⟨(R Z1525 u26 26),(R Z6291 u83 83),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2700,Z7106,Z2700,Z2700⟩,Z3724⟩,⟨⟨(R u15 Z513 15),(R (R Z5779 u48 48) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1834,Z6571,Z1834,Z1834⟩,⟨(R u63 Z3025 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4102 u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z6008 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2135,(R Z6738 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3254 127),Z7836,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4758⟩,⟨⟨(R Z1151 u24 24),Z6140,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2347,Z6900,Z2347,Z2347⟩,Z3500,(R (R (R Z5053 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5147 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1287 u91 91),(R Z6182 u82 82),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u49 Z2509 49),Z6936,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3575⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5613 u48 48) u91 91) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6426,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R Z7164 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3797⟩,⟨⟨Z643,(R (R (R Z5849 u48 48) u106 106) u112 112),Z643,Z643⟩,⟨(R u102 Z1900 102),(R Z6620 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3140 63),Z7436,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4307 u86 86) u124 124)⟩,⟨⟨(R u15 Z764 15),(R Z6039 u83 83),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2156,(R Z6785 u68 68),Z2156,Z2156⟩,Z3320,(R (R Z4879 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5192 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1366 u28 28),(R Z6218 u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2535 113),Z6995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3633⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5698 u48 48) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1788,Z6515,Z1788,Z1788⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7199 u82 82) u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3860⟩,⟨⟨Z690,Z5935,Z690,Z690⟩,⟨(R (R u102 Z1972 102) u104 104),Z6676,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u118 Z3208 118),Z7696,(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R (R (R Z4538 u48 48) u96 96) u112 112)⟩,⟨⟨Z934,Z6079,Z934,Z934⟩,⟨Z2240,(R Z6842 u68 68),Z2240,Z2240⟩,Z3380,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5366 u86 86) u96 96) u106 106),Z194,Z194⟩,⟨Z1499,(R Z6258 u83 83),Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R Z7047 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3689⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5748 u48 48) u96 96) u112 112) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u40 Z1819 40),Z6551,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2958 113),(R Z7257 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩,⟨⟨Z719,(R Z5986 u68 68),Z719,Z719⟩,⟨Z2084,(R (R Z6714 u68 68) u82 82),Z2084,Z2084⟩,⟨(R u63 Z3237 63),(R Z7756 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4706⟩,⟨⟨(R Z1074 u86 86),(R Z6106 u83 83),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z6880 u68 68),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3460,(R Z5015 u76 76)⟩⟩,⟨⟨⟨Z264,(R (R (R Z5439 u48 48) u91 91) u112 112),Z264,Z264⟩,⟨(R u90 Z1545 90),Z6308,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7123,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3729⟩,⟨⟨(R u15 Z524 15),(R (R Z5785 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1846,Z6587,Z1846,Z1846⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z7331 u83 83),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R Z4146 u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z6014 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2140,(R Z6743 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3259 127),(R Z7843 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u88 Z1159 88),Z6151,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2358,(R Z6908 u82 82),Z2358,Z2358⟩,Z3517,(R Z5078 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5123 u48 48) u91 91) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z6158 u116 116),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u102 Z2383 102),(R (R Z6914 u82 82) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3531⟩,⟨⟨(R Z272 u38 38),(R (R Z5484 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6330,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z7132,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5824 u48 48) u112 112),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6606,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z3093 u28 28),(R (R Z7350 u83 83) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4186⟩,⟨⟨(R u79 Z750 79),(R (R Z6020 u68 68) u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2145,(R (R Z6749 u68 68) u82 82),Z2145,Z2145⟩,(R u63 Z3265 63),(R (R Z4797 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5168 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1321 90),(R Z6196 u82 82),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2520 49),Z6945,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3596⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5649 u48 48) u91 91) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,⟨(R u127 Z2837 127),(R (R Z7173 u82 82) u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3828⟩,⟨⟨(R u79 Z656 79),(R (R Z5859 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,Z6656,Z1923,Z1923⟩,⟨(R u127 Z3162 127),Z7457,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4446 u91 91)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6052,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2214,(R Z6814 u68 68),Z2214,Z2214⟩,Z3326,(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5340 u86 86) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1469,(R (R Z6224 u82 82) u116 116),Z1469,Z1469⟩,⟨Z2541,(R Z7013 u116 116),Z2541,Z2541⟩,Z3642⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5713 u48 48) u96 96) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1799,(R Z6524 u116 116),Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7239 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩,⟨⟨Z702,(R Z5955 u68 68),Z702,Z702⟩,⟨(R Z2024 u104 104),Z6687,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 Z3217 118),Z7708,(R u118 Z3217 118),(R u118 Z3217 118)⟩,Z4630⟩,⟨⟨Z1025,Z6086,Z1025,Z1025⟩,⟨Z2250,(R Z6851 u68 68),Z2250,Z2250⟩,Z3418,(R (R (R Z4962 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5380 u86 86) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1508,(R Z6272 u83 83),Z1508,Z1508⟩,⟨(R u113 Z2632 113),(R Z7058 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3699⟩,⟨⟨(R Z480 u26 26),(R Z5768 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1826,(R Z6558 u116 116),Z1826,Z1826⟩,⟨Z2979,(R Z7279 u82 82),Z2979,Z2979⟩,Z3971⟩,⟨⟨(R u15 Z726 15),(R Z5994 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2121,(R Z6722 u68 68),Z2121,Z2121⟩,⟨(R u63 Z3247 63),Z7765,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4733 u76 76)⟩,⟨⟨Z1093,Z6126,Z1093,Z1093⟩,⟨Z2318,Z6888,Z2318,Z2318⟩,Z3488,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5134 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1256 u26 26),Z6167,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2401,(R Z6922 u83 83),Z2401,Z2401⟩,Z3553⟩,⟨⟨(R u102 Z286 102),(R (R Z5505 u48 48) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6336,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z7141,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3765⟩,⟨⟨(R Z590 u28 28),(R (R Z5834 u48 48) u112 112),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1887,Z6611,Z1887,Z1887⟩,⟨(R Z3097 u28 28),(R Z7361 u83 83),(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z4267 u86 86)⟩,⟨⟨(R u79 Z755 79),Z6030,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2149,(R (R Z6756 u68 68) u82 82),Z2149,Z2149⟩,(R u63 Z3271 63),(R (R Z4852 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5177 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z6204 u82 82),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2527 113),Z6982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨Z349,(R (R Z5661 u96 96) u124 124),Z349,Z349⟩,⟨Z1736,Z6494,Z1736,Z1736⟩,⟨(R u127 Z2849 127),(R (R Z7184 u82 82) u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5869 u48 48) u112 112) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6662 u116 116),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z3166 127),(R Z7483 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4482⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6063,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2223,(R Z6831 u68 68),Z2223,Z2223⟩,Z3352,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5352 u86 86) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1481,(R Z6234 u83 83),Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z7027,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3649⟩,⟨⟨(R u65 Z434 65),(R (R Z5732 u96 96) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1809,Z6536,Z1809,Z1809⟩,⟨(R u113 Z2943 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩,⟨⟨Z710,(R Z5960 u68 68),Z710,Z710⟩,⟨(R u40 Z2036 40),(R Z6692 u116 116),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3222,(R Z7724 u116 116),Z3222,Z3222⟩,(R Z4654 u106 106)⟩,⟨⟨Z1032,(R Z6091 u116 116),Z1032,Z1032⟩,⟨Z2257,(R (R Z6860 u68 68) u116 116),Z2257,Z2257⟩,Z3439,(R (R (R Z4998 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1515,(R Z6280 u83 83),Z1515,Z1515⟩,⟨Z2664,Z7077,Z2664,Z2664⟩,Z3706⟩,⟨⟨(R u90 Z502 90),(R Z5773 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u40 Z1831 40),Z6567,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u90 Z3009 90),(R Z7286 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4046⟩,⟨⟨(R u15 Z732 15),(R Z6000 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2131 u106 106),(R Z6733 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3251 127),(R Z7788 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨Z1129,Z6136,Z1129,Z1129⟩,⟨Z2343,Z6896,Z2343,Z2343⟩,Z3495,(R (R (R Z5047 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5141 u96 96) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1267 90),(R Z6174 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6929 u83 83) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3560⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5604 u48 48) u91 91) u96 96) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6410,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7160 u116 116),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3774⟩,⟨⟨(R u15 Z630 15),(R (R Z5845 u106 106) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1896 u38 38),Z6616,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3137 63),Z7422,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u15 Z760 15),(R Z6035 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,(R (R Z6768 u68 68) u83 83),Z2153,Z2153⟩,Z3317,(R Z4876 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5188 u48 48) u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z6214 u82 82),Z1356,Z1356⟩,⟨(R u113 Z2532 113),Z6988,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1762 u106 106),Z6511,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2859,(R Z7196 u82 82),Z2859,Z2859⟩,Z3854⟩,⟨⟨Z686,(R Z5891 u83 83),Z686,Z686⟩,⟨(R u102 Z1968 102),Z6672,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3199 u54 54),Z7692,(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R Z4522 u96 96)⟩,⟨⟨(R Z887 u20 20),Z6071,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2236,(R (R Z6836 u68 68) u116 116),Z2236,Z2236⟩,Z3375,(R (R (R Z4917 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z5361 u86 86) u124 124),Z159,Z159⟩,⟨Z1495,(R Z6252 u83 83),Z1495,Z1495⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7035 u116 116),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3665⟩,⟨⟨(R u65 Z446 65),(R (R Z5737 u96 96) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1815,Z6546,Z1815,Z1815⟩,⟨(R u113 Z2953 113),(R Z7253 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩,⟨⟨Z716,(R (R Z5968 u68 68) u83 83),Z716,Z716⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R Z6707 u116 116),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨(R u63 Z3233 63),(R Z7738 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4678 u48 48) u112 112)⟩,⟨⟨(R Z1070 u86 86),Z6100,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6873 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3455,(R (R (R (R Z5008 u48 48) u76 76) u96 96) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5414 u48 48) u86 86) u112 112),Z247,Z247⟩,⟨(R u90 Z1532 90),(R Z6292 u83 83),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2712 49),Z7118,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3725⟩,⟨⟨(R u15 Z517 15),Z5782,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u40 Z1835 40),Z6578,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z3037 63),(R Z7296 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z742 79),(R Z6010 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2137,(R Z6739 u68 68),Z2137,Z2137⟩,⟨(R u127 Z3255 127),(R Z7837 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4761 u106 106)⟩,⟨⟨(R Z1153 u24 24),Z6147,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,(R (R Z6901 u82 82) u83 83),Z2348,Z2348⟩,Z3501,(R (R Z5075 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5150 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6190 u82 82),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u49 Z2511 49),Z6940,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3578⟩,⟨⟨(R u79 Z328 79),(R (R Z5632 u91 91) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2821 63),Z7166,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3799⟩,⟨⟨(R u79 Z645 79),(R (R Z5852 u106 106) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1901 102),Z6627,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3151 127),Z7439,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4310 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z6040 u83 83),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2189,(R Z6788 u68 68),Z2189,Z2189⟩,Z3321,(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5314 u86 86) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1447,(R Z6219 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2536 113),Z7000,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3635⟩,⟨⟨Z406,(R (R Z5702 u48 48) u112 112),Z406,Z406⟩,⟨Z1789,Z6516,Z1789,Z1789⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7201 u82 82),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3861⟩,⟨⟨Z691,Z5939,Z691,Z691⟩,⟨(R u40 Z1978 40),(R Z6678 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u118 Z3211 118),Z7701,(R u118 Z3211 118),(R u118 Z3211 118)⟩,(R Z4550 u96 96)⟩,⟨⟨Z935,Z6080,Z935,Z935⟩,⟨Z2241,(R Z6843 u68 68),Z2241,Z2241⟩,Z3395,(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5369 u48 48) u86 86) u96 96) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1500,(R Z6260 u83 83),Z1500,Z1500⟩,⟨(R u49 Z2596 49),(R Z7048 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3690⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5749 u48 48) u96 96) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1821,Z6552,Z1821,Z1821⟩,⟨Z2961,(R Z7261 u82 82),Z2961,Z2961⟩,Z3903⟩,⟨⟨Z720,(R Z5988 u68 68),Z720,Z720⟩,⟨Z2104,(R (R Z6715 u68 68) u83 83),Z2104,Z2104⟩,⟨(R u63 Z3238 63),Z7758,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4710 u48 48) u112 112)⟩,⟨⟨Z1075,(R Z6108 u83 83),Z1075,Z1075⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z6882 u68 68) u116 116),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,Z3462,(R (R (R Z5017 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5460 u48 48) u96 96) u112 112),Z268,Z268⟩,⟨(R (R Z1550 u86 86) u96 96),Z6310,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7124,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3732⟩,⟨⟨(R u15 Z529 15),(R Z5788 u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6588,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3073,(R Z7343 u83 83),Z3073,Z3073⟩,Z4158⟩,⟨⟨(R u79 Z746 79),(R Z6015 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2141,(R Z6744 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3260 127),Z7845,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z4786 u86 86) u91 91)⟩,⟨⟨(R Z1181 u83 83),Z6152,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2367,(R Z6909 u82 82),Z2367,Z2367⟩,Z3521,(R (R (R Z5084 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5127 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,(R Z6159 u116 116),Z1235,Z1235⟩,⟨Z2384,(R Z6916 u82 82),Z2384,Z2384⟩,Z3536⟩,⟨⟨(R Z273 u38 38),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6331,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z7133,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩,⟨⟨Z576,(R (R Z5828 u48 48) u112 112),Z576,Z576⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6607,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z3094 u28 28),(R Z7352 u83 83),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4255 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z6026 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2146,(R (R Z6753 u68 68) u82 82),Z2146,Z2146⟩,(R u63 Z3266 63),(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5172 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1324 90),(R Z6199 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2524 49),Z6960,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3602⟩,⟨⟨(R u79 Z343 79),(R Z5653 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1733 u38 38),(R Z6438 u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z7177 u82 82) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u79 Z657 79),(R (R Z5863 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1955 102),Z6658,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3163 127),Z7479,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R (R Z4454 u48 48) u91 91) u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6058,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2217,(R Z6817 u68 68),Z2217,Z2217⟩,Z3327,(R (R Z4898 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5341 u86 86) u91 91) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1470,(R Z6230 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z7022,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3644⟩,⟨⟨(R u1 Z420 1),(R (R Z5715 u96 96) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1800,Z6530,Z1800,Z1800⟩,⟨(R u49 Z2930 49),(R Z7240 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3868⟩,⟨⟨Z704,(R Z5956 u68 68),Z704,Z704⟩,⟨(R Z2025 u104 104),Z6688,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z3218 118),Z7718,(R u118 Z3218 118),(R u118 Z3218 118)⟩,(R (R Z4634 u48 48) u112 112)⟩,⟨⟨Z1026,Z6087,Z1026,Z1026⟩,⟨Z2251,(R (R Z6853 u68 68) u116 116),Z2251,Z2251⟩,Z3420,(R (R Z4981 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5381 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1509,(R Z6274 u83 83),Z1509,Z1509⟩,⟨(R u113 Z2634 113),(R Z7062 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3701⟩,⟨⟨(R Z483 u26 26),(R Z5769 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1828,(R Z6559 u116 116),Z1828,Z1828⟩,⟨(R Z2989 u26 26),(R Z7282 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3978⟩,⟨⟨(R u15 Z728 15),(R Z5995 u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2122,(R Z6726 u68 68),Z2122,Z2122⟩,⟨(R u127 Z3248 127),(R Z7767 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R (R Z1098 u24 24) u54 54),Z6130,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2319,Z6890,Z2319,Z2319⟩,Z3489,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5136 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1257 u26 26),Z6168,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6923 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3555⟩,⟨⟨(R u102 Z288 102),(R (R (R Z5594 u48 48) u91 91) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1629 u28 28),(R Z6338 u116 116),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u118 Z2790 118),Z7147,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3767⟩,⟨⟨Z618,(R (R (R Z5839 u48 48) u106 106) u112 112),Z618,Z618⟩,⟨(R Z1892 u38 38),Z6612,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3124,(R Z7387 u83 83),Z3124,Z3124⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u79 Z757 79),Z6031,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2150,(R (R Z6759 u68 68) u82 82),Z2150,Z2150⟩,(R u63 Z3273 63),(R (R (R Z4855 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5179 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1333 90),(R Z6210 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2529 113),Z6983,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3616⟩,⟨⟨Z353,(R Z5662 u96 96),Z353,Z353⟩,⟨(R Z1737 u38 38),Z6496,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2850 127),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨Z671,(R (R Z5870 u48 48) u112 112),Z671,Z671⟩,⟨(R u102 Z1959 102),(R Z6663 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3177,Z7485,Z3177,Z3177⟩,Z4494⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6064,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2224,(R Z6833 u68 68),Z2224,Z2224⟩,Z3353,(R (R Z4910 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5353 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1482,(R Z6242 u83 83),Z1482,Z1482⟩,⟨(R u49 Z2550 49),(R Z7028 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3651⟩,⟨⟨(R u65 Z437 65),(R (R Z5733 u96 96) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1812,Z6538,Z1812,Z1812⟩,⟨(R u113 Z2946 113),(R Z7247 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3876⟩,⟨⟨Z713,(R (R Z5962 u68 68) u82 82),Z713,Z713⟩,⟨(R u40 Z2037 40),Z6698,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u118 Z3223 118),Z7726,(R u118 Z3223 118),(R u118 Z3223 118)⟩,(R (R (R Z4658 u48 48) u106 106) u112 112)⟩,⟨⟨Z1045,(R Z6092 u116 116),Z1045,Z1045⟩,⟨Z2258,(R Z6862 u68 68),Z2258,Z2258⟩,Z3441,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1516,(R (R Z6282 u83 83) u116 116),Z1516,Z1516⟩,⟨(R Z2670 u20 20),Z7078,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3719⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5775 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1832,Z6568,Z1832,Z1832⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7287 u82 82) u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z4059 u76 76) u86 86)⟩,⟨⟨(R u15 Z734 15),(R Z6006 u68 68),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2133 u106 106),(R Z6735 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3252 127),(R Z7795 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4752 u86 86)⟩,⟨⟨Z1141,Z6138,Z1141,Z1141⟩,⟨Z2344,Z6897,Z2344,Z2344⟩,Z3496,(R (R (R Z5051 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5144 u48 48) u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1268 90),(R Z6175 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6931 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3561⟩,⟨⟨(R u15 Z314 15),(R (R Z5607 u91 91) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7162,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3793⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1897,(R Z6618 u116 116),Z1897,Z1897⟩,⟨(R u63 Z3138 63),Z7434,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4294 u86 86)⟩,⟨⟨(R u15 Z761 15),(R Z6036 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2154,(R Z6782 u68 68),Z2154,Z2154⟩,Z3318,Z4877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5189 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1361,(R Z6215 u82 82),Z1361,Z1361⟩,⟨(R u113 Z2533 113),(R Z6989 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3620⟩,⟨⟨(R u88 Z382 88),(R Z5692 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u40 Z2876 40),(R Z7197 u82 82),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3858⟩,⟨⟨Z688,Z5915,Z688,Z688⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6674,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z3200,Z7693,Z3200,Z3200⟩,(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6072,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2237,(R Z6838 u68 68),Z2237,Z2237⟩,Z3376,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5362 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1496,(R Z6254 u83 83),Z1496,Z1496⟩,⟨(R u113 Z2575 113),(R Z7042 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3666⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5743 u48 48) u96 96) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1817,Z6547,Z1817,Z1817⟩,⟨(R u113 Z2955 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩,⟨⟨Z717,(R Z5970 u68 68),Z717,Z717⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R Z6708 u116 116),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨(R u63 Z3234 63),Z7754,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R Z1071 u86 86),(R Z6102 u82 82),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z6874 u68 68),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,Z3456,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨Z259,(R (R Z5415 u86 86) u124 124),Z259,Z259⟩,⟨(R u90 Z1533 90),Z6298,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2717 49),Z7119,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3726⟩,⟨⟨(R u15 Z518 15),(R (R Z5783 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u40 Z1836 40),Z6580,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z3056 127),(R Z7297 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z6011 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2138,(R Z6740 u68 68),Z2138,Z2138⟩,⟨(R u127 Z3256 127),Z7839,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4762⟩,⟨⟨(R Z1154 u24 24),Z6148,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2354,(R Z6906 u82 82),Z2354,Z2354⟩,Z3505,(R Z5076 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5153 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6192 u82 82),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2514 49),Z6941,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5634 u48 48) u91 91) u106 106) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6431,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2824 63),(R Z7167 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3800⟩,⟨⟨(R u79 Z646 79),(R (R Z5853 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1905 102),Z6628,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3152 127),Z7440,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4327 u96 96)⟩,⟨⟨(R u79 Z786 79),Z6042,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2191,(R Z6789 u68 68),Z2191,Z2191⟩,Z3323,(R (R (R Z4885 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5315 u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1452,(R Z6220 u82 82),Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z7006 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3637⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5703 u48 48) u112 112) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1796,Z6518,Z1796,Z1796⟩,⟨Z2912,(R Z7222 u82 82),Z2912,Z2912⟩,Z3862⟩,⟨⟨Z692,(R Z5942 u116 116),Z692,Z692⟩,⟨Z2015,(R Z6679 u116 116),Z2015,Z2015⟩,⟨(R u118 Z3212 118),(R Z7702 u116 116),(R u118 Z3212 118),(R u118 Z3212 118)⟩,(R (R Z4574 u48 48) u112 112)⟩,⟨⟨(R Z940 u20 20),Z6082,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2242,(R (R Z6845 u68 68) u116 116),Z2242,Z2242⟩,Z3397,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1502,(R Z6262 u83 83),Z1502,Z1502⟩,⟨(R u49 Z2597 49),(R Z7049 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3691⟩,⟨⟨Z455,(R (R Z5752 u96 96) u124 124),Z455,Z455⟩,⟨(R u40 Z1823 40),Z6554,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2965,(R (R Z7262 u82 82) u116 116),Z2965,Z2965⟩,Z3943⟩,⟨⟨Z721,(R Z5990 u68 68),Z721,Z721⟩,⟨Z2107,(R Z6716 u68 68),Z2107,Z2107⟩,⟨(R u63 Z3239 63),Z7759,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R (R Z4714 u48 48) u112 112) u124 124)⟩,⟨⟨Z1081,Z6110,Z1081,Z1081⟩,⟨Z2295,(R Z6884 u82 82),Z2295,Z2295⟩,Z3463,(R (R Z5019 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5462 u96 96) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1553,Z6311,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7125 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3737⟩,⟨⟨(R u15 Z531 15),(R Z5817 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6592 u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z3082,(R Z7344 u83 83),Z3082,Z3082⟩,(R Z4162 u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z6016 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2142,(R (R Z6745 u68 68) u116 116),Z2142,Z2142⟩,⟨(R u127 Z3261 127),(R Z7847 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4789 u86 86)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z6154,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6911 u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3524,(R (R Z5086 u86 86) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20625 ok20625)
