import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s17252 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1080956277062271016) (lf 155655) (lf 155655)) (node (lf 8781505959233624260750) (lf 1004423676470984774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 51133398212635) (lf 3285391)) (node (node (lf 11745222791) (lf 1080983764853276724) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 6051198665889813790732) (lf 136902151184567) (lf 136902151184567)) (lf 133056612319394) (lf 3162467)) (node (node (lf 85837127663781805736280076) (lf 8265123247394833252438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1736904) (lf 8117513229723985657876) (lf 1736904) (lf 1736904)) (lf 16175194319) (lf 1008919577168183374)) (node (node (lf 127005875314855) (lf 1004406082002976804) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388905489) (lf 9002857878166480322602) (lf 44535388905489) (lf 44535388905489)) (lf 2039929) (lf 113254932774928))) (node (node (node (lf 2483101701) (lf 927833887450169384) (lf 2483101701) (lf 2483101701)) (node (lf 7583637521) (lf 1044957723055947856) (lf 7583637521) (lf 7583637521)) (lf 53332555767885) (lf 3309861)) (node (node (lf 12013723795) (lf 1008911876090331200) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 9002749775282748817420) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040911015) (lf 3449251)) (node (node (lf 516129) (lf 122606955347976) (lf 516129) (lf 516129)) (node (lf 57729259986953) (lf 7305676355290286866468) (lf 57729259986953) (lf 57729259986953)) (lf 1085498367919587536) (lf 927833887449874448)) (node (node (lf 57727112224777) (lf 860285396503117862) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1098979471933505592) (lf 50033618231379) (lf 50033618231379)) (lf 8255135803) (lf 1008923970718318608))) (node (node (node (lf 11208417415) (lf 954858784151732270) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 1062977070374420584) (lf 64324987412517) (lf 64324987412517)) (lf 139103053717661) (lf 3440961)) (node (node (lf 5838921751) (lf 8855446071655795523656) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 8707691942095406694412) (lf 8389107765) (lf 8389107765)) (lf 136905372803241) (lf 102265520603152)) (node (node (lf 4362346525) (lf 1004396184787566604) (lf 4362346525) (lf 4362346525)) (node (lf 128657491845258) (lf 8707691955289546227748) (lf 128657491845258) (lf 128657491845258)) (lf 16846315699) (lf 1008901980485435408)) (node (node (lf 102816082649227) (lf 1044940128051331110) (lf 102816082649227) (lf 102816082649227)) (lf 64327672078421) (lf 139105067245805) (lf 837755297698627612))) (node (node (node (lf 1155085) (lf 864791188308672564) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 828752495148040200) (lf 135801968418983) (lf 135801968418983)) (lf 123709958095056) (lf 3195219)) (node (node (lf 1946378259) (lf 1135026961187029068) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 8707908114877520871436) (lf 1581247) (lf 1581247)) (lf 1941613) (lf 95668450787374)) (node (node (lf 1368227) (lf 1004411578487455764) (lf 1368227) (lf 1368227)) (node (lf 8191291231262545068174) (lf 8707800041680603316260) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 138555110105330) (lf 864793387331960848)) (node (node (lf 892965) (lf 1004418177570586674) (lf 892965) (lf 892965)) (lf 103367511432038939215052822) (lf 2023615) (lf 8265105201110486532124)))) (node (node (node (node (lf 1138821) (lf 7379535391378320605224) (lf 1138821) (lf 1138821)) (node (lf 925743) (lf 1098987173548294214) (lf 925743) (lf 925743)) (lf 9224371956933029609626) (lf 3293449)) (node (node (lf 44531361882121) (lf 9150449851752004452406) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526441) (lf 6125057699778824273932) (lf 12953526441) (lf 12953526441)) (lf 7852630117) (lf 3211625)) (node (node (lf 121506572230805) (lf 9150593984532266614870) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 9003056024455457079316) (lf 1630279) (lf 1630279)) (lf 16040714415) (lf 1080987066810892384)) (node (node (lf 8486322021408760414342) (lf 945860936114782244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750363153) (lf 8707908131370195288106) (lf 53331750363153) (lf 53331750363153)) (lf 66528305946681) (lf 123151745384464))) (node (node (node (lf 10000375941) (lf 8265069178910537269288) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 1044957723190165586) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53332555702301) (lf 3162419)) (node (node (lf 1220629) (lf 8855401031261475225664) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 6936741460621285212172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870068535266164902) (lf 3219847)) (node (node (lf 1319063) (lf 122609103093768) (lf 1319063) (lf 1319063)) (node (lf 14027399367) (lf 8117333094534983532580) (lf 14027399367) (lf 14027399367)) (lf 132506990739664) (lf 1080956277062172688)) (node (node (lf 101716168335525) (lf 860290894061338662) (lf 101716168335525) (lf 101716168335525)) (node (lf 133605092925651) (lf 8707908141265799938108) (lf 133605092925651) (lf 133605092925651)) (lf 16980598971) (lf 1080987063388209168))) (node (node (node (lf 79791760605864921497911300) (lf 7379535394676855488558) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325524299813) (lf 765688905285599240) (lf 64325524299813) (lf 64325524299813)) (lf 778327) (lf 3162439)) (node (node (lf 1761431) (lf 963886874261880908) (lf 1761431) (lf 1761431)) (node (lf 139101174472891) (lf 7674692288364302270476) (lf 139101174472891) (lf 139101174472891)) (lf 1117024664621465768) (lf 131948911812624)) (node (node (lf 6510092321) (lf 1004417075508805644) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 7674692301558441803812) (lf 59929625469003) (lf 59929625469003)) (lf 68727597867093) (lf 100059182432272)) (node (node (lf 1053937981793255562) (lf 1099000915765919782) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14832804051) (lf 139104664395965) (lf 9150485866255372320796))) (node (node (node (lf 42333143965709) (lf 981890277923356724) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 1044925280483049480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876647) (lf 3424599)) (node (node (lf 6107389979) (lf 1117024657037197388) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 6936714443421567451156) (lf 1581121) (lf 1581121)) (lf 8389501005) (lf 864786796906020910)) (node (node (lf 3557105701) (lf 122605479329812) (lf 3557105701) (lf 3557105701)) (node (lf 44535523156041) (lf 1098968476817227812) (lf 44535523156041) (lf 44535523156041)) (lf 8121147479) (lf 927847081589604368)) (node (node (lf 7315365925) (lf 1099000916571226162) (lf 7315365925) (lf 7315365925)) (lf 1108007568553853078) (lf 1126035162746568894) (lf 6715398561528040243240)))) (node (node (node (node (lf 1204359) (lf 7379562412976084877352) (lf 1204359) (lf 1204359)) (node (lf 532521) (lf 122609103208522) (lf 532521) (lf 532521)) (lf 53332555817037) (lf 3326229)) (node (node (lf 1204243) (lf 8855301948771138011194) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780456) (lf 6936714439023520940044) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7047274567) (lf 3285391)) (node (node (lf 121506840682637) (lf 9298276029010826690656) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575865450695) (lf 6936723459416915230756) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7584194665) (lf 1080949679992307728)) (node (node (lf 22542605918217) (lf 1004423674189283364) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595529) (lf 1062947375842787378) (lf 132505178595529) (lf 132505178595529)) (lf 136905775456441) (lf 1080977167783411728))) (node (node (node (lf 1220741) (lf 8855401018067335692328) (lf 1220741) (lf 1220741)) (node (lf 837769598262853778) (lf 122610311200856) (lf 837769598262853778) (lf 837769598262853778)) (lf 123709890978005) (lf 3359031)) (node (node (lf 10182981046450943836164) (lf 9298239982621621616704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094124085) (lf 8560054939110678544396) (lf 4094124085) (lf 4094124085)) (lf 66527500509225) (lf 3359103)) (node (node (lf 1269911) (lf 14965997576) (lf 1269911) (lf 1269911)) (node (lf 127557309112518) (lf 6936777502612443775012) (lf 127557309112518) (lf 127557309112518)) (lf 7718199347) (lf 819750793317302288)) (node (node (lf 101166412513444) (lf 1004413778718703654) (lf 101166412513444) (lf 101166412513444)) (lf 1089988771796639890) (lf 16846250171) (lf 1135043453861691408))) (node (node (node (lf 5033517067) (lf 7822284274044454305838) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1062926485121237000) (lf 1499191) (lf 1499191)) (lf 1827031) (lf 3342663)) (node (node (lf 12416376981) (lf 1117009263874179148) (lf 12416376981) (lf 12416376981)) (node (lf 138551351550138) (lf 8707709956493916209164) (lf 138551351550138) (lf 138551351550138)) (lf 16040960235) (lf 89620667072540)) (node (node (lf 1581217) (lf 1044957718492545036) (lf 1581217) (lf 1581217)) (node (lf 59928820162573) (lf 8560136017098110894116) (lf 59928820162573) (lf 59928820162573)) (lf 112434676557187077582389332) (lf 123151745187856)) (node (node (lf 352269) (lf 1004418177033715754) (lf 352269) (lf 352269)) (lf 134704470319253) (lf 1139548160517701820) (lf 981870486714155036))) (node (node (node (lf 85771370446980) (lf 119852807847988) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136309) (lf 846770192460890120) (lf 66524279136309) (lf 66524279136309)) (lf 942115) (lf 3318163)) (node (node (lf 12550627475) (lf 8855446074954330406990) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 8707601874500905631764) (lf 869299194305118368) (lf 869299194305118368)) (lf 16108069098) (lf 102265520603188)) (node (node (lf 1368103) (lf 1099000914557960212) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 9002857875967457067046) (lf 53331750412361) (lf 53331750412361)) (lf 16712130791) (lf 1008911876090232848)) (node (node (lf 91277957943849737030778894) (lf 1004413780195098684) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 53332287348809) (lf 8658034785) (lf 7895990182247599030312)))) (node (node (node (node (lf 729663413244969092) (lf 8265006128515753967656) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 925761) (lf 1099000918181838922) (lf 925761) (lf 925761)) (lf 68725718605909) (lf 3490079)) (node (node (lf 10134659219) (lf 8855337980866691924032) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 738667310608580620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577798375) (lf 3277173)) (node (node (lf 121508719730829) (lf 105014366601224) (lf 121508719730829) (lf 121508719730829)) (node (lf 1646665) (lf 8707610890496253411364) (lf 1646665) (lf 1646665)) (lf 132507192107241) (lf 837761893560287248)) (node (node (lf 57727112241161) (lf 1062972118612672548) (lf 57727112241161) (lf 57727112241161)) (node (lf 131955422773448) (lf 7305757431078695960632) (lf 131955422773448) (lf 131955422773448)) (lf 136905708437688) (lf 1080980466318344208))) (node (node (node (lf 4764803079) (lf 9150666016837537234984) (lf 4764803079) (lf 4764803079)) (node (lf 33538661834789) (lf 134155384815704) (lf 33538661834789) (lf 33538661834789)) (lf 139103053766813) (lf 3359035)) (node (node (lf 10537312389) (lf 1080973869248512072) (lf 10537312389) (lf 10537312389)) (node (lf 35738221977629) (lf 8117369110137863028748) (lf 35738221977629) (lf 35738221977629)) (lf 136905372803303) (lf 3506559)) (node (node (lf 1564823) (lf 134155384815624) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 9002812838871671652388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16443662515) (lf 927837185984806928)) (node (node (lf 127555698237604) (lf 105014501244966) (lf 127555698237604) (lf 127555698237604)) (lf 64327403610195) (lf 68727329235005) (lf 783712102170083356))) (node (node (node (lf 13624254603) (lf 8855301942174068244526) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 1098959680723648520) (lf 135802102669491) (lf 135802102669491)) (lf 106390194929471084095537232) (lf 3457359)) (node (node (lf 101165808402580) (lf 1117010363385823308) (lf 101165808402580) (lf 101165808402580)) (node (lf 532543) (lf 8560226075896518934540) (lf 532543) (lf 532543)) (lf 16040943819) (lf 783718705078321192)) (node (node (lf 319523) (lf 860278798225293332) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 8707755005684329529380) (lf 61028197556295) (lf 61028197556295)) (lf 139104933028083) (lf 864791188308672528)) (node (node (lf 7315218469) (lf 1099000916034355242) (lf 7315218469) (lf 7315218469)) (lf 1098999269653364884) (lf 2056431) (lf 1134992876326453276))) (node (node (node (lf 10470137988) (lf 1080977167783411764) (lf 10470137988) (lf 10470137988)) (node (lf 66524816023605) (lf 1062952873400696840) (lf 66524816023605) (lf 66524816023605)) (lf 1892515) (lf 3473761)) (node (node (lf 51129237020685) (lf 8265123246295321624660) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 801722103438393364) (lf 581699) (lf 581699)) (lf 7584211023) (lf 1008911880586788928)) (node (node (lf 100617059377319) (lf 860285396368900132) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 7305757423382114566186) (lf 53331750412305) (lf 53331750412305)) (lf 16577880247) (lf 109956263641104)) (node (node (lf 855780147877691534) (lf 1004413780866187334) (lf 855780147877691534) (lf 855780147877691534)) (lf 66526963769417) (lf 3162371) (lf 9297942731852075089960))))) (node (node (node (node (node (lf 286739) (lf 1116985074618105896) (lf 286739) (lf 286739)) (node (lf 385065) (lf 1044943978019749958) (lf 385065) (lf 385065)) (lf 104576584825608357357895706) (lf 3326211)) (node (node (lf 13892968591) (lf 1080987063388209204) (lf 13892968591) (lf 13892968591)) (node (lf 12416639145) (lf 6936642381429482881036) (lf 12416639145) (lf 12416639145)) (lf 7315726437) (lf 3195235)) (node (node (lf 85837127663781805736230924) (lf 9150566962934502342742) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1638532) (lf 1062930883168370708) (lf 1638532) (lf 1638532)) (lf 16175194287) (lf 1080977171206242382)) (node (node (lf 100617059360903) (lf 891817740586237988) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192781) (lf 8707755008982864412714) (lf 62128917192781) (lf 62128917192781)) (lf 70926621122665) (lf 116553870311440))) (node (node (node (lf 1409392645) (lf 981877083783921704) (lf 1409392645) (lf 1409392645)) (node (lf 7583834129) (lf 1062972121565462608) (lf 7583834129) (lf 7583834129)) (lf 68725987057749) (lf 3162407)) (node (node (lf 14161207443) (lf 1080969471202000960) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 6936723446222775697420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577781959) (lf 3506553)) (node (node (lf 221207) (lf 105015306240008) (lf 221207) (lf 221207)) (node (lf 57730333810761) (lf 7453250307880231714852) (lf 57730333810761) (lf 57730333810761)) (lf 132507124990184) (lf 954855485616750608)) (node (node (lf 3825541129) (lf 1004400584578973734) (lf 3825541129) (lf 3825541129)) (node (lf 63228026216531) (lf 8707755018878469062716) (lf 63228026216531) (lf 63228026216531)) (lf 16980599027) (lf 1080981565829988368))) (node (node (node (lf 13355901063) (lf 1135002771930906670) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 1099005865245966440) (lf 64324987412501) (lf 64324987412501)) (lf 1826911) (lf 3506497)) (node (node (lf 1237139) (lf 9150593976835685220424) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 9002839847275296391180) (lf 68723570810909) (lf 68723570810909)) (lf 132506789159081) (lf 105564055535632)) (node (node (lf 6509830173) (lf 1004400582834143244) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212746) (lf 9002839860469435924516) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16309182643) (lf 1080959575597105168)) (node (node (lf 129205167055019) (lf 1062954526560845862) (lf 129205167055019) (lf 129205167055019)) (lf 51133264076821) (lf 139105067245757) (lf 864776895462899740))) (node (node (node (lf 15944059559947) (lf 927847081589604404) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 846766893925957640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709958095008) (lf 3293523)) (node (node (lf 1946378251) (lf 1080987063388209228) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 9003056020057410568204) (lf 1564859) (lf 1564859)) (lf 68727060930667) (lf 819750800632234030)) (node (node (lf 1400995) (lf 1004413777510744084) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 990882084149723172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136355885498580) (lf 1008908577555300368)) (node (node (lf 499725) (lf 105015306551346) (lf 499725) (lf 499725)) (lf 135804116164759) (lf 1958111) (lf 8265123215508996046876)))) (node (node (node (node (lf 1204357) (lf 7822257249148155150376) (lf 1204357) (lf 1204357)) (node (lf 4362461225) (lf 1099000917913403462) (lf 4362461225) (lf 4362461225)) (lf 9224371956382669815962) (lf 3326217)) (node (node (lf 5435957261) (lf 1008906378532192310) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184553) (lf 6272631652368769122316) (lf 136902151184553) (lf 136902151184553)) (lf 7315693605) (lf 3260777)) (node (node (lf 103914386186381) (lf 9150593986731289870426) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 9003074038853966594068) (lf 47834058006599) (lf 47834058006599)) (lf 1974385) (lf 864776894657298448)) (node (node (lf 8486322024707295297670) (lf 1004418176631062564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843385361) (lf 9003074050948594499626) (lf 62127843385361) (lf 62127843385361)) (lf 66527500640313) (lf 131948912148496))) (node (node (node (lf 11074117765) (lf 8855364989270316662824) (lf 11074117765) (lf 11074117765)) (node (lf 92487031319405306755432466) (lf 1062972121699680338) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 68725987057693) (lf 3309875)) (node (node (lf 29139004465171) (lf 8855419045659984740416) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548349) (lf 7305676342096147333132) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3391869)) (node (node (lf 1319055) (lf 122609505796104) (lf 1319055) (lf 1319055)) (node (lf 15638012103) (lf 8560054952304818077732) (lf 15638012103) (lf 15638012103)) (lf 1990771) (lf 1116985074618007568)) (node (node (lf 128104447402149) (lf 1004406082137194534) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605361361107) (lf 8117504252211544850506) (lf 133605361361107) (lf 133605361361107)) (lf 16846315739) (lf 1117015860944044048))) (node (node (node (lf 9740205152082650513412) (lf 7379562416274619760686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325524299797) (lf 801717702841434120) (lf 64325524299797) (lf 64325524299797)) (lf 778319) (lf 3211591)) (node (node (lf 12282159239) (lf 981901273039798348) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 7748479264659274694668) (lf 139100906021021) (lf 139100906021021)) (lf 1117020816129196200) (lf 131952334995472)) (node (node (lf 1319069) (lf 1004418175020449804) (lf 1319069) (lf 1319069)) (node (lf 51132458688525) (lf 7748479277853414228004) (lf 51132458688525) (lf 51132458688525)) (lf 68727597867061) (lf 105557411659792)) (node (node (lf 1053944578863022218) (lf 1004411579963850794) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 121510330785941) (lf 139104127525053) (lf 927827290380402716))) (node (node (node (lf 5167521805) (lf 1008911876090232884) (lf 5167521805) (lf 5167521805)) (node (lf 1515577) (lf 1062939679260966920) (lf 1515577) (lf 1515577)) (lf 942183) (lf 3490135)) (node (node (lf 10537361547) (lf 1135043453861691468) (lf 10537361547) (lf 10537361547)) (node (lf 4362575929) (lf 7305649324896429572116) (lf 4362575929) (lf 4362575929)) (lf 139104396091627) (lf 864786790463569966)) (node (node (lf 88255274414891845003001860) (lf 1004423673115541524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53331750412365) (lf 8707908128071660404772) (lf 53331750412365) (lf 53331750412365)) (lf 8121147447) (lf 954868679756480528)) (node (node (lf 7315169293) (lf 1004411580903374904) (lf 7315169293) (lf 7315169293)) (lf 9076798001593970114710) (lf 8658067577) (lf 7084333443002902364200)))) (node (node (node (node (lf 1335431) (lf 864783492532666408) (lf 1335431) (lf 1335431)) (node (lf 335889) (lf 1004423676739420234) (lf 335889) (lf 335889)) (lf 68725987057755) (lf 3391773)) (node (node (lf 3422724115) (lf 981886979388571706) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 7305649320498383061004) (lf 1531963) (lf 1531963)) (lf 7047274535) (lf 3441009)) (node (node (lf 103914386137229) (lf 9298276037806919712880) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177416278150) (lf 7674593222366639472676) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7584194641) (lf 783718697226534928)) (node (node (lf 57727112241189) (lf 1044940127917113380) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353737) (lf 1098976173398622258) (lf 132506252353737) (lf 132506252353737)) (lf 136905641238713) (lf 1117005965339246608))) (node (node (node (lf 1351813) (lf 9150548923247225389096) (lf 1351813) (lf 1351813)) (node (lf 1089973376620322978) (lf 127556167467096) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 139103322218715) (lf 3424567)) (node (node (lf 10182981059645083369476) (lf 927851479636213832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094124061) (lf 8707628891700623392780) (lf 4094124061) (lf 4094124061)) (lf 108807751488355205487820872) (lf 3383707)) (node (node (lf 1269903) (lf 122610311200776) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 7305712384087305895972) (lf 1663051) (lf 1663051)) (lf 16577896691) (lf 864786790262095888)) (node (node (lf 1044936279962468516) (lf 936853736994242598) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1089990970954113170) (lf 16846119099) (lf 7084306414808068325404))) (node (node (node (lf 9597722763) (lf 7896071250339426730030) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1098955282677071880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827023) (lf 3162443)) (node (node (lf 12416458901) (lf 1135023662652096588) (lf 12416458901) (lf 12416458901)) (node (lf 1135012671898730652) (lf 9002857861673805905932) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16846266603) (lf 837759151358033948)) (node (node (lf 1843361) (lf 1062972117002059788) (lf 1843361) (lf 1843361)) (node (lf 59929625468941) (lf 8707709969688055742500) (lf 59929625468941) (lf 59929625468941)) (lf 112434676557187077582389300) (lf 131948911951888)) (node (node (lf 892971) (lf 122606955724842) (lf 892971) (lf 892971)) (lf 16443482325) (lf 1007735) (lf 1008892084881031196))) (node (node (node (lf 9463480452) (lf 123151745384500) (lf 9463480452) (lf 9463480452)) (node (lf 66524816023607) (lf 1062942977795899400) (lf 66524816023607) (lf 66524816023607)) (lf 106994141370981130044981282) (lf 3375457)) (node (node (lf 14698373275) (lf 9150593980134220103758) (lf 14698373275) (lf 14698373275)) (node (lf 106115624304824) (lf 9002749779680795328532) (lf 106115624304824) (lf 106115624304824)) (lf 16913375466) (lf 1080963977066709046)) (node (node (lf 88859811120685952419553314) (lf 860278799299035172) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62127843434569) (lf 8560226090190170095654) (lf 62127843434569) (lf 62127843434569)) (lf 16712130775) (lf 1080969471201902608)) (node (node (lf 96218744414351) (lf 1004418178241675324) (lf 96218744414351) (lf 96218744414351)) (lf 66526963769431) (lf 8658034753) (lf 8264925063722461151272)))) (node (node (node (node (lf 1089541) (lf 8855301938875533361192) (lf 1089541) (lf 1089541)) (node (lf 925713) (lf 1004418179583852624) (lf 925713) (lf 925713)) (lf 51133398294557) (lf 3178789)) (node (node (lf 10403094675) (lf 954868679756578880) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 8117306059743079727116) (lf 103916399648939) (lf 103916399648939)) (lf 15638257863) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 122606552645640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729796874311) (lf 6567806592340562624548) (lf 57729796874311) (lf 57729796874311)) (lf 132507192107217) (lf 864783491727163408)) (node (node (lf 3825541157) (lf 1098983323445657636) (lf 3825541157) (lf 3825541157)) (node (lf 131956429430990) (lf 8707709980683172020280) (lf 131956429430990) (lf 131956429430990)) (lf 136905708339384) (lf 1117009263874179088))) (node (node (node (lf 4765048839) (lf 9298239969427482083368) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 1044957723861254236) (lf 33538661834773) (lf 33538661834773)) (lf 139103322218709) (lf 3391803)) (node (node (lf 14295474325) (lf 8265069196502723313736) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 9002812825677532119052) (lf 4362575901) (lf 4362575901)) (lf 132506789404873) (lf 89620666875920)) (node (node (lf 1826967) (lf 1004384090159480844) (lf 1826967) (lf 1826967)) (node (lf 128657491869899) (lf 6936804524210208047140) (lf 128657491869899) (lf 128657491869899)) (lf 16577880275) (lf 954858784151683088)) (node (node (lf 1400875) (lf 122606687289382) (lf 1400875) (lf 1400875)) (lf 48933972369429) (lf 114852675792889672658288700) (lf 864776894657495068))) (node (node (node (lf 11476787339) (lf 9150449847353957941294) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 747687700647411720) (lf 101717107859607) (lf 101717107859607)) (lf 106390194929471084095537184) (lf 3490127)) (node (node (lf 12349259924) (lf 1008926169741606988) (lf 12349259924) (lf 12349259924)) (node (lf 516155) (lf 8707800028486463782924) (lf 516155) (lf 516155)) (lf 16040943787) (lf 1008898686447255592)) (node (node (lf 352291) (lf 1004393986301149204) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 9002902910864219226148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905641320661) (lf 1008906378532012048)) (node (node (lf 7315218445) (lf 891817741525762098) (lf 7315218445) (lf 7315218445)) (lf 1761367) (lf 2056415) (lf 8043735265026314502172))) (node (node (node (lf 5301739535) (lf 1008922871206674484) (lf 5301739535) (lf 5301739535)) (node (lf 66524279119913) (lf 1098981670956531720) (lf 66524279119913) (lf 66524279119913)) (lf 1990891) (lf 3490145)) (node (node (lf 51131384569869) (lf 9150566961834990714964) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 8560090972305744085012) (lf 614467) (lf 614467)) (lf 7449731119) (lf 1080969474624847936)) (node (node (lf 96218610196615) (lf 1004400584444756004) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 7674692304856976687146) (lf 62127843434513) (lf 62127843434513)) (lf 16577781943) (lf 927851479636181008)) (node (node (lf 1071961176664260774) (lf 1004417079401119814) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 51133398278219) (lf 3187075) (lf 819747494782468136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369471799921393704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532527) (lf 1044957722384859206) (lf 532527) (lf 532527)) (lf 9224371956933029675210) (lf 3178761)) (node (node (lf 927837190347636870) (lf 1135039055815114804) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 136901614297257) (lf 8707529812508821061644) (lf 136901614297257) (lf 136901614297257)) (lf 7852597349) (lf 3342691)) (node (node (lf 86322065875085) (lf 9298140915524447191126) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228717700) (lf 1098959680724205588) (lf 14228717700) (lf 14228717700)) (lf 16040943791) (lf 1080981569252753494)) (node (node (lf 8486322024707362447522) (lf 1004411579561197604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750395921) (lf 936842186887659562) (lf 53331750395921) (lf 53331750395921)) (lf 66528306077785) (lf 117653516156944))) (node (node (node (lf 2483134469) (lf 1008898681950797864) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 122609640079442) (lf 1466419) (lf 1466419)) (lf 53332555767837) (lf 3309863)) (node (node (lf 14161240211) (lf 8855365002464456196160) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 6567806579146423091212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781927) (lf 3539321)) (node (node (lf 86441664369572614215221262) (lf 122608163454984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933703852041) (lf 7674611236765148987428) (lf 48933703852041) (lf 48933703852041)) (lf 132507124990160) (lf 963862685005709328)) (node (node (lf 7046897705) (lf 860288695038050342) (lf 7046897705) (lf 7046897705)) (node (lf 102158438002440724053245970) (lf 8707800054874742849596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599019) (lf 1008926169741606928))) (node (node (node (lf 13356032135) (lf 7084369475098456277038) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286613) (lf 666609712007053320) (lf 33538930286613) (lf 33538930286613)) (lf 794719) (lf 3522881)) (node (node (lf 1237127) (lf 981897974504865868) (lf 1237127) (lf 1237127)) (node (lf 8389107741) (lf 7305757406889440149516) (lf 8389107741) (lf 8389107741)) (lf 136904835670185) (lf 113260637044752)) (node (node (lf 4362346513) (lf 1004411577950584844) (lf 4362346513) (lf 4362346513)) (node (lf 51132727140427) (lf 7305757420083579682852) (lf 51132727140427) (lf 51132727140427)) (lf 9224480056519836713138) (lf 1116988373152940048)) (node (node (lf 837765199679471754) (lf 1062972118746890278) (lf 837765199679471754) (lf 837765199679471754)) (lf 64327403610133) (lf 139105067180221) (lf 8855301932278463594524))) (node (node (node (lf 42333143932939) (lf 954868679756480564) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653869361651925142) (lf 936838887815544840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1013431976714698912) (lf 3342675)) (node (node (lf 3959660571) (lf 1117015860944044108) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 9003074034455920082956) (lf 1564855) (lf 1564855)) (lf 68727060930637) (lf 837765199141748782)) (node (node (lf 1466531) (lf 1004417076045676564) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 1044925280483475492) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 138555110105300) (lf 900825483422728208)) (node (node (lf 892989) (lf 1004423675128807474) (lf 892989) (lf 892989)) (lf 999917328870719638) (lf 1958079) (lf 9150593952646429409308)))) (node (node (node (node (lf 1335429) (lf 8264979106917989695528) (lf 1335429) (lf 1335429)) (node (lf 4362461201) (lf 1004417079669555274) (lf 4362461201) (lf 4362461201)) (lf 1810525) (lf 3457297)) (node (node (lf 5435957257) (lf 9150548930943806783542) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 6567779557548658819084) (lf 16711688377) (lf 16711688377)) (lf 7852564517) (lf 3309929)) (node (node (lf 88521223348365) (lf 9298276025712291807322) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 6272640672762163413028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211025) (lf 85767007469584)) (node (node (lf 1384489) (lf 105014367027236) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 828760193877082162) (lf 62128917192721) (lf 62128917192721)) (lf 113643749955258445950812216) (lf 136347495530512))) (node (node (node (lf 1155205) (lf 8855392010868080934952) (lf 1155205) (lf 1155205)) (node (lf 102816619585683) (lf 1098993770618060882) (lf 102816619585683) (lf 102816619585683)) (lf 51132995575837) (lf 3326259)) (node (node (lf 29139004465157) (lf 8855446067257749012544) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575931) (lf 7674611223571009454092) (lf 4362575931) (lf 4362575931)) (lf 66528037642313) (lf 3416479)) (node (node (lf 1564833) (lf 122609640030216) (lf 1564833) (lf 1564833)) (node (lf 128107132035271) (lf 8707628904894762926116) (lf 128107132035271) (lf 128107132035271)) (lf 7852679251) (lf 1134999473395925008)) (node (node (lf 128105521160359) (lf 891817740720455718) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970954121427) (lf 9003002015344788996178) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16846315707) (lf 1117024657037197328))) (node (node (node (lf 9740205152083120300036) (lf 864786791067549742) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987297813) (lf 846753699786227720) (lf 64324987297813) (lf 64324987297813)) (lf 1843423) (lf 3260743)) (node (node (lf 14429642887) (lf 1008922871206674508) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 846753701665669132) (lf 139101174472861) (lf 139101174472861)) (lf 7315742763) (lf 131948912074768)) (node (node (lf 12953329821) (lf 122604942458892) (lf 12953329821) (lf 12953329821)) (node (lf 59929625501773) (lf 846766895805202468) (lf 59929625501773) (lf 59929625501773)) (lf 66528305913909) (lf 109955995041808)) (node (node (lf 352293) (lf 1004413778987139114) (lf 352293) (lf 352293)) (lf 16443416787) (lf 1139548161054703836) (lf 954848888547278876))) (node (node (node (lf 5167620109) (lf 1080969471201902644) (lf 5167620109) (lf 5167620109)) (node (lf 35737953558581) (lf 1098968476816801800) (lf 35737953558581) (lf 35737953558581)) (lf 843843) (lf 3539287)) (node (node (lf 12550643867) (lf 8265105228598277226574) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 738671708655091732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 138554573168874) (lf 1116988376039227438)) (node (node (lf 92370051022980) (lf 1044957719029415956) (lf 92370051022980) (lf 92370051022980)) (node (lf 62127843434573) (lf 9003056033251550101540) (lf 62127843434573) (lf 62127843434573)) (lf 7986667575) (lf 963875879145439248)) (node (node (lf 1433647) (lf 122607895248952) (lf 1433647) (lf 1433647)) (lf 53332287348821) (lf 8658067569) (lf 7379481348182792060968)))) (node (node (node (node (lf 1204363) (lf 7600923341861002149928) (lf 1204363) (lf 1204363)) (node (lf 925737) (lf 1044957722653294666) (lf 925737) (lf 925737)) (lf 53332555816989) (lf 3490077)) (node (node (lf 5570207763) (lf 1008908577555447866) (lf 5570207763) (lf 5570207763)) (node (lf 94902964506261946789871642) (lf 7674584201973245181964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 6912794663) (lf 3482023)) (node (node (lf 121506572181645) (lf 122604941836296) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575462789254) (lf 747687704002871332) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7584161873) (lf 92362466721808)) (node (node (lf 2751782921) (lf 1044957720103157796) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670280) (lf 9003056040948131495986) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 136905708437736) (lf 963886874261880848))) (node (node (node (lf 1105927) (lf 9150566937645734903848) (lf 1105927) (lf 1105927)) (node (lf 1089971177395601554) (lf 127558314950744) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 123709890977949) (lf 3506487)) (node (node (lf 10537312403) (lf 981894675969966152) (lf 10537312403) (lf 10537312403)) (node (lf 8389107771) (lf 9002776796880513089548) (lf 8389107771) (lf 8389107771)) (lf 108807456308923179341512744) (lf 3408255)) (node (node (lf 1826971) (lf 127556167467016) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 801730899531415588) (lf 50033081294923) (lf 50033081294923)) (lf 16846332147) (lf 900815587817930768)) (node (node (lf 127554691580068) (lf 945860936248999974) (lf 127554691580068) (lf 127554691580068)) (lf 1744981) (lf 2072701) (lf 756690504405811228))) (node (node (node (lf 10403029131) (lf 8043645202929371578414) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 738671705165299720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1843297) (lf 3408207)) (node (node (lf 101165808402580) (lf 981902372551442508) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551150198940) (lf 909804096448970764) (lf 138551150198940) (lf 138551150198940)) (lf 15906726091) (lf 864780749122306076)) (node (node (lf 15101075617) (lf 1099000914021089292) (lf 15101075617) (lf 15101075617)) (node (lf 44535523139655) (lf 9002857874867945439268) (lf 44535523139655) (lf 44535523139655)) (lf 112434528969722038816768052) (lf 136347495333904)) (node (node (lf 4093992997) (lf 1004423674591936554) (lf 4093992997) (lf 4093992997)) (lf 14832803989) (lf 115457138689183988937637950) (lf 1080949679992700956))) (node (node (node (lf 10470137994) (lf 131948912148532) (lf 10470137994) (lf 10470137994)) (node (lf 66524279136297) (lf 1098976173398310920) (lf 66524279136297) (lf 66524279136297)) (lf 1925351) (lf 3408225)) (node (node (lf 1286173) (lf 9150666037728258162766) (lf 1286173) (lf 1286173)) (node (lf 106115624304800) (lf 8707628896098669903892) (lf 106115624304800) (lf 106115624304800)) (lf 16913400045) (lf 864793393975787578)) (node (node (lf 88859811084653856798556166) (lf 1004393987374891044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523123217) (lf 8707664936990316838954) (lf 44535523123217) (lf 44535523123217)) (lf 16712130743) (lf 1116998268757737488)) (node (node (lf 131403384971431) (lf 122608163684412) (lf 131403384971431) (lf 131403384971431)) (lf 66526426882121) (lf 8657969249) (lf 8855220874082240544808)))) (node (node (node (node (lf 872488965) (lf 9150449844055423057960) (lf 872488965) (lf 872488965)) (node (lf 4362412049) (lf 122609505861712) (lf 4362412049) (lf 4362412049)) (lf 51133398229021) (lf 3195173)) (node (node (lf 12013707411) (lf 963875879145537600) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 8560027917512914272268) (lf 103916399583387) (lf 103916399583387)) (lf 15638257831) (lf 3375481)) (node (node (lf 270359) (lf 105014500835336) (lf 270359) (lf 270359)) (node (lf 44535120453641) (lf 6789167521225479897124) (lf 44535120453641) (lf 44535120453641)) (lf 132507192074449) (lf 900812289282998288)) (node (node (lf 2751766537) (lf 1099000915631702052) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898670280) (lf 9002857885863061717048) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389615707) (lf 1135023662652096528))) (node (node (node (lf 11208351879) (lf 819750793317351470) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 1062972122370768988) (lf 64325524299827) (lf 64325524299827)) (lf 123709890928797) (lf 3350935)) (node (node (lf 14295408773) (lf 9150539933640156676168) (lf 14295408773) (lf 14295408773)) (node (lf 8389140541) (lf 6936804511016068513804) (lf 8389140541) (lf 8389140541)) (lf 132506789404841) (lf 92369915805712)) (node (node (lf 1826959) (lf 1004392886252634124) (lf 1826959) (lf 1826959)) (node (lf 119860593516682) (lf 828752497295687716) (lf 119860593516682) (lf 119860593516682)) (lf 16577880243) (lf 963865983540641808)) (node (node (lf 3959808043) (lf 990896932522786854) (lf 3959808043) (lf 3959808043)) (lf 64327672045651) (lf 114852675792889672121417788) (lf 85767007666204))) (node (node (node (lf 11476885643) (lf 9298023799943902789678) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 765702099425329160) (lf 135802102669479) (lf 135802102669479)) (lf 106390194929471084095471648) (lf 3244369)) (node (node (lf 12349341846) (lf 1080983764853276748) (lf 12349341846) (lf 12349341846)) (node (lf 516151) (lf 1062926485121859596) (lf 516151) (lf 516151)) (lf 16846250155) (lf 1080956280485314600)) (node (node (lf 417827) (lf 1004396185324437524) (lf 417827) (lf 417827)) (node (lf 100949364644900102929432590) (lf 936838888352776228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104664576213) (lf 1080963973643681808)) (node (node (lf 499749) (lf 1004411580500721714) (lf 499749) (lf 499749)) (lf 48934106587207) (lf 2023663) (lf 8265096193911231774748))) (node (node (node (lf 5301985295) (lf 1080980466318344244) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719529) (lf 1044949469739221000) (lf 106115288719529) (lf 106115288719529)) (lf 1925283) (lf 3514795)) (node (node (lf 85835946946058649289785356) (lf 9150666041026793046100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 8707664924895688933396) (lf 680003) (lf 680003)) (lf 16175194347) (lf 1135012670153392192)) (node (node (lf 127005338443943) (lf 1004403882979688484) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750395977) (lf 8560136020396645777450) (lf 53331750395977) (lf 53331750395977)) (lf 16577650871) (lf 1008916274136809488)) (node (node (lf 1071961176664260750) (lf 108864469663814) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 67626206978131) (lf 3219847) (lf 837761893560385576))))) (node (node (node (node (node (lf 1106053) (lf 9150404808059149271080) (lf 1106053) (lf 1106053)) (node (lf 385041) (lf 1062972120894373958) (lf 385041) (lf 385041)) (lf 9224371956933029675162) (lf 3211529)) (node (node (lf 1140957193) (lf 8855301946572114755638) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 9002677717688710758412) (lf 16711622839) (lf 16711622839)) (lf 7047258149) (lf 3178857)) (node (node (lf 103914386186389) (lf 8855446079352376918102) (lf 103914386186389) (lf 103914386186389)) (node (lf 1736836) (lf 9003001981259928535060) (lf 1736836) (lf 1736836)) (lf 16040911023) (lf 1080983768276009050)) (node (node (lf 8486285992611741450374) (lf 1004413778584485924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192777) (lf 1062942977796276266) (lf 62128917192777) (lf 62128917192777)) (lf 66528306077753) (lf 119852807847952))) (node (node (node (lf 2483200005) (lf 1080956277062467624) (lf 2483200005) (lf 2483200005)) (node (lf 32439284441139) (lf 1004423677276291154) (lf 32439284441139) (lf 32439284441139)) (lf 68725987057741) (lf 3408175)) (node (node (lf 14161436819) (lf 8855392024062220468288) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 6789167508031340363788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15503777959) (lf 3187075)) (node (node (lf 1319067) (lf 122608834625544) (lf 1319067) (lf 1319067)) (node (lf 57730333745161) (lf 765702102512386084) (lf 57730333745161) (lf 57730333745161)) (lf 132507124957392) (lf 1008898681950502928)) (node (node (lf 7046766601) (lf 1004403883113906214) (lf 7046766601) (lf 7046766601)) (node (lf 120410953392339) (lf 9002947960054632546364) (lf 120410953392339) (lf 120410953392339)) (lf 16980599003) (lf 1080983764853276688))) (node (node (node (lf 9740205138888510980100) (lf 7084387489496965791790) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 738667307118723080) (lf 64325255864357) (lf 64325255864357)) (lf 778331) (lf 3547567)) (node (node (lf 1499287) (lf 1008919572671742028) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 7453331359479384997900) (lf 106115557187741) (lf 106115557187741)) (lf 1117024664621465800) (lf 123156241842192)) (node (node (lf 6509830161) (lf 1004413776973873164) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921869) (lf 7453331372673524531236) (lf 44535388921869) (lf 44535388921869)) (lf 2007157) (lf 1135002771930857488)) (node (node (lf 1053944579064422562) (lf 1098983323579875366) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 64327672045589) (lf 139104664527037) (lf 900805692481929244))) (node (node (node (lf 1946296333) (lf 963875879145439284) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651826838) (lf 90165859352584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709957996704) (lf 3359063)) (node (node (lf 6107144219) (lf 1135030259721961548) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 6567779561946705330196) (lf 1564847) (lf 1564847)) (lf 7584194637) (lf 864786790262095907)) (node (node (lf 1351717) (lf 1004418175557320724) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 1062939679261392932) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 105558217064464)) (node (node (lf 892941) (lf 1044940128856637490) (lf 892941) (lf 892941)) (lf 1108007568553951382) (lf 1827007) (lf 783718697629237288)))) (node (node (node (node (lf 1138823) (lf 9297996775047603634216) (lf 1138823) (lf 1138823)) (node (lf 7583834159) (lf 1004418179181199434) (lf 7583834159) (lf 7583834159)) (lf 53332555817045) (lf 3277077)) (node (node (lf 82209907356971112272592904) (lf 7379562422871689527354) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 6789140486433576091660) (lf 16711622825) (lf 16711622825)) (lf 1892455) (lf 3342697)) (node (node (lf 103914654638221) (lf 9150666047623862812768) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821732469624815622) (lf 6567788577942053109796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722695761) (lf 1008892084880637968)) (node (node (lf 2751782949) (lf 122606553071652) (lf 2751782949) (lf 2751782949)) (node (lf 101553901283135817486237712) (lf 9002902918560800620594) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 113643749955258445145505848) (lf 1008919572671741968))) (node (node (node (lf 11074183301) (lf 9298113868637915480104) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 1099000918718709842) (lf 133603213631667) (lf 133603213631667)) (lf 68725718491165) (lf 3424565)) (node (node (lf 46732801187861) (lf 9150666030031676768320) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 765688908372852748) (lf 68723839311931) (lf 68723839311931)) (lf 66528037642281) (lf 3506557)) (node (node (lf 1826977) (lf 12818513928) (lf 1826977) (lf 1826977)) (node (lf 15638077641) (lf 9002776810074652622884) (lf 15638077641) (lf 15638077641)) (lf 7852679219) (lf 95661001654288)) (node (node (lf 128105521160357) (lf 1004411579695415334) (lf 128105521160357) (lf 128105521160357)) (node (lf 981902380739747986) (lf 1099008059235991640) (lf 981902380739747986) (lf 981902380739747986)) (lf 16846250203) (lf 1135039055815114768))) (node (node (node (lf 5033271307) (lf 7600923345159537033262) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593222676) (lf 76971719622664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1827035) (lf 3293511)) (node (node (lf 14429905047) (lf 1080980466318344268) (lf 14429905047) (lf 14429905047)) (node (lf 105565801365660) (lf 8560136003903971360780) (lf 105565801365660) (lf 105565801365660)) (lf 7181262891) (lf 783715955829489692)) (node (node (lf 15100813469) (lf 1004423672578670604) (lf 15100813469) (lf 15100813469)) (node (lf 51132727140365) (lf 8117414159328276348964) (lf 51132727140365) (lf 51132727140365)) (lf 68727329169461) (lf 116553870114832)) (node (node (lf 499755) (lf 1004417077522071594) (lf 499755) (lf 499755)) (lf 14295916693) (lf 1139548161054572732) (lf 963856087936237596))) (node (node (node (lf 85771370446980) (lf 1116998268757737524) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813353) (lf 1062940778772611080) (lf 31339772813353) (lf 31339772813353)) (lf 843811) (lf 3490139)) (node (node (lf 14698127515) (lf 9150548944137946316878) (lf 14698127515) (lf 14698127515)) (node (lf 106115557171361) (lf 8560027921910960783380) (lf 106115557171361) (lf 106115557171361)) (lf 138554573168874) (lf 1135002774548742190)) (node (node (lf 11074289796) (lf 1062972117538930708) (lf 11074289796) (lf 11074289796)) (node (lf 44535523155985) (lf 9003074047650059616292) (lf 44535523155985) (lf 44535523155985)) (lf 16712130803) (lf 981890277923356688)) (node (node (lf 3154468903) (lf 1099000916973879352) (lf 3154468903) (lf 3154468903)) (lf 66526426882133) (lf 8658034801) (lf 7822203205952626606120)))) (node (node (node (node (lf 1335435) (lf 7896071247040891846696) (lf 1335435) (lf 1335435)) (node (lf 532497) (lf 1062972121162809418) (lf 532497) (lf 532497)) (lf 51133398294605) (lf 3359007)) (node (node (lf 5570453523) (lf 9150548933142830039098) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 7748371178268217606156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040927463) (lf 3178869)) (node (node (lf 121508719730837) (lf 122605478772744) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442438) (lf 8560036937906308562980) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 111225898279995991999184976) (lf 819747494782369808)) (node (node (lf 7046766631) (lf 1062954526426628132) (lf 7046766631) (lf 7046766631)) (node (lf 123159329751240) (lf 9003074055346641010738) (lf 123159329751240) (lf 123159329751240)) (lf 1121531563521933496) (lf 1008922871206674448))) (node (node (node (lf 2617319431) (lf 8855446054063609479208) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 134153237332056) (lf 31339638579237) (lf 31339638579237)) (lf 121510733455517) (lf 3522871)) (node (node (lf 14295408787) (lf 1008916274136842312) (lf 14295408787) (lf 14295408787)) (node (lf 4362575925) (lf 6936777489418304241676) (lf 4362575925) (lf 4362575925)) (lf 108807751456828358694338600) (lf 3441023)) (node (node (lf 1237135) (lf 134153237331976) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 8560090981101837107236) (lf 50033081278475) (lf 50033081278475)) (lf 16443662547) (lf 95662612267024)) (node (node (lf 127555698237606) (lf 1004418176765280294) (lf 127555698237606) (lf 127555698237606)) (lf 51133264076883) (lf 68727329366109) (lf 7084333436405832597532))) (node (node (node (lf 11476770955) (lf 8265006131814288850990) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 801722100888010760) (lf 101717107957927) (lf 101717107957927)) (lf 53332555800657) (lf 3440975)) (node (node (lf 10738647188) (lf 1008923970718318668) (lf 10738647188) (lf 10738647188)) (node (lf 138551351550108) (lf 936825694213242892) (lf 138551351550108) (lf 138551351550108)) (lf 15906726059) (lf 89620667269148)) (node (node (lf 303139) (lf 1004392886789505044) (lf 303139) (lf 303139)) (node (lf 61028331806791) (lf 891802892078989348) (lf 61028331806791) (lf 61028331806791)) (lf 112434676543674628493180980) (lf 138546787024912)) (node (node (lf 2885984269) (lf 1062972119015325738) (lf 2885984269) (lf 2885984269)) (lf 16443416725) (lf 2056439) (lf 1116978477548535836))) (node (node (node (lf 85771370446980) (lf 981897974504865844) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953542185) (lf 1044936275599491080) (lf 35737953542185) (lf 35737953542185)) (lf 1990887) (lf 3440993)) (node (node (lf 51129505521677) (lf 8043744303011894837332) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624272032) (lf 7305712375291212873748) (lf 106115624272032) (lf 106115624272032)) (lf 1957999) (lf 1080966176089964602)) (node (node (lf 88859811120682653817520134) (lf 1004396186398179364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 6936804527508742930474) (lf 62128917192783) (lf 62128917192783)) (lf 16577880279) (lf 1135012667535654928)) (node (node (lf 131403384971407) (lf 1004423675799896124) (lf 131403384971407) (lf 131403384971407)) (lf 66526963769429) (lf 8657838145) (lf 9150368779262130241576)))) (node (node (node (node (lf 1409359877) (lf 8855337967672552390696) (lf 1409359877) (lf 1409359877)) (node (lf 7583834153) (lf 1004423677142073424) (lf 7583834153) (lf 7583834153)) (lf 68725718605853) (lf 3260709)) (node (node (lf 14161191059) (lf 981890277923455040) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 8707601870102859120652) (lf 138001394393259) (lf 138001394393259)) (lf 16040911047) (lf 3424633)) (node (node (lf 270351) (lf 122606686879752) (lf 270351) (lf 270351)) (node (lf 48933166964745) (lf 6936741473815424745508) (lf 48933166964745) (lf 48933166964745)) (lf 132507057856721) (lf 92364077334544)) (node (node (lf 7046766629) (lf 1004396186532397094) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 9002902921859335503928) (lf 1728595) (lf 1728595)) (lf 8389615675) (lf 981902372551442448))) (node (node (node (lf 13355835527) (lf 864786790262145070) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 1099000919389798492) (lf 29140480991253) (lf 29140480991253)) (lf 139103322218653) (lf 3375425)) (node (node (lf 954848892909928580) (lf 9150566955237920948296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 8560117989505461846028) (lf 4094074909) (lf 4094074909)) (lf 136905372803273) (lf 95668450738192)) (node (node (lf 8191210140627507527822) (lf 1004393985764278284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128656686538890) (lf 8560118002699601379364) (lf 128656686538890) (lf 128656686538890)) (lf 16846315731) (lf 981880382318559248)) (node (node (lf 7181033515) (lf 1004423674323501094) (lf 7181033515) (lf 7181033515)) (lf 64327135158293) (lf 114852675792886373586534460) (lf 819740899189112860))) (node (node (node (lf 13624500363) (lf 1008901980485681198) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 801730896981164040) (lf 100617327796375) (lf 100617327796375)) (lf 106390194929471083827036192) (lf 3162451)) (node (node (lf 12349341844) (lf 1117012562409111628) (lf 12349341844) (lf 12349341844)) (node (lf 516143) (lf 9003001976861882023948) (lf 516143) (lf 516143)) (lf 15772246187) (lf 1116985074618228776)) (node (node (lf 1351843) (lf 1004400583371014164) (lf 1351843) (lf 1351843)) (node (lf 131405532717255) (lf 8560226089090658467876) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028053) (lf 1116992771199516688)) (node (node (lf 303117) (lf 1004413779524010034) (lf 303117) (lf 303117)) (lf 103367511432038939215151126) (lf 2023647) (lf 8043744272225569259548))) (node (node (node (lf 11745222795) (lf 1008926169741606964) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 1062977062656868360) (lf 12953526455) (lf 12953526455)) (lf 1990819) (lf 3539297)) (node (node (lf 85837127663781805736280084) (lf 9298239993616737894484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295834757) (lf 9002902902068126203924) (lf 14295834757) (lf 14295834757)) (lf 16175194343) (lf 123156241842252)) (node (node (lf 100616656707719) (lf 860290893927120932) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843418185) (lf 8707709972986590625834) (lf 62127843418185) (lf 62127843418185)) (lf 9150697582724241866934) (lf 1080973869248479248)) (node (node (lf 1071961176664227982) (lf 122608834773062) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 67626206978123) (lf 3227907) (lf 864783491727261736))))))
set_option maxRecDepth 524288 in
private def p17252 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x53c23146b38a0607f2358c50903f91ab605d80d68d571a4433a46a785c22faa350c15105ed1a0e09286828d37140c0fd409985ce026234cc16117e1041601481048c03111430046958642308233ec5f118190f1e24483c68ce31134618466f842230ba22ec161181d0ce60ab8be6861f111422e425585f20c3a0bbc2dd04a905660ac817682e705640b9417582b205d216fc2fb067107c616f81f082d7055c0b5422b82ba08aa323c2d917610bb616c82ec874b0bf41d2430d85f20c32201c44708050d6e225835a8c8b191c32246378c8e18da092c67d0249185633e86148cb719f432d463d8cfa19ba002c63d0009182e31e860a8c5b18f431646638ce2198a32cc6950cb118be350862e8cd31a8433446918d5a1aaa31dc6ad0c75186635986188ccf1acc33346398d6618e2318c6b30c611a1634886988cbb1a6c32e46038d4e180a224c6a70891197e353865e8bab1ad42ea46838d721752340c6b70ba9186635885d488e71a0c23946038d0211ca2ffc68508e5049630c8124800b180c00245f98bfe0012224c5f900090b6e01883d5060d0a5616d8294852f0b6c14b429985b60a621efc44907bd0f8622483e086bb112c1ae4459888a1162616c2e31859119e2268466982b114460a4c2385c6308a053c543014d10f60a7843c97eb0b6c5fa4be585f22f925e8c2e717a1169e21c85a683f70b9c0fd420185ce08020e2c163038907260b181c8838f058c0e34405889e1012403c165100d0d86229836086cb114c1b2426385ca098a133c2e504cd09a6172826885530b8c15442a385c60a8a150c2e3054106260b08188830b05840c2418b82c2062a0e5c163039508c60b28230846b059411a43eb88a20faa1f4c45107d10f9e22883e684cb0b94132488985c62222119c16504650f9622883e485e70b8417942f185c20bc2231c44d08c5102e227840a880f113c2034409889e1022230c44d08c1119622684649833058c60c4c09829a3022307c4510c1d2fa60b28be88afb0b942be4bc7805a2f1a5e4c16117912f160188bc49887140c29348039006084c3aa4099813e026460a8c009883032406b466b8cfa19aa319c6a10c6530fe2818522987b052c06b4c3b829a0bd261cc15105e930de2758480986b011425383169867020403f8018986310ec23146138706184a617c213042a1dca616c5a90545117e222845e985712742654c2989fe13f42404c278cee1a7e350869e88b711140a1842508b50e8645388a9074222aa5f8cbf109421202612c44d18490a9617182a4984b054c23143ad889e11441d644a1894a12842f4422982ba08a2611c5a9054930862488039183f12dc0258c1d8d1a182633886089837058424e8184854f0b8c1534c1989be017c0e545bb8bd6152c2dd41ff85ce07fa60bc2e1029a0bc2559cab31552074c5684ab383ca073c5594bb783c62eda53fc5070a0a1202233c39308cd29be537819714fd305606483e68263049c09880d68057057c015416f824e04c406e402b805605ba609c5c70ac1184631e8610982300cc5e54c0f893a01e2606c3f708b5302e0aa82f498130b3417a4c0780f217a2602c45308a20c5a601c5910bd118a6353862882db057c017816c81bf11340aa846681b7036c09480de814f029c1d9425385ba094a600c03f01060c5a5ffc02b17952ff602c833c8c270e341bb87808b4b1ab430945a38192037203cc5a50b46120203ac075001201e20c3c161030d0bde17082f686c7114c041836297f701641a04bf98c8619ee33e867a97ef031c0a8827f01b92fd62d080e9052d2fce17185b117e313f42f4443d889a10f423145b3889e0b8c2d985e897df00c41814bed8abe173a5f5c15505ed2fa62a180a704692f9e243816a97cb125401d830e8d531874303c6a90c0d2f8e281852497c300a40384bdf801e01c25eec029022601e25edc5a90bd12f662e584f4878f16dc1e38556821b052c06c410580de0414086813e97af0a7409f4bd5821604fa2bec57d019e0992339c0090605185e28c85e88c1f15f406783e68c03050c092845b0c2e1acc33940b38c3e180430780b297a700b41814bd18a0607fa528cbd103c2077c5284bd1948e079c5354bcf80ae01ba5e6c44d08cd2f2624e81ad04b601040c4409b89be017c19f40998136026409f46538c521a9c34b46239792188a1b1c50906c507f617381fc8c9f19c432746498d4e194a2fdc5fb0c912f2e0af816c97931a9c3434689819204fa2fec5fd0d11192e2fe864a978f0cbc1814bc587ae0c1a0fcc2e703f12f0e35386229783057c0b7460d8d2a18325dfc0c50186006217ac2e105e9169e2d380ef080d2226163814d05e9201e04e823484df09bc13c826d04ee201a137cbbf111209bc40e4bbf84e209ec4024bbd83c2077c0e68ab297772d9c0f38a9897732dbc0f38aa0976f079c0e88b7e8f2b1e6c3cb83f30f292ade0a580c701b923060b08477045e062a45ccab715220904569437f91720dfc46088b7071a1de2460c38706e6231a45cc8c111c61e2c1c488b891830e0446083850efd0e061be838106d21e3a1bfc37f07060db445d4bb5807a010409f490b8506031c06d43ed87da0fdc1f7890087db242c1f68902976700b41834a45805202fa012cbb3004a00740108a80804b2ecc52a802514892ece00f8023004e291a5d8c14905d9) (q (ReplayFast.packedGroup 6 0x309c2c6488d8506099a245c1a70915216601d817490932124120824314a9212652b824d14bd198e24d83128c57198c315484184ae0a92202c39f081a10141fd834b119520f626b84f2901f135c278433f89aa0cfa272c55109ca12ca406c4df06812026404822a82b3124c0ac480b84ae08d21f2c0c907c92026314861a8d4b191435248058016005403947fd8016005403847e989220c6c28a84b48d53081c10b88588d2b124425a4621822601da096c12d0d19160600e85808c3f303c5e046078316001c5e045e188ea13ca2dcc47509d916060438048876314dc04f83d10761155601c804a8aa700440c5412d807204b21bec03906f9122e28884b48673182c02542e58042090419c4139989612da096c60900950136096848b009904b60268139025a0b941738553183506a60d4816c8aa706b406e448b827204b406b803117de0c1c2f0848b02720fa4171812d05ca0b8406e80d7178a0f3c2ca8c53052206340d485810aa624d42aa892e8aa717842ca8319007216e45198a3713c6263412080210aa516e617182e50b7200844c9899b131225e42c283dd0eaa225c113888c8b7300e402586070c3a16e4521899313ce1234120816a8b7300e402586050bf61244298825507ba28b22c0c5e10b2a16044fe4555926e248c2aa89188b03280c4c189db141215562c282410ea9154e19c86a9009514c624285850d290df6302804a86df0df41c088bb06de1df2245c2e505ce0c16253804503150b4e25f8594847313545fd420f8eea081c42d420d85c60b9c11b409185c60b9c606404d901201340178972809b02444d0804d047e25641208bc5138d0136405804d04722474010809113420634298820f0b02164c4e3848d0a5e08340b5420f8a62013411c8091134204e4171812d05c2035c018848b0c3e1a1410783d707aa02ec4e389bd091a14bc2ab85b50b720b4c4d4420f85ce0b844328841060a083c261887c8917013448e8021031a05ac246848b03ba271c4e189a907ae171c2b24531876a04e409683070062035a157c5370ac5045608a8a4484eb16143aa4239809a059c0da423780ae071208bc321092200e412a40b38a62025c1d24091809a063417182e5046608c45f48c530a7202444da8959138e0efc1268027091a02cc0b5404d809a26846348116841b1554105c6850c3d01366088973009a0b9417382e1022e08dc4d28291123a31b440282050fd1045e172804d05c221843fd82e7041620f2026c84912e624740ce82e505c604b4170880b0272035c62989a104ea247402689c10b26271c297884912e6123401089b90b0208e43fe87ff02d6187c34285550aa60f042da82af137a26a408b82d2809b21244b9802113720b8411c82e7064e068419c87ff0fce1884304820d0099202e09c812d01b9202609c812d01ad09d611c82e505c21d5414889a504e609d43ff423998d608e4404880b109225ca405cc6913420b941708237048226944e382910b2626e448e8327138108e663489a105c60b94170884912e608dc11f8241047226944ac89c713520a442c08593123a27046368021090e1a544d6880d101602ec2af82d2901b26e4171812d101e172423189bd101a115c19489b2901f0b8c170880f05a6045c0a789bd08462032424c139025a05b406b480998d60b8c17382e1111e2124105880898d30b8c1728c6898db068412089c10b26271a635c2e305ca089c4d08c69846608c46298539001625645e589c7049a25ca633c16302c207ea2a0c4c10a4514f62a0853c9863135c276410180fa30c2071c55f0b31019603280e3020131960aa84649757104419a836b1755318e1cc8bcc98c3051c1c4845e98bf15b4060817694ef222440145d58c761752530ca61034e067459f4a6194ee067c5304c5d83ce078454e4c5b83ce07845474ac19582077c5a04ae196d6077c5704c4f8ad20294351867b0cd6117c08e83de97772eec5f8c1e103be2b72052c5690b19028e05280a3027d243e0038bde91e70b8c076813e8f2716b42d8848084bf230412f475f8f261d7c48747938f260e341bd88f28f271eac1bb879286cb1424041836491eb030462748e9855a06f45f8477b80ae0e1626b81c886fb0dac1c2837d0ef51d7e474836b11e909b6136875e830702040c181fe816f02dc05e801882b300dc0ac4c518a12314262cc1f9026e09a262bc4dd03951f963ba821b115d10be62b87e5085e239262bc42b084e1f5a32cc6590cf131561138bf498a7027411846ab8d560c3a628c08303fd313e2b6825298330d8c60c80e090df21bc32b4c4d80522f3a625c5fd08e51ac60bc81fb03f2177409b826681c3020c35840ab81560382617c2e3185d31260368ad08c2b18543214c4781920fa212fc25f046931162bb85e8986313ec1ad4c2f8b5a0a9429ec53d0bd100be0178bc09843190c33d845e981f00bc06a4c0d89ae071a556c1df15591a26228868897f302e405a801890df19a41f0480383f207fc28281ca8eab1d54401821710de03fe0a88bf881c3038407f463d825604dc06a45ed8ada03041f045bd818e0992201c4e50bda10bc073859d066a16f431e840297f30a2417b4bf181d2168414c4beb825604dc06b4be781de1022357c4a7062918f631e86ae9763052c05d811a8d7310fc0a746b78152035a35acbf9061d036606380d8829f) (ReplayFast.packedGroup 6 0x27426b877b00ae07b40e5829b04ea04e40108037009605d40b9cbc30c0904e649882491249027622782390f0a121c0ab879f013a26dc4d8899f13760bf429684cf0271027622782390f0a121c0ab879f013a16144e98a11144a24c417d84cf0a5a008401b8338813b1e7c3c28451089e12dc343868b17861a1404e8251050605640b98833106a1b7c490892d037e0e8a04ec09d0bb604d44038c530a5611ec1538113148a0ed42a885b509e51336243893f129a24540c98585099909d64d589bb0493092413a415b8f4217fc07b80610f0a178c09e893d133a10140ad84d70ef607fc259c05703960a6c014809d02ca04bc2ef825705ea00640bd85950521101622884530809056e2278239130e25dc267815b090a1e7c4c5852d05fa027430186870d2e161c0898a45076a263c2c284b30aa2142c2da84f48b0f25dc0e789808a1f015c0e444e382262912266c02113490eb64a08943128d03ee50b83fb145503de030802f005624ea044c41112190186044891901f625a40ef80fb12ae22fc04487850bb6177c03089710b2a161407b896b0b9a0d4c2db88ea81ef250c4ae84cd02b6120c46483c901ee259c17e83ad031a3042030c08900c20f4c464406181f601841e6896680c322fc07d896b06a6018409781350236077c4ab87850bc6113401984e30a422594287845711c5138e2268451089e0c0c194896107ba235446b84150f9d03ee45f81df0112250c07d81db83b625da07dc8bf01f602221eac4e3096506a62498491134103ee4a180610f0a178c09e85df118623241ea859511b2276451f835301f6161c0d481fd0a46272428881ef1272021c3a140fb947e113409a80fb17620eda46cc5df118623242ca85db07aa17344a1878503b627544e983530b6e161447548d18a9a23fa461c3d7119122fe4b781df005e266245ec45108a6124c248867e83af07ac0eb89d68113262404447c9892600dc0cc81748f0f1134229839a8cff281c61a89c48c8b135c0e54583899e180a202c49309220ef64ba8c3513090eb620283d312e225a429681398b0a04e2044c061025e04d41d6808912d6258c08d83bc880b114422984930922256c61a8960877b0d2c4b88785089a177c4b485950b0a03ec1dbc7d7082a239207bc327122d02261d688ef0f9202241a583af0bbe113c2ca80f7077a10141fd83b711f5101651783c111a10ef622680fb11ca02ec20a87d681f7113c46f40f78696113c51283fb11bd022647783ad0f920d2c1d78785089e161c1de84050b0a160c51283fb117a03dc04480fb08bd02262278453118a0d541b889ff011222d207dc67f0c8a113c07b826b01761f4449880fb05da227c144802f104606844c740f781ee02ec3e84089889e0ca44988a1d01121e1a45ec44d089e236a202c44d089e28e451783fb11b6114422783f311a90ef62268451089e0ef451c8a2f076e23da1dec7850bb6161451283bd0809161e45e85870b0a27b245eca390b1627ba3e4c785143222f43e48585142122f62ef85948f9328641d78a0f077a1e1450883af141e26a446c87c9064e24a23e4c44d089e22fc46188bd082a02ec3e448d9889a1144227832913f20f744818909082223624d4ca11089a28341a7845711c91a0e2288453092612444d88c3513f1100620083ff0d05269601b8c1e9343114422989bb186a27fa47bc3fb11f20fcc47b499588a2114c4e48c35141524d6228844f126923be1d68a1313421e1451f84850bbe0ebc5138595146216144778327126523be4ca845108a623bc1ee8a01186a26fc49980370332307a477c451089e114c48188ef066a23624d0c01d1265266e0188306932b1144229849309221f6e4df8c3514010eb64ca8bc50759106e226844f0836266a1d6c3ad00c204bc09a844f12d6258c08d896707f626843ed83b712d126864b1896b075a259c1fd834b0bb61014226844f1337109446d499587ae25cc0ef89569327171c41e498d889e114c5fe49838d3e1a021d1c3a30c0525e6044878092b3309c2c74951827604bc1d780d6879b0f341d645ff827604bc5e280d686730ce42ff4785827604bc4ca8993131a04ec09780d712f225445e98a3512b228543c283af14520fec1ee8983140a0d141948a208f7b21cc3de841510e126564bc8bb312a1264e1eb80d6931b28ec4c4c2db0f41260e22685df089e28d42ca88db089e0fcc46f43af879e0eba4bcc97303be26524b9c033178125b6228844f08a60cf419d801508f60eca4acc44f08a625645fe895092b324dc4b6802f123229040f589949287113c229805f09be0d0a49bc0a90f4123262278453067a0024183479f88a2113c053478582761134228812f089e114c3c2879f11da240446b8335142a2ff419e8951001201a418386ad0fc11e7e228844f0f3e23543d08937119202ec3e7841507aa28ea49bca3508a2177c1fb88d9178a16523d0c13b025e035a3cfc13b025e035c16d8a3b0822250a3c2c44d02761144097844f0f421e1449b879e92871144227844d1202108421488f701761f7a49bc41114760b6c06b45d58b42175462a4935813e0eca497c23f12850ebe228844f075d0eb629b83ac875f027c1d74923849a05aa48ec945186a24fa48cc44f08a622ee26a833a912f054414682f68d5f05840af81b28cfb01143574445888a108c2a4867d111f))) (q (q (ReplayFast.packedGroup 6 0x85c4434959856e1ada35ac5f70d6a133a2fac5f508bd25062fa845890670ed457743bd877a20ca49fc54d0b191f3e3e7813e92730dc435b493180721a4c34a492d81fe0822493ca4915560c8455848598bca178c003800f007a01040378c3b029a2f5224ac49510b1245e0a58074909305cc3e448098a5e20220b3c1671092296411f8a749003245c4004925844e2dd248fc5e50bc6044c5f080d100fe015409f4803923e093411f8b8b10062e5a48fcb0b15ea0904172829b15f924761098752922f086c38a411584361c7204cc5e30bba30940a980d701320f2c08a48fb91f601142848380921b1d64138874a9213086410d876a91ab086410d877490571cac10d88388d53086c10a872284131aa410c821b04121cca413c82b104e20da461c8c311a90c6e5ae831b16c920ce5ad8aeb04862cca3a1c8330432086c3b2405980b201ca337c7430436082410a87128c3b1874337821904361c6a481cb6103ce2a5247fc3211525209e1b5882691f701140c348f794b6065c53448078082201a478ca67032a2c52477cb6703a62c9a46cc68b029e01d23c0c8d10f02074c5958321164101de03b813e91ab2cb40e88a9e8dbf01fc36f482d905a084c3cc462389261f2431184b491a329ac0e98a5c9187079c0e98a8a917f21245364899913222f63c887a906d61e2a44cc217114a0de445646a585da1a942c7481f866a2b523fac54b11a110de2b584368cb3085c45688a5115e051c03d83790be20d7432c845e8f9f04cc3e781f88e871fd439482030e851fd610382130fe91dfe40f82130efd22364368835842e1d4a419c77f042e2262354c6a90ee608143a1461d8c3a19bc39440438a1217942f183171802003c021481b8a12206a414cbc9027d200e14d82e48087010c4018bd703f1206e1c08311001e02040668803053a07e2327c6250c9e2f92403c25b0311144640385130a21201e5b5851516c11ade0a486b68fc3015403bc10b00ed1f7e0a98bcc8f032dac3c08a6a8a2314445af45b78bde16da3e7c29d00ba200a3c7c29d03951e061908b588dbf015c0fc43e186160f8235bc5f71842133a349cc1d00911a2e08c80748147028c1d946838bba165233fc95908bd191e0bc85548c4330ec03a461d842e084c40d4603984e117a2dbc56b0a2f145c2c7869f0d25169e2a582791739168e41f82c110b9161e2c381e503c62a7a2c3ca9103ce2d4a245c3f3189d10de2f584368907120c245425f8082097a2c1cc5d15c1123e103848e82ff0b8c5ed40cb819605fa20dc42d08351556063888c8a57054c2d144cf8bee191a266c0a901ed12de22785a6896707740e68b7a86370c8c18d8b56891f080c35e446f85ae03b415441a5801a30a20cdca61033606945344445892e12642f4443787ee11121c5c437071511b602b805303f9101e18783a78cb20d721c5c3a701df03bc203438982961ab21c3c5dd0bb215146144373870e0dcc1ba838b11e10dce1c3878f06e61ea21c3c389070e0dc43c84381893e0c4a066c5e50bba114406683e9007e04fa133c38104ce1e241ba88c684cf0e241b8878082ff05fc133441183462982202c08d0116293a1dec3bd048208fc57f43bd95ee09345c743b5876a2e541268afa876b090411f8b08874712845da818886730584253807884eb0fcc13a42fb82aa118a172c05703950a9e2ec85cc84eb17c405242298a5e08a2124c24d048625ea123c451089e10a420a88d484731134228844f0f9e1f7c20887e0837f0f5c3d040b387ba02ca0d0c1131899064e228844f0a6e0eca0adc6b700c105661b6882880a3014409c84ab037d04e62288453077901460ac8051064e2682028c5ff132a056401084870956078412481a103260144126824702b6027409c41a18bfe26540ac81a1090e00d430e85fd047212da124c45108a619fa11cc5851341082e0898be0806b124c248803502b1075615482d0837f04ec09781a98d6e03da01ac13b025e037409d812f0d6e06a419384ab006a12ac07b840503c222f20adc45108a6056a0c9c1a102d505d6105816a82b7277461a89a282b311442298927186a247a09cc45108a627ac61a89a680a306841724035813a17fc3d080f700c21e14227848f08de11b42498491080a265409c82390d0605644d789a3180a00d4007819f123e0084172861b02b6267c0288449012e0ebc4db415b8052176c09a84d702b5056601487850bb6114409a8453186a056426b805702b7072c31082a482b312440e689ca82731144229891c813b01843c2845108a602742498491123a1e1404e84930bfe12444ca848f02b61e842ef802902b205d40898595027226bc5ef8c0482eb176c09a82a718a6095c4cf81d513550566014815780ae01ca04ec78502b61e842ff8061013a25540df89c90326113c11c8a190f3e28bc17e848702ae24e40108037009618145e1817502b207b412888070ef614ac2c189d8837f113c11c8a190f3e28bc17e8785090e055c0b88257037e265440389d90a56133c30189390c0a06840108554813b056c2ff85df013a165409cc7a104ae314c2298451186a176c09a8139054e2f740308785122a09244a241398f42095c629845308a230d40308785053606fc4a28139049306840108531129906fe12b880708f612cc3bd409d82b61e842ff80610f0a177c2ca84cd033e) (ReplayFast.packedGroup 6 0x19dc38b885081df13f4281850101fe081c102837d0e961d64138856b020203bc203876707161dac0d2876d07e60bfc5e089ca81df15ac13885f10a021da42ec84f70eca0fe41b889bf0eda26f407741018ad609c427f84fd01fe1b0c24085f106ce146c080876707161dac0d2855d0eda0a9c1f98633081a11621c5c3f708410406280839681df1dac2a681010d461632056c4fd09fe140c07f85dd0e8a02b41c5851b0a3a1abc07785bd090208bc4e382d1176e2acc01581b881df0e2c05684ff0a0603fc0db8439040e081448680ee871702b427e84ff0a06140407f85dd086e16f413185bb090214e411782d10c0e0e2c10b87470e5e0af42d3438b90ba168c41f838b12d1181e261890a8b7713f427f8503040e08143bb874b09020b042a58539045e271c1688761037a2e0221bc0ad09fe140c07f8437036e10e644789d7107e09c442241b7898606dc30381b8886f13f4281850101fe081c102837d0eee1da43a58759058209c421c40ad8a0603fc13582830b760d9c07789d9111e10dc0d280ad042e210c4dbc3f30e7902b639980ad107d03be1b384fd09fe140c2ec85dd040e08141be87770d861d2c24080ef07ee0fcc3b5893f87521db22ddc28304d613f407f85bb136e223e28189d9086e140427b86ab137a0fe442b821710860dc439c45bb850609ac27e85030a0203fc103820506fa1ddc3b4874b0eb20b0421cc439136e1d9221cc5d909ee0fe41b889bf0b7610e43b648578e66213c422838b127d210e4ac888f10850e2e42b838b109d24fe49f8852886f272410b8149086d2726399885d108a272442844378e8e1cc421b873a93b31d0410b871893af085c13987308c030fcc060860093972d740ef81cd15ae143c5c244b389662d240e78b24938b04cc154485b89d203d403689c48e8b272c3a2821710b5272e10382050ee91fb639a82130fd9180620a80e70c011fbe39d82130fdd27260a38436938f136c0e349c580ea2b723d4c8ad042e1ea2401cb6f039a077c4018ae4938707840ef8b0b123e2b9248ec1e103be2a1244cc02f177520ee03985be9073316c560482d84d606c20bbc6a30cf6117c08f811d02ed20ae44c89589003200436582170df5200610c821b0d851cb60b1816102ca3162354c801042a24722bec82b10710fae41d821504361cb21c0c6a91059033e2ee80cb0afa033c1c0854307d5270644b87128b1f163c4d249bd89fe14042ee83a901920fa461480130625242e14189bd1215069626185dd075206946148bc102c206d24dfc07d06e221ba4dec02f037125860a9846709fe14042ee8c4708c603364b080cc9377050415c82ec9373051c1bc845e936f130c2798528936b049c17a49b38bb211042ae85cc93631344277426382c2059413149af89b6143a24bc497099126b624b84c69357134427849a78bba269a4d4c1490bee09cc1f9845f0c6619da4d3c4c50b29193e2f585490b1905de351869d0cb618c41ae864f02ed269606083e0924b054c5e685dd113918ce34f86330a8e029222cc67708b1150e0b28543090118ce2b680c10bb2177433486331249268e11782a49343090c59a458f8cce1a742c7493f80f621ba492c3df11ea0e7c1128544913b0ca462343a987523052425c5c90ac9104628284f0833710440cd43cb8796085c102837d0d5620be0a9846687971c640a984670213212c1038764819b17741888313182a310400880cd0796042405f471b8506062a38cc37d040e215a22dc3f510dd0e2e1b8884a820720fc103874a81df17c42a582c10b761034211842b0826109c44f87c311360e2c07787191139040633d865b08b2116c080840f0e160ccc081876e810b021409f4719873e122a2ddc54b0be216ea210c5f10a9a108438d46ab9096085c39a40ad8be2051c10b884d10ba109c35580ac8e2f1a7c49f40ab8406081c38b8719037a089c05581e103ce2c6c5ff8aa48fef081c4d046918d22084c10187448d231fdc103872a8ba715342a5882e8b77116433b86750d3e1a442c685d30b7523be02d81c891871fac2878bba8fd71fac477486f818221ba2a7c54f0ea9223e15e86b690df0c2c2b6886e8fd707340f08b868e37223c22c46798cf22d7c0c78b728cf3067c0cb8b128c1b069c0ca819d162d17562a6872e8b7f2ef446144398856108c209870b0ed60e2c3b744078ed20dac3b3437d8ee20c3e1028740820710e45f340ab837a2492047c4470ba901960a3807b00d60afc2148407061e19d433c85a50c1a0194055808e815b17c416084e90a96109c2df40ab8072040c05580ad08920df2389c7eb0e26084410187328e271fac38982050e351fae1098217040e1faa4d0c73504061c724cfc727040e1fca3f3c7e70426080c39747e78e2a081c3f347f98ff2081c396499595a6077c5aa4989876a0ef41908166907720ec10987ae92f72bcc0ef8a8691f7077c57145d585ba175245fc2810b2d20ce59781d1154120ae10a882a876b0ed4419897b16d9059e0b388be907320e410987ac903723ec40d491d923a20024c2c985151e0734553498583be074458e45b7895a16da08ac215022925ee121824d166d25de5ec8c648c9f193c24a486f90de0d724bac1dd03c62a624b4c54b174d25960ef8ad68a2f17bc28b495d92ba069c0cf8a6492c3001c189495d96be067453e495b8eba)) (q (ReplayFast.packedGroup 6 0x13f427f85010bca178c2948331062e001c0098011018a00fc06b813f020e02fc1e783d709e60e1c1648c5281871c84393836b0e3d02ae032871302a20bdc60887e70cde13fc13f81850d2203bc26580ab0c1a12c40b48a6881570194337850109fa01dc05589bd060102ae3898151179a1a4407780f307ea30444e584050e4e0dc43904099807e0c4a03bc0650e26054417b8c110fce19bc27f827f030a0bd427e86910a361474067811f0a1e01dc23380751812222408980990712230c62080c301e608c41f980ab0fe502662b2809880ef19bc27e850f0e26054460882f509fe14042f285e301de01f418883130192001c007803f00ed047e337851d0e26054417b8c1109fe09fc0c2851b019e0bd427e85e514a216fc2c189c703920a7402d868911860c9c077846701e604061f9899e81e71c9410387f081df1fdc3f640cf8c1a29bc0f088f6819b230c26d87ea815b05a446881951632074c586409f982a310404f84e28133174c40181d303c22cba03ec781039a07845c48b83064229ca032c5dd01fe01941048647019e01f410b82190f5a1d7410b821902a62f343c589ab06ce309413985f3041214243c8880114fe13dc3a982b7019a18bc05680990f460fbc3cc8671087a0b5c3d7871100ea13a462440998ea6054c4d585070bba0324623852b075230546208799013214dc054802f0a9a093c4e18994815b26ac05686330f450336320865713760bb4388811f086a0d6c19a87a6815b054c28385dd0192311c60a8c410132226203ec0cf02a6019407f82090bba191c28480ad043623543b487590e9615ac13880cd184a26ac3b3807d124a1db41f789090ce210f421887770e161dbc160840280fb139c0a98bcd06ce13dc28b84ab00fa07d44b981b4819b086c3a582710ad617bc10485090ed2054c3a180cd095a1db41fa858e815b033c0a9806501fe20041048a7f0bba191c457895b111a1dcc07789ab114601ac05680f307de229c338843d11620b5c03a82c109d22b42079c153179a177444e88a8815b1dcc0a98bcd114601ac4d58367184a1424452807b0a0a02b408080f30bd622c421986b911560cec03a881e81e7229c2a680c107b609c42b585d909ee163431986a30d3a195c335863106b60f7c47a8333073e0e84113840b01e62242080c153114619c421e88b110b61f12056c1531356141c2ee80ad115215340648c47182a310404c8537005e2fc455040ef8ee6082428488a500f6054c27b8743019a0dd422d88a8819f019407f8801041229fc2ee86470a12033c10b82190f5a1d743a987a901de0fdc1f9879907521e8a077c273043220ac3d440cf80ca03fc400820914fe1774323850903da0634067831901de086c46a87690eb21dc43a5810107ee0fcc49f8908820309c42b582dd06ee112c2f8821b0bb213dc08086330cae19dc34085f51282047c0a1840d06b61c2c19983ff17ce1dba080c2710ad60ddc2f8821b09ee17743b68177075216342a6890881df019407f8801041229fc2ee8647115e22b44ad888d0ee603bc1fb83f3015903be138856b0be2142445289b90cee1a7c319858d0a9a02b2067c5dd00ca03fc10486470a1213dc3a189ad06fe0e74067821b11aa12b43ac87710e960fe413885b709c2079c0f08ad900561442067c5dd00ca03fc10486470a12200427b88af115a256c4468773114a17c41fc856b04e21964630830b0cee1c5c05640cd8bba311c231849f0199031e250818a815b177445388a9075229fa03ec9730fd5019607f85dd0a02140c27f84fd00ca11540a984670e8a0f2c4b0831100fa155414180c704c609940678217040a1ce439e8481061608bc29c872f056e09e45cf8b99015a0b42067c4fd09fe177406382650a860894131850308aa0f2c28085d909ee033c399884f10a612041ba807b0ad20fd4185822f0a720d7441f88470cae195415886690c760f845fa812310aa0a5c2cf885d086612dc16785ce819f1774063826504c603bc2dd407d92c2140c07f8455079613f427f850109ee01f416c8217040a275c2f987310e721afc39e856b0902112c1fa80c1134a18cc33686670d0218dc34e8253014a08942a38387015a1d1c2ce864f0e7e0eac39d40ad8a06054c33885d50e7501f628184550796140427b807d0e662114427885306ea01ec22d407d8a0611541e5850109ee081c3b487590eda01f41fa886f06d21d9a032c5030a0203fc2ee80ad0e8a01942aa828301de276430386ab019e0fe410b872f0e720adc13c8938819f140c3998501109e0de403d85f109fa13fc27b80cf0d56214c1fc8c6106160e9a077c4fd09fe17742de8543044a05c428085e50bb2178c27b8207040a1da403e8699045e1d2c3b082b1037a07c4313863b17ea0a543b780e5096e1c2a032c4fd09fe140c28080ff01de276408081b704d6019410b87310e5e1ce435f8481034a0dac39b41a58a0625644d483f70e7a069439d40658a0613fc0db826b09860c642f884fd0a0203fc0c684f70e66213c37586e90dce20fc4228379090215ac153884d00ca0e2c3db885107120694062831706610a9e2818501109e0de437386eb063217c427b851b109a01941c587b713662142080c50313b2140435583f90202085c4eb872f0e720dc44ac410187f217c4281850109ee1ccc41f884510ae3184138856b137a) (ReplayFast.packedGroup 6 0x85c40c408580ca021212ac25505e910d65828aed04822be2219ca7f0902135c0fe43e78426085c40e43d58eea084439543bb8f1a1e0c1fb878887572d340ef8acc84b71f9446a825a874b128c2b9831680d3135c034431f8ee20fcc3b642fd8df608843614255825607fa115c52f045502c60088526812b2cfc2c28b4280d319140e3805b03fd018e2b983e6808f0aac0ee85868047054406c400587760012001c3ab01c20cf2000c3dd09220be42c283b90a5a008c001800104aa19342fd864b0d0a1a1c23983d50aa1008e296849109120f742c283a50cc2197c2fe869709c9001604a82fd004600e418f83dd00d211c423582550ca2184430580050162018c0234069812a008c01c83dd074a1994308860b016201a4023443182f207fa217c137025602f406b442185120bca1e9c3d31095107623b84ca881717fc176440788a23112202c5f10c01100e23e84f286a313b419bc4750991080623c84c8835311f427641a182c608020bac57504c905ae6148522806724cc0b5899106a203dc00f817508061e1401a803303520d9c2f1844f08a6149c28a81a7011a1e4436486cd00921e9c302860b08921a3c19b84830342284a1a8c1a906ce178c202898d1232253c51e83510a4a022c289878a880b284c0b5899100560c4450081a906aa114c4a7834712f224ca019c16b13220c6401983028353287c0b58991006604ec0978303065e06a2188c45108a60cac18841a1923228f20bac45108a600dc01c87da822f0f7408b416b881605d40b581dd132627da0b5c16b02eb07344ea416b82d6077c4a7416b947e05d41268403080e101402b841d13ca05ac314822b052606820b5c24d004e123430d816b033a24ca20ec05705360686322840a82eb101c4b581df0341048e2468175024506860d0894e8817078451e440783ba27da201c0950126100a202c52f0a5a100e4f2879f144d10061cb80df07310fd65258a530482291a1f7cc290a4d0c4624d831087c3032461e43df851a0bca1edc00d060d0f3e2d585af09010f2e24c857709010f0e00e80488783304401781af01b50dbe0a486b4819b03341b788b706f222ca1d5c05f10190e2e022838a875312e424043a79066077c0e68ab4873f003400b807286372ed40c540df81fe037a0aaca9b04822ae206fc0df187e302c0aa831b0b96118a1c5c4a706250c6e353827f01be30fc28185e10d4e302c0aa844d05c20dd418d883d03f50c6e0c48807010204fc0fe829d0c89037e28186a705c2113460581550636037c28f82fb0d1616fc1c583a1180603fc1cf43a1853e315a1cfc2e1089a05543538c0b08ce0c6c06f851f05f61a2c2df838b070e072c14f844509950d0e2818bd1068607ea1c5c07f00ba0e0a1c3c475099508ce29e8232870720a45e8437d83f607f4040818886eb003c03f818917a10dce2a4854e86e314fc29d85e886d7134c279433f867e026c1b4c07f03f90d0e03f81ca866b198c24d8099008a2f4218dc1af18210c2e24e818885db14d429985e88583164c42542298a5e025c114862b07490ae62d482a8854f15c42b78480852f15cc2ca429586ce149a13ac55f0b29090e5408243151909b62ac859484c72e345d082411679097e26a834281d7128c2f440b98262046a05ac0b9016a0b9c619813f01d62fe2100c1610401094e1418ab6849f094c10b824e84a7094c3b5425b842e1eb2129c2190f31093e48488a6846308c4436821b0e9508c610c88348143028412f422f8a3626aa112c1530ce107de2bb83a883e3111c20041b789b20cea0d2c41d085223e20acc827034a0e0c0ac41a5904a0ddc410418587760f0c5d64177878a0f041dc8b00824714b42ab411f9206078456d81df1205045620a88ca820f17c41f9860304e904060dc825b036903ce0a4845e81df17c42b483f30cfd033e067890d0ee9033e067827904e61d22067c26d0ea903361b782670ef1031e2a5854d0f3902be0a082b9015901c6006801700e1022604480ae818b17cc17640af885e2442044c42f11d610bc04440ad8be61a92055c141057226ec30a80fc813f17942ec85e3018d01de2a680af12f5019602a8053027d010e4db87408023019400885030a0e18740a882f505ee09fc021891f00ee1b7c06b813714ee01d203bc8590311010e00885031356019400885030afa125c04f861d02a2304417a85070a1229442df85831776058c0fa80ab034e032403b804307de0cc41c082ff07362efc338843d03820b52055c5e50bc607d40fb87ce813f140c30e815118220bd428385090bba206c0188c63188e0dcc1ce895d00ee0fd44b2831a80ef20c410d8724806304543bf401180ca17942ec85e30bba19bc38984ff09fa054417b827f030a1f9c60880770022143c0558617015a019433785d90bca178c2ee871300ee004401880ab0c2e054423384fd18220bd427f8691133e03341f980f30192027c62083a90712120400b8be0817f1fbc1038722815713f4294803f89e6302403a403197a60046032871302a2004406480d70bba3054009c031079e0c1a008c0650cde1c4c0a880ab08ce0bdc60887e709fe09fc0c286910022080c10981690e821cf41f988f080230194337871302a202ac2338c1109fa1a442f285d90bc6177407980110c2e0404461401180ca02ac03b871302a20bdc13f82f50cde)))) (q (q (ReplayFast.packedGroup 6 0x7bc3e486250c12007c07b81b50cdd06fe1848035089a114c3d08bef02b70e6c1984001889e114c48c80010675022601a844d08a602240acc395141a2f4c1a789468113022401a8929141a1e14226845108a60cc41848c3500a206640ac893701ee06d2044c787006b06fc01a8453089e022419d813b025e087c0ad8946843f114c227833b005a00ac0ab8987039a27320dfc03508a6113c044833b037e1134228892917a62f1c26184bf141a28445ff808d130e067424b41bf837e251c28f834f141900d601a834b068a0276226845317a60e5c4a4403588a6113c044833b006a178c111832f0a4500d61a5850b02d6147c04e878504da00ac01a819f034e246a01ac7850632178c2ef803500a205c419484a8806b11dc2f385e30bb6177c18484a9043e00d448d802d02ae073449040358f0a00d412184b50d0e17ec016815704ce1e1408b87a1126a262c0e689d084db1e1401a83190bce178c2ed85df122a0ca40d3894d0952251410f8955090a12d434385fb022e25444a5409d82d6147c0af80890bfe0c6409d812f01ae0374054809d0bb6177c00985450901099e4e981cd131d05ae1a58345027625241508bb28113178c228844f08ea11ec23e816b186e0224136834506962524293831113f6287440282670766286a136c16b09aa0224506834f04da251a150c38900e902260b584d709aa147c04489cd0f4213340e68986811305ac28f878508ea11f423d8c37081a113409781350bbe113c229834b04da0e5c1948945129a099c4a583cd075e2554169811b0b0a0222133c44d08a2113c133426d80ea04ec1c48bb284cf0fec1ee8905084e2402121c485090e26720b5c001037e05ac111c223069a0d245064223942e0d14511416b88fa11ec5e3816a837f06fc4a9834b142d06fe1a98349128d000623a844f08a625b45fe833d0012003c18188c9180a0c640df8223069a0d4c4a289551292252c244832f0f0a00044a64223881a254c1a78a23065e018405483d880d71134227806b0fba1f4c20b87e280d71134227841b00d623320c8c2470471057e0af80ff032108865df80d680bf017c26f81c8843f17fc250421d842e1c72100c19f090e008401c808d0d261fa20f8c4d509360cac181800700120c4c18a834106be0f2c1e785e882db06bc0b641bd87a20aba025c02d00e5007e00f804a81d7127c07541b7836e073455641b7964a074454a41a183422ee2001c09b000606dc1b441a984862a820d2c1f50b7d06860ef81e115c906162ec852682cb013420540cd84ce0332079c5f701e5058e2818430804709fc01141618ade09b20a7c057074102be13c80ae80e317c4245406b885a069200bc3c5030900360a3800d00e2081c1028c090d85003600681cf039a0582006c00d02ca058c0388c2d028e081c360400d82ca058c0388c2d002e003403781a10d76053c0b18aa900d61b5a0d0c2b305e1057e0a38205040e1b0a038c14700e206f40d481630806057c5bf407180e206840a382050de9057e0b1815f0352051c0de81e1163d01c60f8816502c60a84076807083e30bc40d4c1a9034205940b182bd058a0ab422d86d48353051c0d082050df905860a3815f02c2058c58f81ef162106862108191891e051a0a7c14f05620afc369414f8de20acc3684147828e06440d0814f043a0e6a0a3c191043e051c15a822106f208743654147840206440a3816102c61a6c35e86cb01fe08643614147840206440b081630d36051c10d86dc828f06440b081630d36051c07f821b0df5051e10f820103220bf4111829305d2088410e86dd035201ec0a3815f02c2058c63381f90bba13dc2ec8133026e1cb4379882d0bee0b64267836f0c86103432d835d06b60c2419983e908121c14383856d018207c217ec191044605940b0816318ce1a6c0fc85d9138a1bda110c1a102c2058c34d8702843f053c0c882010db6087438486c7044603fc37c421d82c2058c34d4201832205840b1869b032206841108201056a1b2c1bc8702840305840c6815f0cf2080444b821f0d96087437d421f843e0bf2110c14f0e12088436342b5829e06440d0837b056a1b1a1bdc14f032206841c6837b0e010ad61bb86c4855b1bf415a86f483531bec15686f68343020c28481a0829f058c0b0819103f204ac34d815f029e01c423183db087606a42df414f829e057c0b1843f03520e7c2df419183221ba410b86be85e3057c0b1822705872a440e88b1e844f07340ef8aa88323054417b86e103221b9413f82890dc61b64113816902ca057c0b08b0f032a297a0c8c16502c611ac2568c2d0542049c17886ef09621b3c37082c308fe057c0b083df0512158436c8b7116aa064453d44b18dc2152c14686ec895b05940b1846b0592057c0b18071080616fa251c2cd0ba1125e395872507e61c9a14bc2a505421374287406380c60a5c25f85270a6e30a2176c51b05d90ea62d685b107510536146814c890713042cb447984d60bda239c0110a4511c60a48279020d11ae163845a88cf0a3c06d445f839a077c557445b81da0a8222cc51f09e105360a682cd05e105560aa8ade88ab0b244da8c22889711dc25c816a852f12fc14b444992ea2d3221bc4370e4d111e0a588f2849709fc17b423b84762bcc11e8ae6847708ec1258b38832f2d440cb8b108873134426985e8886f) (q (ReplayFast.packedGroup 6 0x4603406b8002185a033c00117e5014600085e8806b000409f403380020dc405140018f42000416d80328047115c3be40038426080c3a34001800211340018873089a113c000800311b610342288453004601440538067005e00ac5e0803500121f4c19e80a500e1019e227845100a2029c011844d0002000c46d8453013a2ff407d81e100cd0146011840d0bb601ac2e681bf024225cc028406b88a21034097813500d602a41d88193100a046a054c40d00d600d4011844d089e000400188db0152027604e80ab1286075c0ed8998815703ec0f580668153103403580350046113422780010006236c2298bfd01f6019c0f480a907f627cc4f08113047e259a054c9f113be044c11f8962813b254c49e894b03b20fec1d6406b8046113422780010006236c22987d300d600bc0158bc1014a0024005833d032601c64a383fb129501ae2268003000201ac0df855f11ca008c2278453013a01c44a18bfd0b7d02760018001089a1f4c035802307a2064c3fe80a5013a24f2052c0f903310276497893a80e3113422780010006236c0338169104a03fc226844f0002000c46d802301f607ac3e980e70bb610340df85d1114209e42f980ab047e05641fd89de804717fc0114067930e0fec4c54023889e10342288023037e048401a8051014e02ec1ec40518176045201ac12f026a00ac017811a80471134000800300a204bc011826b006a0bdc450403584d611342ef827704f2209424188e4804711340008003089e236c2ed840d0b9e02741558051027a019c08e8023059a0b2c4508895006a168431f863911d20a6442f81bb0d65008e000844d0006114446b80670182222c22788db0bb610342e7809d00a213ac22988bb0dfe1f4c0388825182205a44c3897d07f609fc143898b114223943cf85f301ee008c0554071827a04ec2ef80ff02c60a0c2aa80cb03020b3c13288c10901019e22680010006113c46d85db081a173c04e82ab00a201c43e98023014a209407f88a10282019a052c18d02d2304403a893c80e311340008003089e236c2ed840d0b9e02741558051059a01c4450409d81ce03a43e982cb112901c603381450f11019e16c844d08a6231c22180350c86049403d8788806b11342ef80c511ca0844412828f0905008e22680670f11000e0548071014a008c04e80010bc604f42278453006a1ed427d87b902ae000c60881ff02d205c44c38359027102960548023013a014409d812f0d5a03fc000840d0bc604f4226844f006a06fc11c87d10f86029427d83b70f720fcc0b181ff0f7e05c41398c5f0c6a19ec33580f306ae17b2054c40d015a01aa011c0a900461034056c12f026a2ecc4cd811a8153008c038c13b071101862f08188804702740288001081a00d403581bf047202943eb802300c21f0c13c815680c3000407f815704f61ed2011c09d047200042068051006a01ac0df80a50fae15a42f883f3089e1f4405487c301fe055c3da816900c201c415582c90f82023c0114071837e00d4000840d0bb6173c386837900e102a605482b702ad02a60a482d904720004206803500d606fc05287d70ad217c41f9844f0fa2178c2218453015a1adc26784ab06ce18fc290861911760ffc50840a58bb6177c2af8bed01c6029416982ab04d61f0c05787c6813b014400085df089e03d40b58415048e00d4035809d113e0aec05488df0abe038c169826b116a02be1f889388153113c1f9856910e2178c13c80af12b212ac14a409d889e000420a80f500d6091c0b5813b025e177c05280ff02ae237c41183f302d2035c030c0bd1796263a028c0010bbe113c3d080a900a203d401a806b037e055c083809d032210540a188dd057e086444f80a501ca237c03084ab03de03ba072c1430bbe113c05288df07e617d433a85a501fa039444982c913e9041e22685df11c6053405288e5020e1e1425780ff1049041e22688e30bbe0afc27c814d014a23942f7845111ae15a422788db020e0a2413f816d104a222c0b4808f13020b2444a412180021134227821f11b6239c20c88cc80a304843d080bb000201440a68223119e086444d42238002113c20788dd0432227a0a6c44d11c6086445040518f42000420685db089a113c0a688db0176233420c805111cd05363d08001081a176c22780bb043e014625182cd029a01442b185ce843f087c211840f11c1087e46984131195048600087d504321f0c10a80ff0f69041e09782f6814b0a34071402380461efa038c44f00021f440c881bf00d6110c2a3855f02ae1f5c1f9856908e21f0c0f78071020e02941fe8121130507be0978478837f0004226844f037e239c46d841f0fa506fe0b587d908261f420ccc1e712dd05ae20a842b11c105661678157047e278414d81d913a1055e000844d089e1ef208ac0f712e2255c120895e81ef09244f4823f133902761bb87d5082a2372035c001089e01ac04e8425022902763e8840f0f99014623d84f0806b0004226844f08a6231446384150f95000604e8051000200d4226845108a60c444fc80f7065e28345088457126e258c0098a0f07ba23b41b6890681ef02740008035089a114c0ac409d868a0d2c04e8051065e05aa044c02d02ad0146000808906960d143c28035037e01443c38949005a2f4c18c87851256066401b81710bc604f40ff8157139e) (ReplayFast.packedGroup 6 0x30ec09380050b0e02444d7850f00ae07145e78067052e002c12c8106800b027402382f5024e001400685190122135c0e380a90902126405684f28123011c61d801500ea0152023c0150122011c2c340918122011e0238bd281230274002801500aa04bc0488712813b02c40238005002a00642c38111039e079459689970139044600a8587008e001400c897f16a6074c58f809d935e143c23a84dd013a131a058c04717a6005402fc80f00a9011e0028015013e011c3108586808f001402384bf0022027c00a805f0c42015202fc2f5024e135c09780b100d1011e0028047013d001600a80050b0e006408881cf03ca2cb44d78125002a00142c38111039e079402f8b2c82230054002858700322d4c0e98b1f135e0444092c523024903b60c580c101da243a092c50f08ea015c0e2866f036a09f40c5800711122f3a088c015000a161c5a981d3163e017e4d78523041101665a383551689015616181cf03c62a2a002c00517a6001400a8055039e078c0318a8a80ab005454881d100c62c7a022cb4906461122002cc39000a073c00a80190e2606d4022877b005a2ecc039800f0e362c9c5958171009a12942f080a30b8209d402f8b2e808b1c4c00a8005039e078c02281b50412146c0068a8b070a135c02e81c7015213cc24084a5015901163898209000a078c0e78015036a05c402680450ef62974592808d005a2ecc02c807300ea04a45918055068a2ca422081110bc2019408080c0808b2a2c1c284d7001e017402281c6800b0014310800500321c4c0da802d176601cc007871b002a2d345a8897f094a178405185c104ea2d5402fc5850e89001661c80151522074458f84d7038e0e1402e805b0012017c5a3812514c6021c094834b169e0ca418382db07922d145a68ae9000a2d2a094c767040a1cda092c713002a074458f805f003200345a4808b024a06d425383050f262102092c01516922d1c5a2836106aa1da41028738812314641c284d700d201740534015812200545e9409183ba077c0f08ad1002a089c031c6730709011e210866e802b006402380630c42077c0f081dd044e2b441c284d7002a01740e380b1186219bc145827d00220242058c00d097614640374063808e1084031409185c2041c22a406380c6011c31081df03ba2b3c526866f03ba089c0f081df15a2135c0e38385001e0084243819f0632142c28d80911546124c01b8623096a081c3494091830e129405685e080c7011c18c81e103ba0064031827d012206d418280b10ef629e45d28ba904022e8a058c1cd03ba12cc5be8a7104022de2048c0470032018c13e831903be07745648acf036a293418282011589018e02386210632077c0f081dd001a089c5688ac9159e0e14007866f149a0bd429382010252004428084ff158a018c18b40478e2602443898047036a0824058877b135e148a058c2090a161c4c0c68319039a07745be8a71090e008409280b116f1049603a871304a60c12023c1dd03be2b3c52680210e2606d4243818d063208242858047158a02c60968694808f077411381e103be2b441c2805d09ae071c02382090a3602a400684a70901011e023809f8e2602462618208808f0c640238713036a07340ee8019041214a43bd84b316fa29c41008b79060a0a14058404783be07840ee822715a20e1426b800f00ba071c3898209036a011604f852680531464053401985e602440148047024a06e40d88045025e161c53180d900322f1c5a44019863a00645a24045825e07840ef8ad114f20bcc09780d9008a2f1c5d24045863a2e8c00cc02d008a0062097c49d001a0e1426b800f00ba071c24088c10b5a0a92084cac7158a0d545644047824a06e426180468033143c02b847500320712048c12f00522c7c0e88a9117a604bc0148b1f03a22a44092810909860242097c029044e2f4c0848029024a130c0488226821306e409240d98212085c10287348053049406c8029098206e2078c0a3031500a609280d903c6073c0ee8029151603c408ec4c317a503c608e82eb05e6083c0e781dd00522cac2c58b2681b3078c0e781dd00522a2c048c209182e01d2014c02909ae071c1c2805d01220034092804701e2004406c80a70b5206cc054810381461202078c00d09820a9c2cd409f801a176461489a3013d036641e8028814f003425e806f81521202023c2f3041100a601481248033003400c818b01e208b414b402985e6011c02b81c50a1e11d40f281dd132e047400681b1014e00a40378bbf01da04340208bf88053001c01480d90315029e023805703ca07744cb82eb025204ac0538af1048a040a092c2f30e25047608e81dd039e07940f18b1d16821dec547412192ea0eaa08ecb3b039a07840ef8b7717361dec55e41158b8a02ba013c48d004e248a083c0ab04690416440887f06ee21da07ec3cf081103ee17183a900a103e617080ae81ef10d4126823f172503d623782a28083010401e803481e715d445f40eb84de1fec3aa82730ffd000600080ea81df00040f840e980020bb2073c00104650216000808481cb000421c40e38002111a05ac0010169032e000838280cb000403240c580020dc2060c001063502f600083a2815f000422240ad800205fa055c0010a7902a60008c2e814f000408240a580021a62051c001094102760008c0280e3))) (q (q (ReplayFast.packedGroup 6 0x96c11884f50b8a171c034831903da051c17384d703e6120401480ab080e19f44c4406980be0e9c112854d049d017e070837f073a06da02ccb2b03a22a72027c04f0b16162447d8b6c80ab117c54c81d1164d013e04a81df157e161456140498eb2086c443403b84361dc2006c1b9001a00ec14587428077003400a81b50022203c01d81fc801b00540da817b02fa000402484f50b96171c006868301c207b40a382e700e207f41d2812b08c6056a006c1ed028e0b9c26b81f5001901260da817b02f207b40a382e70002004427a85c50b96171c0288567101e03840fe83a7026604ac03f80490592039c19f8409009e0bec1cd404f836e11943af804f00aa22f4045808d07e9015600082ab043617bc28686130eb61d8c04787a4809f0414027887511062eac43c404f8436184c3a840498256096c118854d049e10bc05b822080771d0c04181f3073200ea022c165182500ee00081b712ee0dfa01cc087035100de01b80390f36086c47e40398072086c3fa887c8073031c3a7403786e600dc3d8821b122500de2a68373110a086c3ab402983da051c17380d101a602d401a829d059d008e14e805d0c89007e40781fa803b07fc09581370c3d00064b98000803300bc06d400d815a13ba002c171009a02ac13080e5090100060028bd300010016002800100160032009c013042e084c40c881d07e6205a009c3d5092e084418f400d800200140068075005a01cc2368011187629fc183861d0ab6269a000c0190b0e015426b801308b2004c00081e30032161c00282e7001a2a5400f8a47003a008c18e8a93066a03bc1b14023802600642c3801d000a140c00081e3152a291c046801f00aa135c173800d004600dc24084bd093a00a201bc40b015608ec3a64023952a0b6c54c846100462a6a00fc0190002078c2c3801300aa135c00282e7001a0cac5498a9909e2140c26184bb0902102c06280ab15422a5c54683dd0772025c11e80b304521994128862d06ea08ac1498644803b006402f8586802700040f18019153a291c00983270891004e00680050032161c02a800103c62a7400e8a470026135c117830309e60024322801f009d00a612a8046803f00342d48bef05ce07cc0518433026202a2009c1a703c6135c17381ed06320ca42788a931532142c2488039002612d42428aa1178a00845408a891092007a009c0390d0e1a342fd8609022e007c54b80131501007600c8055000a161c26b8102800300642c3805509ae000422c801d00320164531401d8002006400e8b11000a3144548858703da00a428f8089065a298c5a28037010e06541e18173092900a60008005003a314400c858700aa135c5a4803b014e140c5e88343026609540148046807700642c3800100aa135c002801d09e200342818bd1068612ec099806e8003001400e8c510032161c02a84d705ce2d4401d8319008a298c1908b45045e13cc0ff80690b52000404c4045807600640228b508077006400e8b11032e00146288a910b0e015426b803b00920224281804f84aa06d4023404989ae2a446288b11032e00ec5a48c43014d00ee0f6810306522d1424a803b0c4a18242c08a62803b006402a8587000a003400e83190092013c531851f00b300645a483250891013e26b80b08093007400c8b5100922d141908a628093006400e831900aa00140fa81f30b0e135c173800d094e19f4279843300f2101a00ec01900aa161c26b810708b20064531858700aa135c083800d093a120400281f505ce0074084838b0cfa30641e585ad00d6024200ec01916922a4400e808700aa00145a283650072044402486050bf61924071846901362d1c02c804f068e0b7a071cb4501c60c32088c019168a00e417c8a91003a021c2c3805509ae003424e8481000a07d41738215015603145988b4b0136057404b8b4700b2013c1a3838f0cba17e2084c32b020f006402a800503ea07cc548858709ae0b9c0068b5114c6069c043801d020613cc278850b00422d542428931168a0ca425383390cfa101c2194103988613c2071c09b00b102263a18c0b073900660f081dd039a00645bf81df01122b42053c74318160dfa023c1070422084c3b24021820613ca00cc0190112001402385030032135c0ef81dd001a00841a18bd118a22a8c0e081330256063c17a80e30a3e029c05484810932126c2d9825f02121c8410b881481c707740ef80211546063c002804703da2b3c24380e3149a0c9c09040e38a16188c5264021800a011c281801909ae077c0ee82e7001a038c24e8481081602ac0628ad311722b2c27985b508ba173c5268021033a048c1df82db1505038e0ee81df159e067c00280470a06006426b82e7001a04442da8c4302062b4c092817d186e01e405580c50b9e22e456582db004a038c5414125808e001428181df03ba0b9c0068a4d024a0c641908ac50cfa129c19c8407186d04960ee81df149a003400282e70032135c0238103033e049438e821718722042092c02103ba077c569819f065204842988ac4820703a42e08102822320f400c4107843a2042058c0b109dd038e1df812281630b9c0fa849d098e02b61538070813b2efc071409189de0ce42038480808f203c00cc1dd044e001400581dd044e001400ac04b135611b2005c50308da012a002c019002a027402382e105ea) (ReplayFast.packedGroup 6 0x25cc0da8171009a06e4016815f0042002400080310b8e1714275800d014612040c5800f070a0e9c0b080550e8a1614027c059039a077c5584031837206d40af800900020b442f0883d09e600a423d80f51016095c2a9402d8012000401581b5037205c4026802d0b8a003401880a3021e042c060402d805606d40b8804d0012008400082d705a2043c085802d17a600ac0da8171009a013c1c885e101da0404042404f82e201343bd818501ea0284032804a80831c6410b830e80730fe43f54031921e0024000802b036a06e40b8804d0062171400680f0806306d416b85e10062062a010c0090cde00844b981b8804300243378289004100c613e81b8805b001c3f08040801b0034000402180120822006c5c5001705c4026825d050a0044028400980720384010800b001210046214009804200e40708009006201bc0048039001a002c00085c5005a104403b400b80420024027800b008d0036010803901c2002403e85030016011c06f83970a4d002e0048c1100721a6c07080210716002c03581df03a20164006832114b901f6010803901c2002401884f500df01bc0fd81f90a0e0264608807c80df00e40048c1100dd022e0b48059034e291c0e88a5c805b00e417380010b8a171c079801103f607f4028812b04ba0bda010c02d17ee0082016c04f187e00e402786b3026e04ac010869b0a06060c0f681470002011416882d7016a043412b802c808b140c0f6814705ce13ac2e2807900a100f621b821104261dc2010c039001200040108897002207ec0fe803d011e148c022808a811f000400480390042225c00881fd182201fc09b815100c216fc046c20b01ad0186000808d008b171403b4021801200e40f6814705ce187434d86b3007a062423a8477094a01141f782d3004230fa022c001001200e430e86b30d3600f40c48c11094a11dc173808f0b7e011400480390c3a1a6c359803d00c1023e01c800900021874359807f026e04ac105829101a901de17381fb03fa00f403b408d8b7226c41be408b80c2148a022c5c5014900e604581510496022c01c88970022148c0a88009011e01146048c1100120fac2be86a90a96000401b81a101760f4c05c4045801230440458039112e00442918009011e15f40a880010b0602445dd85850342172461280010b062eec2c281a10b8629440d38009011a0b9c02283f707020f5c098839b017a3142048c897002205440f6814705ce000401b82d503820a7414f80bd03fe04dc04080b701ad023e00080570416053c045889700220b9c03a82c705ca11d423d83e10afe0142046c5290b06294408f81a70a2a0234394408b809e00e461f404f8012187201cc0090002135c41e85c5009e0b24322800f0072203a027c001107a171426b80090c3a022c0048001107a171430e8c1103da051c26b82e70a06014403c807b0522066c04380eb18860d9c2e385cb05360b2c0278437105e01b61128300809f01d4036821712b2013c1ea408b8c8a003c01c406d90261ecc036842902a9021e3ff82170e2901ee28181ed028e0b9c1538050807307b40a382e70a0600e41a1407781460622022c727043620da01cc051014601e40c4400981fe0022006ca9303a22c82004c045001a002434d86b3007a01fc09b812b03da051c0008039059d01ae49381cd00b223fc52340698116023452381cd1491011600680090d3605f435981330a0607b40a382e7008a0ae461f80ab186d011600680090d361acc01e807f026e04ac0f6814700020b5c01ccbf901ad00b61b580f48053134c012c5ad0901006e21a80f713422da2004c9730011005e14f82d0801303fc00481b503e605ec0be817103720034000801b187e135c04a8029002e0c0200dc00d107a30fa004c0ff036a07cc0bd817d02e206e40068001012e00a4004801705ae0b4417f8068802f140c0f6814705ce30fc0228c370b96023a004c001036a07cc0bd81b902f2003404b80290a060244135817d02e206340f6814705ce006c6218367072230fc022833f0046171461b85cb015603142038409186a002c18380090c8a0b2c0168017042e01ac0128167076a0ef4043853103522aec11f8a86802f1e541dd83ed002e05dc20b8b06805b00b410b803900d701ac435403981ee00e40b3406b90c2218c3aa87bb10ce21a416e807b080900b600082ab005a1adc3a8870f0f5601dc3cb402d8e161dac3ba80770e95006e00081b503e605ec0dc800d012e00a4281809104d6063415582d705a215940a5829b053a01a400d883d005a14a42c1806b14a2068408d8bbb06ce0ca429883c5081a0ef4432836f10f5025e0be85030a82135c27980958a0607b40a382e7015902461c98526811f03141ec4089826e04ac06e400d92e60032024c27104f2012200fc011003d01e62bd8579090100360dc8289001900de2b28037034101ce58181e115d900360dc828f04b606d400680730b7e07cc0d2858302f605f40b881b9000200a403c814b177602e42c283d3034101e62df858303da051c00082cf03862eec2c281a102ca1202039c1b9051e245c0f68147000200442368075022600b4110403b8f52086401d406f863203841c5807c80d7247454081e715e1017e02f8bd9184901a60f6814703e6070404e400d83720a240dc828f037206d40bd817d001a0c64000801117a6)) (q (ReplayFast.packedGroup 6 0xa430e866f05ee04ac0fe85dd1362171c2cc400981fe00240018007001600340d6828f003d003600480030016001c0008005001a1314007805f035600bc31e81f8801f002400180150015003600480050d62000c00380010022096c00e81fd00fe18f4105823100922612004c00312590016005880f00070034002800701fe2fdc00c800f105e001c25d800d0012002c28f800501fe30440db8069112e0b8428c86910fce000c20583a70a9a015401681f7092e080c021400f8016001c00280ff112e0b8401840038fce1a4400680090016057c0008c371826000c1d3400d8016001c002800105c2004c007802305de032c02d800d0c89004e3508004801f002c0008005181a0036164883c800b002c003851902be0004006800f002e130c25f84bb0036004c359869b026604dc040830b008a001413285d703a9006e28c80250522034c0c18045016a0b5a009c00700160034173851902be005c25d84d70902102c0558001097e130c007802f105e006c1ba83a1080e004c01d804d04c5006e03c85bc802f2fbc007c00d0016001c28c815f0002005c26184bb00361acc34d813301020c2c022800f0c79006e003800d002e002c173851902be12ec26b8481018a02ac2618c11081612fc417832b07ca004c00d4017801a0b9c00580070a32057c0008021002e1acc34d813701021274615830b000a00f40ba4021800e0104006401b803600ea00bc4d70042171400b402185ce01ec02e400d800e1c4c260809f0012002c28f83c100c601543ef800c801f008416840098002002c003802700560b8428c800f097e12ec0a882f70012082c068806480130544170868b02be04c406b8c4101fa04dc0198bb300ea0f646048008805b02fc10982030e75003e007802705c2002c0038001112e00b2015c4d5007d009e00580070002003c389851908da082c06d802500b1003e08e800680170004003800b001e187444b8337004e00e42df80570022054433782e702be00ac0238025006a016c04081cb016e0b2401b40478016003c350861c8057001c005800f0c3a225c0088151005619ba01cc0070016003c30e8897002219bc000846d04160544015c0db01ae009609b8bc903fd002e015889700221494003832f0016003c01580070002009c01c85bf02a20bdc44b80df05c20e1c02b80cb0106012a001c54b00061fe2005c039004e00ac44b80110a4a001c000800f05c205445fb85bf001603e4028832f070e10744778057004900e6003802b112e00445e385248057003c0af800700021c4c1738503007200ac01ec4b90b2201c407d82d08057001c01c84bf005500ee043821304221d2a01cc039004e001c0078bbb007a20bc009800102be1c4c01d85bf008e140c1738be3065a013c2eb8c46809f014412e8290808f03245e8812b00fe020406b8bf90522013c167403d804e00e45dd85bf0076003c029871305ce001c0008387008e015c1fc803d02a6032c03f83a100bb02bc26540398076003c3898503000e0004236820b00722f2402cc91701ad00e6281846d041600e202bc05d0f1d01360758213019d00ee0138001000e003c389803b1072014c5dd804d0b120684615882f0026036c52881a3037a183c075405387ce0f52026c00f0e2602245e8403b8a060132013c00f18210066359869b01020c2a007c007001e13145f78466801f014c007803b01fe096c0a980110032057c0038001004e06bc0d681ff046204dc03f808101ae02dc127854d08c60b040d0403b802200640078007004e06bc0d681ff025604dc03f808100a60a2412d803b001e057c5dd80d707ee02dc1274053803200440038027035a07fc03f813702560234000404f83860a6c03c8268804f03fc013804f1072003c12d8019036205e40248230809f00040088019009b11b410580da804f004400c8007003b06ac00e4019801e0824144800f0412001c00c81b102a20b845fb816f004d003e007800709862fbc020404b872e033408f404181b606b401ccbeb17a1003e00384c30072003c21e83008073001c26180ff0002003c03682d680572fbc06d400f801e25cc00384c3098203fc0068bba801f03fc00088d9001e00ac00384c10e8a130c06c80390081003e00088d9000e1304008820d000208dc14d829300ae082c0158745098603640c6804107f201d408c82cb0012003a014c61d05c200a41a84031805a0002014c11509910086014802104b20aa2016c38709960454279400f8036003a013c49d01810096344857e80430b8c02880670049003e039800f175e2d9c5c8802701262022007c1e1166a2da45b180930a5e0f1c329822a801b03643a283f90081002e26e802c8013102c2b0400792e60084006815f001200c422585230bb213f400389c1036a06e4005818a800f001c00781c9107500c60108473001b008402584eb0012000400687130592071c6088c0900ea1f9c04585c50b8e172c170815f00620a9c17d80510a02146c0db8069018500c600487130002304416481c700621a42025c00d00121c4c44b80210012003438980110a4e0b84000804b01d2304a025c009001a1c4c3508009001a1c4c008869105c2000460882ef107a13cc01884d309aa039434580751766012c5f3811307b2014c03283e3006500c602783a70b0a0152006c0ff001900b614f81c6801b) (ReplayFast.packedGroup 1 0x4003800b00060024337861d00520014006828113560182006c0050012000c00080070016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17252 : (runProg 6 (evenMask 217) (s17252,get4 s17252 0) p17252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s17252 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5232 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,Z6588,Z1181,Z1181⟩,Z2304,Z3324⟩,⟨⟨(R u79 Z343 79),(R Z5578 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,Z6884,Z1427,Z1427⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3765⟩,⟨⟨Z695,Z5853,Z695,Z695⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),Z7159,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114)⟩,(R u127 Z2840 127),Z4634⟩,⟨⟨Z952,Z6192,Z952,Z952⟩,⟨Z2043,Z7443,Z2043,Z2043⟩,Z3071,(R (R Z4868 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5277 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1201 24),Z6644,(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2359,Z3495⟩,⟨⟨(R u65 Z446 65),(R Z5721 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z6916,Z1494,Z1494⟩,(R u113 Z2633 113),Z3861⟩,⟨⟨(R u15 Z729 15),(R Z5972 u68 68),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1828,Z7193,Z1828,Z1828⟩,(R Z2906 u128 128),(R Z4776 u72 72)⟩,⟨⟨Z986,Z6242,Z986,Z986⟩,⟨Z2084,(R Z7681 u108 108),Z2084,Z2084⟩,(R u63 Z3140 63),(R Z4890 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5424 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1297,Z6704,Z1297,Z1297⟩,Z2393,Z3616⟩,⟨⟨(R u15 Z531 15),Z5783,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1518 22),Z6980,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2691,(R Z4002 u72 72)⟩,⟨⟨(R u15 Z761 15),Z6044,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7236,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u113 Z2956 113),(R Z4809 u72 72)⟩,⟨⟨Z1063,Z6282,Z1063,Z1063⟩,Z2148,Z3208,(R Z5129 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5510 u90 90),Z247,Z247⟩,⟨Z1382,(R Z6752 u68 68),Z1382,Z1382⟩,(R (R Z2501 u108 108) u128 128),Z3699⟩,⟨⟨(R u15 Z619 15),(R Z5810 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7034,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2753,(R Z4314 u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6136,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2025,Z7276,Z2025,Z2025⟩,(R (R Z3013 u90 90) u114 114),(R Z4838 u72 72)⟩,⟨⟨(R u24 (R u22 Z1089 22) 24),Z6428,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,Z2214,(R u127 Z3259 127),Z5179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z6598,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,Z2345,Z3357⟩,⟨⟨Z366,Z5606,Z366,Z366⟩,⟨(R u76 Z1437 76),Z6901,(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u49 Z2546 49),Z3794⟩,⟨⟨Z704,Z5858,Z704,Z704⟩,⟨Z1765,Z7171,Z1765,Z1765⟩,(R u127 Z2852 127),Z4710⟩,⟨⟨Z967,Z6210,Z967,Z967⟩,⟨Z2048,Z7486,Z2048,Z2048⟩,Z3087,(R (R Z4872 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5288,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1259,Z6664,Z1259,Z1259⟩,Z2363,Z3553⟩,⟨⟨Z459,Z5740,Z459,Z459⟩,⟨Z1499,Z6935,Z1499,Z1499⟩,Z2645,Z3868⟩,⟨⟨(R u79 Z743 79),(R Z6000 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 Z1845 98),Z7198,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R Z2911 u88 88) u128 128),(R Z4781 u72 72)⟩,⟨⟨Z998,Z6250,Z998,Z998⟩,⟨Z2112,Z7730,Z2112,Z2112⟩,(R u127 Z3154 127),(R Z4898 u72 72)⟩⟩,⟨⟨⟨Z164,Z5444,Z164,Z164⟩,⟨Z1306,(R Z6716 u68 68),Z1306,Z1306⟩,(R u63 (R u15 Z2420 15) 63),Z3642⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5796 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1530,Z6985,Z1530,Z1530⟩,(R Z2695 u114 114),(R Z4037 u72 72)⟩,⟨⟨(R u15 Z768 15),Z6076,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,Z7241,Z1932,Z1932⟩,Z2977,(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R Z1072 u86 86),Z6292,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u98 Z2167 98),Z3222,Z5155⟩⟩,⟨⟨⟨Z262,(R Z5537 u90 90),Z262,Z262⟩,⟨Z1393,(R Z6761 u68 68),Z1393,Z1393⟩,(R u49 Z2514 49),Z3719⟩,⟨⟨(R u15 Z634 15),(R Z5814 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z7042,Z1606,Z1606⟩,(R u22 Z2773 22),Z4326⟩,⟨⟨(R u22 Z875 22),(R Z6152 u108 108),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z2031,(R Z7286 u108 108),Z2031,Z2031⟩,(R u63 Z3024 63),(R Z4851 u72 72)⟩,⟨⟨(R u22 Z1094 22),Z6448,(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R Z2240 u108 108),(R (R u127 Z3263 127) u128 128),Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z6612 u108 108),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,Z2350,Z3420⟩,⟨⟨Z406,Z5660,Z406,Z406⟩,⟨(R Z1442 u90 90),Z6906,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u49 Z2597 49),Z3823⟩,⟨⟨Z712,Z5871,Z712,Z712⟩,⟨(R Z1812 u97 97),Z7177,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u24 Z2872 24),(R Z4765 u72 72)⟩,⟨⟨Z973,Z6220,Z973,Z973⟩,⟨Z2062,(R Z7625 u108 108),Z2062,Z2062⟩,Z3106,(R Z4880 u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5300,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1282 u90 90),(R Z6676 u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2375,Z3572⟩,⟨⟨(R Z481 u12 12),Z5751,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u22 Z1505 22),Z6943,(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2667,Z3880⟩,⟨⟨(R u79 Z747 79),(R (R Z6012 u68 68) u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1869 u68 68) u108 108),Z7216,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u49 Z2932 49),(R Z4800 u72 72)⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z6264,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,(R Z2133 u97 97),(R u127 Z3165 127),(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5457,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z6729 u68 68),Z1341,Z1341⟩,(R u127 (R u79 Z2446 79) 127),Z3651⟩,⟨⟨(R u76 Z594 76),(R Z5800 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6990,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u113 Z2727 113),(R Z4134 u90 90)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6092,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1940,Z7245,Z1940,Z1940⟩,Z2986,(R (R Z4822 u72 72) u90 90)⟩,⟨⟨(R u24 (R u22 Z1079 22) 24),Z6328,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,Z2172,(R Z3227 u128 128),(R Z5160 u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5554 u90 90) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1398,(R Z6782 u68 68),Z1398,Z1398⟩,(R u49 Z2522 49),Z3756⟩,⟨⟨(R u79 Z656 79),Z5832,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),Z7051,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R (R Z2802 u86 86) u102 102) u114 114),(R Z4374 u90 90)⟩,⟨⟨Z917,Z6168,Z917,Z917⟩,⟨Z2035,Z7352,Z2035,Z2035⟩,(R u127 Z3049 127),(R Z4855 u72 72)⟩,⟨⟨Z1155,Z6504,Z1155,Z1155⟩,Z2247,(R u63 Z3270 63),Z5216⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5264,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z6628,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,Z2354,Z3465⟩,⟨⟨(R u65 Z434 65),Z5714,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z6912 u108 108),Z1471,Z1471⟩,(R u113 Z2622 113),Z3847⟩,⟨⟨Z717,(R Z5962 u68 68),Z717,Z717⟩,⟨Z1818,Z7186,Z1818,Z1818⟩,Z2886,(R Z4772 u72 72)⟩,⟨⟨Z980,Z6228,Z980,Z980⟩,⟨(R (R Z2079 u72 72) u102 102),Z7634,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,(R (R Z3120 u108 108) u128 128),(R Z4886 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5310,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1293,(R Z6688 u108 108),Z1293,Z1293⟩,Z2384,Z3589⟩,⟨⟨(R u76 Z496 76),(R Z5758 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1512,Z6967,Z1512,Z1512⟩,Z2678,Z3885⟩,⟨⟨(R u79 Z752 79),(R Z6028 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,Z7226,Z1894,Z1894⟩,(R u113 Z2947 113),(R Z4805 u72 72)⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R Z6274 u108 108),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,Z2139,Z3196,(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5461,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,(R Z6747 u68 68),Z1371,Z1371⟩,Z2475,Z3684⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5805 u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7019,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2738 113),Z4194⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6106,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z7263,Z1989,Z1989⟩,Z2992,(R Z4827 u72 72)⟩,⟨⟨(R u22 Z1083 22),Z6348,(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R Z2185 u108 108),(R u127 Z3254 127),(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z5563 u90 90),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1407,(R Z6837 u68 68),Z1407,Z1407⟩,(R u113 Z2533 113),Z3761⟩,⟨⟨Z689,Z5843,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7102 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2814 63),Z4538⟩,⟨⟨Z948,Z6182,Z948,Z948⟩,⟨Z2039,Z7435,Z2039,Z2039⟩,(R u127 Z3057 127),(R (R Z4859 u72 72) u102 102)⟩,⟨⟨(R Z1176 u88 88),Z6572,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2259,Z3317,Z5221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5233 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z6590,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,Z2319,Z3327⟩,⟨⟨(R u79 Z346 79),(R Z5581 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1428 76),Z6890,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u49 Z2542 49),Z3767⟩,⟨⟨Z697,Z5855,Z697,Z697⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R Z7165 u108 108),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114)⟩,(R u127 Z2841 127),Z4638⟩,⟨⟨Z960,Z6198,Z960,Z960⟩,⟨Z2044,Z7459,Z2044,Z2044⟩,Z3082,(R (R Z4869 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5280 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1202 24),Z6648,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2360,Z3498⟩,⟨⟨(R u65 Z447 65),(R Z5722 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,Z6921,Z1495,Z1495⟩,(R u113 Z2634 113),Z3863⟩,⟨⟨(R u15 Z731 15),(R Z5978 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1835,Z7194,Z1835,Z1835⟩,(R (R Z2907 u88 88) u128 128),(R Z4777 u72 72)⟩,⟨⟨(R u24 Z987 24),Z6244,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2095,Z7703,Z2095,Z2095⟩,(R u127 Z3151 127),(R Z4891 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5430 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,Z6706,Z1298,Z1298⟩,Z2401,Z3618⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5784,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,Z6981,Z1519,Z1519⟩,Z2692,(R Z4006 u72 72)⟩,⟨⟨(R u15 Z762 15),Z6052,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u97 97),Z7237,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2958 113),(R Z4810 u72 72)⟩,⟨⟨Z1064,Z6286,Z1064,Z1064⟩,Z2149,Z3210,(R Z5139 u102 102)⟩⟩,⟨⟨⟨Z249,(R Z5534 u90 90),Z249,Z249⟩,⟨Z1389,(R Z6753 u68 68),Z1389,Z1389⟩,(R (R Z2503 u108 108) u128 128),Z3704⟩,⟨⟨(R u15 Z620 15),(R Z5811 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7035,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2755,Z4318⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6140,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2027,(R Z7283 u108 108),Z2027,Z2027⟩,(R (R Z3015 u90 90) u114 114),(R Z4845 u72 72)⟩,⟨⟨(R u24 (R u22 Z1090 22) 24),(R Z6430 u108 108),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,Z2231,(R u127 Z3260 127),Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5251,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1187 24),Z6600,(R u24 Z1187 24),(R u24 Z1187 24)⟩,Z2347,Z3359⟩,⟨⟨(R u24 Z369 24),(R Z5621 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1438,Z6902,Z1438,Z1438⟩,(R u49 Z2548 49),Z3797⟩,⟨⟨Z705,Z5864,Z705,Z705⟩,⟨Z1770,Z7172,Z1770,Z1770⟩,Z2859,(R Z4757 u72 72)⟩,⟨⟨Z969,Z6212,Z969,Z969⟩,⟨Z2049,Z7488,Z2049,Z2049⟩,Z3091,(R (R Z4873 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5289,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1260,Z6668,Z1260,Z1260⟩,Z2364,Z3560⟩,⟨⟨Z465,Z5744,Z465,Z465⟩,⟨Z1500,Z6937,Z1500,Z1500⟩,Z2647,Z3874⟩,⟨⟨(R u79 Z744 79),(R Z6004 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u98 Z1847 98),Z7199,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2912,(R Z4782 u72 72)⟩,⟨⟨Z1000,Z6252,Z1000,Z1000⟩,⟨Z2115,Z7799,Z2115,Z2115⟩,(R u127 Z3162 127),(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5454,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1307,(R Z6718 u68 68),Z1307,Z1307⟩,(R u63 (R u15 Z2421 15) 63),Z3644⟩,⟨⟨(R u79 Z555 79),(R Z5797 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,Z6986,Z1536,Z1536⟩,(R Z2697 u114 114),(R Z4038 u72 72)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6080,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1933,Z7242,Z1933,Z1933⟩,Z2978,(R (R Z4815 u72 72) u90 90)⟩,⟨⟨(R Z1074 u86 86),Z6316,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2169,Z3223,(R Z5157 u102 102)⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z5538 u90 90),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1394,(R Z6762 u68 68),Z1394,Z1394⟩,(R u49 Z2515 49),Z3722⟩,⟨⟨(R u79 Z646 79),(R Z5816 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u24 Z1617 24),Z7044,(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2781,Z4327⟩,⟨⟨Z888,Z6156,Z888,Z888⟩,⟨Z2032,Z7290,Z2032,Z2032⟩,(R u63 Z3025 63),(R Z4852 u72 72)⟩,⟨⟨(R u22 Z1095 22),Z6460,(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2241,(R u63 Z3265 63),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5259 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z6616,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,Z2351,Z3452⟩,⟨⟨(R u1 Z414 1),(R Z5675 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6908,Z1447,Z1447⟩,(R u49 Z2598 49),Z3828⟩,⟨⟨Z714,Z5872,Z714,Z714⟩,⟨(R Z1814 u97 97),Z7181,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u24 Z2875 24),(R Z4769 u72 72)⟩,⟨⟨Z974,Z6222,Z974,Z974⟩,⟨Z2073,(R Z7626 u108 108),Z2073,Z2073⟩,Z3112,(R Z4881 u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5301,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1283 u90 90),(R Z6678 u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2377,Z3575⟩,⟨⟨(R Z483 u12 12),(R Z5753 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u22 Z1508 22),Z6944,(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2668,Z3881⟩,⟨⟨(R u79 Z748 79),(R Z6016 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z7218,Z1871,Z1871⟩,(R u113 Z2940 113),(R Z4802 u72 72)⟩,⟨⟨(R Z1018 u88 88),Z6266,(R Z1018 u88 88),(R Z1018 u88 88)⟩,(R Z2135 u97 97),(R u127 Z3166 127),Z5062⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5458,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z6730 u68 68),Z1364,Z1364⟩,(R u127 (R u79 Z2447 79) 127),Z3661⟩,⟨⟨(R u76 Z603 76),(R Z5801 u102 102),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1549 u90 90),Z6991,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u113 Z2731 113),Z4142⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6096,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1944,Z7246,Z1944,Z1944⟩,Z2987,(R (R Z4823 u72 72) u90 90)⟩,⟨⟨(R u24 (R u22 Z1080 22) 24),(R Z6332 u108 108),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,(R u98 Z2179 98),(R u63 Z3237 63),(R Z5161 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z5555 u90 90) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1401,(R Z6791 u68 68),Z1401,Z1401⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R u79 Z660 79),Z5833,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1654 u88 88) u128 128),Z7052,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R (R (R Z2804 u86 86) u102 102) u114 114),Z4458⟩,⟨⟨Z939,Z6170,Z939,Z939⟩,⟨Z2036,Z7380,Z2036,Z2036⟩,(R u127 Z3050 127),(R Z4856 u72 72)⟩,⟨⟨Z1167,Z6512,Z1167,Z1167⟩,Z2248,(R u63 Z3271 63),Z5218⟩⟩⟩,⟨⟨⟨⟨Z35,Z5265,Z35,Z35⟩,⟨(R u24 (R u22 Z1198 22) 24),Z6632,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,Z2355,Z3488⟩,⟨⟨(R u65 Z437 65),(R Z5718 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,Z6913,Z1478,Z1478⟩,(R u113 Z2623 113),Z3854⟩,⟨⟨Z719,(R Z5964 u68 68),Z719,Z719⟩,⟨Z1824,Z7189,Z1824,Z1824⟩,Z2888,(R Z4773 u72 72)⟩,⟨⟨(R u24 Z981 24),Z6230,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z7641,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,(R (R Z3122 u108 108) u128 128),(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5311,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,Z6692,Z1294,Z1294⟩,Z2386,Z3591⟩,⟨⟨(R u76 Z498 76),Z5764,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u22 Z1514 22),Z6970,(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2679,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z753 79),Z6032,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7227,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u113 Z2952 113),(R Z4806 u72 72)⟩,⟨⟨Z1023,(R Z6276 u108 108),Z1023,Z1023⟩,Z2140,Z3200,(R Z5104 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5462,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,(R Z6748 u68 68),Z1375,Z1375⟩,Z2477,Z3686⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5807 u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7020,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2739 113),Z4238⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6108,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,Z7264,Z2001,Z2001⟩,Z2994,(R Z4834 u72 72)⟩,⟨⟨(R u22 Z1086 22),Z6414,(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2189,(R u127 Z3255 127),Z5173⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5568 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1409,(R Z6838 u68 68),Z1409,Z1409⟩,(R u113 Z2534 113),Z3762⟩,⟨⟨Z691,Z5845,Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2826 63),Z4542⟩,⟨⟨Z949,Z6184,Z949,Z949⟩,⟨Z2040,Z7437,Z2040,Z2040⟩,(R u127 Z3062 127),(R Z4860 u72 72)⟩,⟨⟨(R Z1177 u88 88),Z6576,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2300,Z3318,(R Z5222 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z6592,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,Z2342,Z3351⟩,⟨⟨(R Z349 u72 72),(R Z5585 u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1429,Z6899,Z1429,Z1429⟩,(R u49 Z2543 49),Z3774⟩,⟨⟨Z702,Z5856,Z702,Z702⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R Z7166 u108 108),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,(R u127 Z2847 127),Z4682⟩,⟨⟨Z965,Z6200,Z965,Z965⟩,⟨Z2045,(R Z7469 u108 108),Z2045,Z2045⟩,Z3085,(R (R Z4870 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5281 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z6656 u108 108),Z1235,Z1235⟩,Z2361,Z3505⟩,⟨⟨(R u65 Z450 65),Z5729,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z6933,Z1496,Z1496⟩,(R u113 Z2635 113),Z3864⟩,⟨⟨(R u15 Z741 15),(R Z5988 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1836,Z7195,Z1836,Z1836⟩,(R (R Z2909 u88 88) u128 128),(R Z4778 u72 72)⟩,⟨⟨(R u24 Z988 24),Z6246,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2107,Z7716,Z2107,Z2107⟩,(R u127 Z3152 127),(R Z4894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1300,(R Z6713 u68 68),Z1300,Z1300⟩,(R u63 (R u15 Z2411 15) 63),Z3619⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5791 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u22 Z1520 22),Z6983,(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2693,(R Z4018 u72 72)⟩,⟨⟨(R u15 Z766 15),Z6068,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1926,Z7239,Z1926,Z1926⟩,Z2961,(R Z4811 u72 72)⟩,⟨⟨(R Z1070 u86 86),Z6288,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2152,Z3212,Z5145⟩⟩,⟨⟨⟨Z256,(R Z5535 u90 90),Z256,Z256⟩,⟨Z1390,(R Z6757 u68 68),Z1390,Z1390⟩,(R Z2504 u128 128),Z3706⟩,⟨⟨(R u15 Z621 15),(R Z5812 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7036,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2767,Z4322⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6144,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2028,(R Z7284 u108 108),Z2028,Z2028⟩,(R (R Z3017 u90 90) u114 114),(R Z4849 u72 72)⟩,⟨⟨(R u24 (R u22 Z1091 22) 24),Z6436,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,(R Z2237 u108 108),(R u127 Z3261 127),Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5254,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1190 24),Z6604,(R u24 Z1190 24),(R u24 Z1190 24)⟩,Z2348,Z3395⟩,⟨⟨(R u24 Z372 24),Z5641,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u76 Z1439 76),Z6904,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u49 Z2550 49),Z3799⟩,⟨⟨Z708,Z5868,Z708,Z708⟩,⟨Z1788,Z7173,Z1788,Z1788⟩,(R u24 Z2869 24),(R (R Z4759 u72 72) u102 102)⟩,⟨⟨Z970,(R Z6214 u108 108),Z970,Z970⟩,⟨Z2050,(R Z7573 u108 108),Z2050,Z2050⟩,Z3094,(R (R Z4874 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5295,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1273,Z6670,Z1273,Z1273⟩,Z2366,Z3561⟩,⟨⟨Z476,Z5747,Z476,Z476⟩,⟨(R u22 Z1502 22),Z6939,(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2664,Z3875⟩,⟨⟨(R u79 Z745 79),(R Z6008 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1850,Z7200,Z1850,Z1850⟩,(R u49 Z2920 49),(R Z4783 u72 72)⟩,⟨⟨Z1005,Z6258,Z1005,Z1005⟩,⟨(R Z2130 u97 97),Z7839,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3163 127),(R Z4901 u72 72)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5455 u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1308,(R Z6720 u68 68),Z1308,Z1308⟩,(R u127 (R u79 Z2437 79) 127),Z3647⟩,⟨⟨(R u79 Z556 79),(R Z5798 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1542,(R Z6987 u108 108),Z1542,Z1542⟩,(R u49 Z2707 49),(R Z4039 u72 72)⟩,⟨⟨(R u79 Z787 79),(R Z6084 u108 108),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1938,(R Z7243 u108 108),Z1938,Z1938⟩,Z2981,(R (R Z4816 u72 72) u90 90)⟩,⟨⟨(R u24 (R u22 Z1077 22) 24),Z6320,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,(R u98 Z2170 98),(R Z3224 u128 128),(R Z5158 u102 102)⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z5539 u90 90),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1395,(R Z6763 u68 68),Z1395,Z1395⟩,(R u49 Z2516 49),Z3724⟩,⟨⟨(R u79 Z647 79),Z5824,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z7048 u108 108),Z1629,Z1629⟩,(R (R Z2800 u102 102) u114 114),Z4362⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6160,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2033,Z7291,Z2033,Z2033⟩,(R u63 Z3037 63),(R Z4853 u72 72)⟩,⟨⟨Z1129,(R Z6476 u108 108),Z1129,Z1129⟩,Z2243,(R u63 Z3266 63),Z5212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z6620,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,Z2352,Z3456⟩,⟨⟨(R u1 Z415 1),(R Z5676 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1468,Z6910,Z1468,Z1468⟩,(R u49 Z2610 49),Z3830⟩,⟨⟨Z715,(R Z5956 u68 68),Z715,Z715⟩,⟨(R Z1815 u97 97),(R Z7183 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u24 Z2878 24),(R (R Z4770 u72 72) u90 90)⟩,⟨⟨(R u24 Z976 24),Z6224,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2077 u102 102),Z7631,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R (R Z3118 u108 108) u128 128),(R Z4883 u72 72)⟩⟩,⟨⟨⟨Z88,Z5305,Z88,Z88⟩,⟨(R Z1285 u90 90),(R Z6680 u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2378,Z3578⟩,⟨⟨(R u76 Z486 76),(R Z5756 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u22 Z1509 22),Z6945,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2670,Z3882⟩,⟨⟨(R u79 Z750 79),(R Z6018 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z7222 u108 108),Z1873,Z1873⟩,(R u113 Z2943 113),(R Z4803 u72 72)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z6270,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,Z2136,Z3177,(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5459,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,(R Z6731 u68 68),Z1366,Z1366⟩,Z2454,Z3682⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5802 u102 102),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7011 u108 108),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u113 Z2732 113),Z4146⟩,⟨⟨(R u79 Z794 79),Z6100,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1978,Z7247,Z1978,Z1978⟩,Z2989,(R (R Z4824 u72 72) u90 90)⟩,⟨⟨(R u22 Z1081 22),Z6336,(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u98 Z2180 98),(R u63 Z3247 63),(R Z5162 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z5556 u90 90) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1403,(R Z6817 u68 68),Z1403,Z1403⟩,(R u113 Z2530 113),Z3759⟩,⟨⟨Z671,Z5835,Z671,Z671⟩,⟨(R (R Z1656 u88 88) u128 128),Z7080,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R (R (R Z2805 u86 86) u102 102) u114 114),Z4470⟩,⟨⟨Z940,Z6172,Z940,Z940⟩,⟨Z2037,Z7421,Z2037,Z2037⟩,(R u127 Z3051 127),(R Z4857 u72 72)⟩,⟨⟨Z1168,(R Z6516 u108 108),Z1168,Z1168⟩,Z2250,(R u63 Z3272 63),Z5219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5266,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1199 24),(R Z6636 u108 108),(R u24 Z1199 24),(R u24 Z1199 24)⟩,Z2357,Z3489⟩,⟨⟨(R u65 Z440 65),(R Z5719 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,Z6914,Z1481,Z1481⟩,(R u113 Z2624 113),Z3858⟩,⟨⟨(R u15 Z727 15),(R Z5966 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1825,Z7190,Z1825,Z1825⟩,Z2891,(R Z4774 u72 72)⟩,⟨⟨(R u24 Z982 24),Z6232,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2081 u72 72),Z7642,(R Z2081 u72 72),(R Z2081 u72 72)⟩,(R u63 Z3127 63),(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5418 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1295,Z6696,Z1295,Z1295⟩,Z2387,Z3613⟩,⟨⟨(R u76 Z500 76),Z5772,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u22 Z1515 22),Z6971,(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2680,(R Z3982 u72 72)⟩,⟨⟨(R u79 Z755 79),Z6036,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7233 u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u113 Z2953 113),(R Z4807 u72 72)⟩,⟨⟨(R u22 Z1025 22),Z6278,(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2142,Z3201,(R (R Z5106 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5463,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,(R Z6749 u68 68),Z1376,Z1376⟩,Z2478,Z3691⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5808 u102 102),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7029 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2744 113),Z4242⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6112,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2002,(R Z7273 u108 108),Z2002,Z2002⟩,Z2997,(R Z4835 u72 72)⟩,⟨⟨(R u24 (R u22 Z1087 22) 24),Z6416,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,Z2191,(R u127 Z3257 127),Z5174⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5569 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1425,(R Z6866 u68 68),Z1425,Z1425⟩,(R u113 Z2536 113),Z3763⟩,⟨⟨Z692,Z5850,Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7105,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2834 127),Z4550⟩,⟨⟨Z950,Z6188,Z950,Z950⟩,⟨Z2041,Z7441,Z2041,Z2041⟩,(R u127 Z3063 127),(R Z4864 u72 72)⟩,⟨⟨(R Z1179 u88 88),(R Z6582 u108 108),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2301,Z3320,(R Z5223 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5245,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z6596,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,Z2344,Z3352⟩,⟨⟨(R u24 Z365 24),Z5605,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u76 Z1430 76),Z6900,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u49 Z2545 49),Z3793⟩,⟨⟨Z703,Z5857,Z703,Z703⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z7169,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,(R u127 Z2850 127),Z4698⟩,⟨⟨Z966,Z6204,Z966,Z966⟩,⟨Z2047,(R Z7481 u108 108),Z2047,Z2047⟩,Z3086,(R (R Z4871 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5282 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,Z6660,Z1236,Z1236⟩,Z2362,Z3538⟩,⟨⟨(R u65 Z452 65),Z5735,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,Z6934,Z1497,Z1497⟩,(R u113 Z2636 113),Z3866⟩,⟨⟨(R u79 Z742 79),(R Z5996 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1838,(R Z7197 u108 108),Z1838,Z1838⟩,(R (R Z2910 u88 88) u128 128),(R Z4780 u72 72)⟩,⟨⟨(R u24 Z989 24),Z6248,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2110,Z7717,Z2110,Z2110⟩,(R u127 Z3153 127),(R Z4895 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5443,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1303,(R Z6714 u68 68),Z1303,Z1303⟩,(R u63 (R u15 Z2417 15) 63),Z3620⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5792 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,Z6984,Z1529,Z1529⟩,(R Z2694 u114 114),(R Z4034 u72 72)⟩,⟨⟨(R u15 Z767 15),Z6072,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1928,Z7240,Z1928,Z1928⟩,Z2965,(R Z4812 u72 72)⟩,⟨⟨(R Z1071 u86 86),Z6290,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2155,Z3221,(R Z5148 u102 102)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z5536 u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1392,(R (R Z6759 u68 68) u108 108),Z1392,Z1392⟩,(R (R Z2505 u108 108) u128 128),Z3716⟩,⟨⟨(R u15 Z622 15),(R Z5813 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7040,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u22 Z2769 22),Z4325⟩,⟨⟨Z864,Z6148,Z864,Z864⟩,⟨Z2030,(R Z7285 u108 108),Z2030,Z2030⟩,Z3018,(R (R Z4850 u72 72) u102 102)⟩,⟨⟨(R u24 (R u22 Z1092 22) 24),Z6438,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,(R Z2238 u108 108),(R u127 Z3262 127),(R Z5208 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5257,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1191 24),Z6608,(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2349,Z3417⟩,⟨⟨Z375,Z5653,Z375,Z375⟩,⟨(R u76 Z1440 76),Z6905,(R u76 Z1440 76),(R u76 Z1440 76)⟩,Z2594,Z3800⟩,⟨⟨Z711,Z5869,Z711,Z711⟩,⟨Z1789,Z7175,Z1789,Z1789⟩,Z2871,(R Z4764 u72 72)⟩,⟨⟨(R u24 Z971 24),(R Z6216 u108 108),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2053,Z7604,Z2053,Z2053⟩,Z3096,(R Z4879 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5297,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,Z6672,Z1274,Z1274⟩,Z2368,Z3566⟩,⟨⟨Z478,Z5750,Z478,Z478⟩,⟨Z1504,(R Z6941 u108 108),Z1504,Z1504⟩,Z2665,Z3878⟩,⟨⟨(R u79 Z746 79),(R (R Z6010 u68 68) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u98 Z1856 98),Z7201,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u49 Z2921 49),(R (R Z4799 u72 72) u90 90)⟩,⟨⟨Z1011,Z6260,Z1011,Z1011⟩,⟨(R Z2131 u97 97),(R Z7848 u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3164 127),(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5456,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1314,(R (R Z6726 u68 68) u108 108),Z1314,Z1314⟩,(R u127 (R u79 Z2443 79) 127),Z3649⟩,⟨⟨(R u79 Z557 79),(R Z5799 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6989,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u49 Z2719 49),Z4130⟩,⟨⟨(R u79 Z788 79),Z6088,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1939,Z7244,Z1939,Z1939⟩,Z2984,(R (R Z4819 u72 72) u90 90)⟩,⟨⟨(R u24 (R u22 Z1078 22) 24),Z6324,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,(R u98 Z2171 98),(R Z3226 u128 128),(R Z5159 u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R Z5540 u90 90),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1396,(R Z6777 u68 68),Z1396,Z1396⟩,(R u49 Z2517 49),Z3739⟩,⟨⟨(R u79 Z648 79),Z5826,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1644,Z7050,Z1644,Z1644⟩,(R (R Z2801 u86 86) u114 114),Z4366⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z6164,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z2034,Z7292,Z2034,Z2034⟩,(R u127 Z3045 127),(R Z4854 u72 72)⟩,⟨⟨(R u24 Z1130 24),Z6492,(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2245,(R u63 Z3269 63),Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5262,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z6624,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,Z2353,Z3460⟩,⟨⟨(R u1 Z426 1),Z5696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z6911,Z1470,Z1470⟩,(R u113 Z2621 113),Z3842⟩,⟨⟨Z716,(R Z5960 u68 68),Z716,Z716⟩,⟨(R Z1817 u97 97),Z7185,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2880,(R Z4771 u72 72)⟩,⟨⟨(R u24 Z977 24),Z6226,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z7632,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,(R Z3119 u128 128),(R Z4885 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5307,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1290,(R Z6686 u108 108),Z1290,Z1290⟩,Z2381,Z3579⟩,⟨⟨(R u76 Z489 76),(R Z5757 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u22 Z1511 22),Z6960,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2671,Z3883⟩,⟨⟨(R u79 Z751 79),(R Z6026 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z7224,Z1886,Z1886⟩,(R u113 Z2946 113),(R (R Z4804 u72 72) u102 102)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z6272,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,Z2137,Z3194,Z5091⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5460,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z6735 u68 68),Z1369,Z1369⟩,Z2465,Z3683⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5803 u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7017 u108 108),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u113 Z2733 113),(R Z4154 u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6104,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1983,(R Z7260 u108 108),Z1983,Z1983⟩,Z2990,(R (R Z4825 u72 72) u90 90)⟩,⟨⟨(R u22 Z1082 22),Z6344,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u98 Z2182 98),(R u127 Z3253 127),(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R Z5561 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1405,(R Z6826 u68 68),Z1405,Z1405⟩,(R u113 Z2531 113),Z3760⟩,⟨⟨Z686,Z5838,Z686,Z686⟩,⟨(R (R Z1657 u88 88) u128 128),Z7098,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,Z2806,Z4502⟩,⟨⟨Z941,Z6176,Z941,Z941⟩,⟨Z2038,Z7423,Z2038,Z2038⟩,(R u127 Z3056 127),(R Z4858 u72 72)⟩,⟨⟨Z1171,Z6520,Z1171,Z1171⟩,Z2254,(R u63 Z3274 63),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1200 24),Z6640,(R u24 Z1200 24),(R u24 Z1200 24)⟩,Z2358,Z3493⟩,⟨⟨(R u65 Z441 65),(R Z5720 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,Z6915,Z1482,Z1482⟩,(R u113 Z2632 113),Z3860⟩,⟨⟨(R u15 Z728 15),(R Z5968 u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1827,Z7191,Z1827,Z1827⟩,Z2897,(R (R Z4775 u72 72) u102 102)⟩,⟨⟨(R u24 Z983 24),Z6236,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2083,Z7659,Z2083,Z2083⟩,(R u63 Z3128 63),(R Z4889 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5420 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,Z6700,Z1296,Z1296⟩,Z2390,Z3614⟩,⟨⟨(R Z510 u90 90),Z5781,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u22 Z1517 22),Z6979,(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2690,(R Z3990 u72 72)⟩,⟨⟨(R u79 Z757 79),Z6040,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7235,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u113 Z2955 113),(R Z4808 u72 72)⟩,⟨⟨(R u22 Z1027 22),Z6280,(R u22 Z1027 22),(R u22 Z1027 22)⟩,Z2146,Z3203,(R Z5118 u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5477 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R Z6751 u68 68),Z1381,Z1381⟩,Z2479,Z3697⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5809 u102 102),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7033,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2745 113),Z4247⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6120,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2015,Z7275,Z2015,Z2015⟩,Z3003,(R Z4836 u72 72)⟩,⟨⟨(R u24 (R u22 Z1088 22) 24),Z6420,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,Z2212,(R u127 Z3258 127),Z5178⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5577 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1426 76),(R Z6881 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u113 Z2538 113),Z3764⟩,⟨⟨Z694,Z5851,Z694,Z694⟩,⟨(R u98 Z1753 98),Z7144,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u127 Z2837 127),(R Z4606 u102 102)⟩,⟨⟨Z951,Z6190,Z951,Z951⟩,⟨Z2042,Z7442,Z2042,Z2042⟩,Z3068,(R Z4865 u72 72)⟩,⟨⟨(R Z1180 u88 88),(R Z6584 u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2303,Z3321,(R Z5224 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17252 ok17252)
