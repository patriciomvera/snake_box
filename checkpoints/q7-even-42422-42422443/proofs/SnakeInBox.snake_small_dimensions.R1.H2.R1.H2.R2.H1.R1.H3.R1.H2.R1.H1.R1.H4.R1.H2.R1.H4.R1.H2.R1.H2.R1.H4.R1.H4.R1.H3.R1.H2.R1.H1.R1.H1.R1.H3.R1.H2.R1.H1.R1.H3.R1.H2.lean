import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 129756331606096) (lf 57349)) (node (lf 100617059360903) (lf 116553870311440) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 122608163454984) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 1062926485121237000) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3195235) (lf 8707773031077955321912) (lf 11476787339)) (node (lf 1433647) (lf 1008901985317273640) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1062930883168428052) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014928) (lf 107761535320076) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645553156114) (lf 123156242333724) (lf 1062977062656868440) (lf 10182981059645553156114)) (node (lf 9076653869361651826838) (lf 8855301941074556616748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 860290894866645042) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 8560090972305744085012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6936696433977169445004) (lf 117660831105100) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 1008922877246472250) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1004418178912763974) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 8707800044979138199594) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1204363) (lf 3227973) (lf 134156257230956) (lf 1204363)) (node (lf 7046897705) (lf 1008898685977034780) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140427) (lf 127550328922120) (lf 51132727140427) (lf 51132727140427)) (node (lf 9224444023324234301610) (lf 12616957960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 3441009) (lf 882808887232200764) (lf 95118293049477)) (node (lf 63225878437907) (lf 7822257249148155150376) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605361361107) (lf 1062940778773078054) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 7674674273965792755724) (lf 16577880243) (lf 16577880243))) (node (node (lf 1499287) (lf 123158389915688) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 1117015864433901612) (lf 12416639145) (lf 12416639145)) (node (lf 104575551798932480008470554) (lf 1062972119552196658) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056435) (lf 936830092528189460) (lf 2056435) (lf 2056435))) (node (node (lf 1319063) (lf 123159530987604) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 981901273039798348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 122609103208522) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 103366441533496) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3408207) (lf 891810588660383794) (lf 565253)) (node (lf 102816082665643) (lf 8855274910680699322396) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458639373) (lf 882782499154460684) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 936849882931986440) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706439) (lf 3219847) (lf 8707773037675025088580) (lf 13892706439)) (node (lf 3557187605) (lf 9150512894450206359592) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045651) (lf 12819251250) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662549) (lf 8707773006888699510796) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946378259) (lf 123156980588590) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 123157785034804) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567303803656044572) (lf 1004418178241675324) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 140754267570412) (lf 127554489745446) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 4362346525) (lf 954848888546885648) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 1008926177123582030) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 115455097012306) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 12617187388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 891803995751956615) (lf 3490135) (lf 1098976173398655026) (lf 891803995751956615)) (node (lf 3020251149) (lf 6420241649148895789096) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717199) (lf 765693306889125908) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 129749620555784) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 10939367440) (lf 111056849141834) (lf 10134659219)) (node (lf 30239992635415) (lf 864785690750517292) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 14966980688) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 103364025614356) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069845) (lf 123158390030390) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977645) (lf 131956428636212) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 1004417079266902084) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 103365502009386) (lf 2105535) (lf 2105535))) (node (node (lf 1315106070263562244) (lf 123156845395984) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 14430036103) (lf 1117015867520909402) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404841) (lf 129749620613212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 115462009143366) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3178813) (lf 127557442535506) (lf 155655)) (node (lf 8486322024707362447522) (lf 954876376337989648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233316286277107722) (lf 108858027065352) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960523) (lf 81369766199304) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 3211625) (lf 8707800052675719594040) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 92364077432872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 12819152934) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 115458116829196) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537312403) (lf 107213658423336) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 963864884029259820) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 882803389875388466) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 846758099712180244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 846763051944411276) (lf 131952334995532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564859) (lf 1008919579114192960) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 108858027245638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 101167015591986) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3162439) (lf 828760194145517618) (lf 1597587)) (node (lf 128105521160359) (lf 7084324429206577840156) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 134153237331976) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 13959299080) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 94568470126730) (lf 3539313) (lf 945859281747066940) (lf 94568470126730)) (node (lf 102816619585683) (lf 8043645199630836695080) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 14966669354) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 1116985074618228776) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 7822284274044454305838) (lf 136902151184553) (lf 136902151184553)) (node (lf 1126021967331868874) (lf 101161445818424) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315739) (lf 81370035191828) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 123159665205334) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 981902372551442508) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1062960575552520266) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 114361557975096) (lf 3227913) (lf 3227913)))) (node (node (node (lf 107762072780933) (lf 3211601) (lf 909824987438334002) (lf 107762072780933)) (node (lf 129205167038635) (lf 927827290380402716) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827885064449117683724) (lf 1004413776973873164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 1044938474622779400) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361882121) (lf 3408255) (lf 945863680062013508) (lf 44531361882121)) (node (lf 33538930286613) (lf 1008923975550156840) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158293) (lf 14966816828) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 9002956940865608237068) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107389979) (lf 105564055535668) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 123158187737140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 105015977672764) (lf 778319) (lf 778319)) (node (lf 137455329968316) (lf 8560118003799113007142) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 15100813469) (lf 92362466721808) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 9150666037728258162766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 1062964968028889170) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 134153036005436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 8560136028093227171896) (lf 9740061023700435124228)) (node (lf 4094009357) (lf 7084324435803647606824) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297806) (lf 1004406080929234964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242088) (lf 81373255860236) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 119857706909712) (lf 8707908148962381332554) (lf 12013723795)) (node (lf 101717107957927) (lf 123156845461548) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112082825364) (lf 778328) (lf 117112082825364) (lf 117112082825364)) (node (lf 2039929) (lf 114359142055956) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 102265520750650) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658617006051033448476) (lf 9150449851752004452406) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 13060808272824844976194) (lf 107758515617860) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056383) (lf 114360618450986) (lf 2056383) (lf 2056383))) (node (node (lf 56628540153895) (lf 100059182432272) (lf 56628540153895) (lf 56628540153895)) (node (lf 15637995717) (lf 134155384815679) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 1062977062656868447) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 129755660517446) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 15570108504) (lf 1138821)) (node (lf 1384489) (lf 123159530078224) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 122609640030216) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 846767993437601800) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3178861) (lf 9002956965054864048184) (lf 15944059559941)) (node (lf 131403384938639) (lf 123156577026088) (lf 131403384938639) (lf 131403384938639)) (node (lf 63227757748243) (lf 882796792805621798) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679251) (lf 129751768203276) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295474325) (lf 92369916100648) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136297) (lf 1116987273641558060) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248486510676) (lf 936846585403932722) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812360888) (lf 7453367392674450538516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 963883580894396494) (lf 270351) (lf 270351)) (node (lf 11806208975238779568160) (lf 1080987068757049408) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 1062958370959122502) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 111062620389426) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 7674692309255023198258) (lf 1409359877)) (node (lf 127555698237606) (lf 1008901984511967260) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928551710733) (lf 1004393985764278284) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 15570108424) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140973579) (lf 3309941) (lf 1044938474623008828) (lf 1140973579)) (node (lf 837769598262853778) (lf 927833887450169384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 936842187357421610) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528305913909) (lf 882782498684698636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416458901) (lf 864785697394393132) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 1008926174976098350) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 882810542942093372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 97867675353126) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 1117012562409111628) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 945870277333106768) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 127555697705016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 936846585202606130) (lf 2617319431)) (node (lf 129205167022219) (lf 7896134290838605381660) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 1004418175020449804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 1062957271447273480) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512712200) (lf 89620666875920) (lf 1098986069003272260) (lf 10035389081661512712200)) (node (lf 64325255864341) (lf 1080987067146436648) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 13289119814) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 1062926485121892364) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 15033720884) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 15033008180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1044938474623066172) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9002893904764476096550) (lf 1007735) (lf 1007735))) (node (node (lf 1368227) (lf 123156576927760) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 1117015867118256212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642281) (lf 6376095832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 115461874925636) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1138699) (lf 3178845) (lf 7674728341350577111096) (lf 1138699)) (node (lf 130304812884139) (lf 1008900885805629480) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434573) (lf 1004413777510744084) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132188991568) (lf 8560036924712169029644) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161436819) (lf 136350381572112) (lf 1062963868517236816) (lf 14161436819)) (node (lf 135802102669479) (lf 9150404810258172526636) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154714382484) (lf 1826908) (lf 134154714382484) (lf 134154714382484)) (node (lf 66528306077785) (lf 127553281785876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280076) (lf 927847087293972544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 1008923976489680950) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 1062957271447494724) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 127554758180906) (lf 1958111) (lf 1958111))) (node (node (lf 10847144907794660253702) (lf 15032811536) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13960265924) (lf 122606686879752) (lf 13960265924) (lf 13960265924)) (node (lf 136904835899561) (lf 666609712007053320) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408175) (lf 13556744266) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 15838576732) (lf 1138823)) (node (lf 31338833174537) (lf 131956428636176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 12818546696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 1098969576328445960) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 3309933) (lf 8707908139066776682552) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 1008906383363850280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 1004418176765280294) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 801717705391882252) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 954855490918711336) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 1008922876306948140) (lf 66524816023593) (lf 66524816023593)) (node (lf 189124053770324) (lf 105015306584114) (lf 189124053770324) (lf 189124053770324)) (node (lf 1153058410180968632) (lf 8707745989688981749780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 188431) (lf 123159128334414) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 981897974504865868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 893029) (lf 936859779543466058) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 11946131506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106501) (lf 3244363) (lf 7305793456577180106802) (lf 106501)) (node (lf 32438747504683) (lf 123155771719708) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625501773) (lf 14966423564) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726061) (lf 97862440861704) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301985295) (lf 3449251) (lf 9003056046445689634876) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1080956277062467624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369477) (lf 1062954526829281322) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724904574675183108148) (lf 8707754992490189996044) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12349259924) (lf 981879287706239020) (lf 12349259924) (lf 12349259924)) (node (lf 94905178124558541550665754) (lf 954863182198259764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 891816086688284732) (lf 51132995575837) (lf 51132995575837)) (node (lf 17248985325) (lf 108862791794726) (lf 17248985325) (lf 17248985325))) (node (node (lf 1826959) (lf 756690501989793808) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 1008922878588649550) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1062963868517261392) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 108864268189756) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 1044932977064869938) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 8855392004271011168284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858267791) (lf 1044912086343999500) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 1062960569982205960) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 10939170832) (lf 9003074065242245660740) (lf 5570207763)) (node (lf 7852171285) (lf 7084333445201925619756) (lf 7852171285) (lf 7852171285)) (node (lf 51132995510293) (lf 14966931530) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 91269397528596) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 123159530078260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564843680) (lf 1004411581708681284) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105595) (lf 1044926379995136038) (lf 2105595) (lf 2105595))) (node (node (lf 3020234757) (lf 864785690750451728) (lf 3020234757) (lf 3020234757)) (node (lf 14430101703) (lf 1080987070233444438) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044840) (lf 129749620613208) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178789) (lf 129755526299716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597722763) (lf 3342685) (lf 8707746009480191049784) (lf 9597722763)) (node (lf 129754989961386) (lf 7084333443002902364200) (lf 129754989961386) (lf 129754989961386)) (node (lf 1513271052884099148) (lf 122605479329812) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 141303419347177) (lf 765688908372852748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29139004465157) (lf 864780749122306076) (lf 1098993765584699474) (lf 29139004465157)) (node (lf 135801968320663) (lf 1008908582655574060) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 15839256684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 6936777493816350752788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521223348365) (lf 1080969474624847936) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559197) (lf 1008911882130030650) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 909835982755938374) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 7674692304856976687146) (lf 8658034801) (lf 8658034801))) (node (node (lf 127005338443943) (lf 105558217064464) (lf 127005338443943) (lf 127005338443943)) (node (lf 15570960580) (lf 778248) (lf 15570960580) (lf 15570960580)) (node (lf 16175145129) (lf 882782497342062600) (lf 16175145129) (lf 16175145129)) (node (lf 3227955) (lf 115462680232016) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 134154378182736) (lf 90117)) (node (lf 127005875364007) (lf 15033008144) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 107758515421192) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 9932275720) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 3309923) (lf 7748569360841078079544) (lf 13624270987)) (node (lf 25841409253391) (lf 819747494782468136) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079633) (lf 1062972117538930708) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837160) (lf 108861046964236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981059645083369476) (lf 123158389817372) (lf 1099008059235991640) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 846774592856358962) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 9002812830075578630164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 720662262378037388) (lf 119859854393420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 1008923976758116410) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 108864469663814) (lf 1990851) (lf 1990851)) (node (lf 2105569) (lf 9002956957358282653738) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3260741) (lf 6936804531906789441586) (lf 1335435)) (node (lf 7046766601) (lf 9150341751067296202780) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162635) (lf 129755190755336) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 13153894408) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 3457393) (lf 9002893916859104002108) (lf 774704907278172292)) (node (lf 11289668611578937106450) (lf 1008908582387138600) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 120410819158163) (lf 1062972118746890278) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 828739303424589836) (lf 16846315731) (lf 16846315731))) (node (node (lf 1761431) (lf 1080956280485314600) (lf 1761431) (lf 1761431)) (node (lf 136901614297257) (lf 954858784151732270) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 1098983324385181746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056427) (lf 9002947938064399990804) (lf 2056427) (lf 2056427))) (node (node (lf 1319055) (lf 1080980471888609364) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 123159530078284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443580645) (lf 111057050501194) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 107764488110136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 891810588928819250) (lf 10000375941)) (node (lf 96218878664843) (lf 7822284264148849655836) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928551661581) (lf 1004410478438940684) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152620) (lf 101161244229640) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892968591) (lf 3416479) (lf 9002920942854914785348) (lf 13892968591)) (node (lf 7852171315) (lf 1008922876038512680) (lf 7852171315) (lf 7852171315)) (node (lf 51132995624981) (lf 12819300408) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 9002920912068589207564) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 123156979802158) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 1080966172666970164) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 105015977639996) (lf 1826911) (lf 1826911)) (node (lf 1153058959936815292) (lf 129753513033766) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 4362346513) (lf 123155771523088) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 9150566958536455831630) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 122609640112210) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 12617220156) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541129293831) (lf 3178841) (lf 9003056040948131495986) (lf 22541129293831)) (node (lf 7315234859) (lf 774711498374479912) (lf 7315234859) (lf 7315234859)) (node (lf 131405532684431) (lf 12819005460) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 127550328897544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 13086851088) (lf 1062960569982320714) (lf 10403094675)) (node (lf 65424633258023) (lf 94563100688428) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 14094426194) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 107762072190996) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 1080963977066709046) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 136354475212852) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 107763548586026) (lf 2056439) (lf 2056439))) (node (node (lf 1315106070263595012) (lf 1116987273641295888) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 127008023109831) (lf 1117024664016584816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 129757338239068) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 13288276038) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 129756465823826) (lf 155659)) (node (lf 8486285992611741450374) (lf 963883575726948368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 122608834625544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 1062930883167813640) (lf 8255266891) (lf 8255266891))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 9002947957855609290808) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 927833887449972776) (lf 96218744414351) (lf 96218744414351)) (node (lf 63227757764691) (lf 14966636582) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011597586640) (lf 9395961868) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14295408787) (lf 819747502097350696) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136309) (lf 981879282807177260) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553853078) (lf 891817741525762098) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 846758099980615700) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 846764701413179532) (lf 131954482479180) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564855) (lf 1008922877649125440) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 122608834805830) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 103366038880306) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 8707691962986127622194) (lf 7158066364012550996100)) (node (lf 12349415590) (lf 774704902915325980) (lf 12349415590) (lf 12349415590)) (node (lf 42336231399437) (lf 134155384815624) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 14093533192) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774704907278172292) (lf 3178869) (lf 945859282015502396) (lf 774704907278172292)) (node (lf 133603213631667) (lf 1008911880922071080) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 860285396771553322) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 7674692288364302270476) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 94568939159596) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 1008911881324724270) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 101161445851192) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846315707) (lf 1098959680724205588) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 1117010366271782998) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 123159664312396) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 115461069619256) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3244369) (lf 8707773027779420438578) (lf 1105927)) (node (lf 129204227498123) (lf 954848888547278876) (lf 129204227498123) (lf 129204227498123)) (node (lf 1695823) (lf 936825694683004940) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 909834881834975240) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 9002956971651933814852) (lf 10035389073414974177288)) (node (lf 64325524332597) (lf 9150548923247225389096) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133264076869) (lf 13154902084) (lf 51133264076869) (lf 51133264076869)) (node (lf 1117027414004498644) (lf 76971988680716) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361555) (lf 10939367476) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1080969471201902644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 103360469106748) (lf 1843423) (lf 1843423)) (node (lf 140753864851644) (lf 7231970444888118886438) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1581217) (lf 864783491727163408) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 1008923978502946900) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1062972121699680338) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 108864805060676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292462395396) (lf 3293529) (lf 9002857885863061717048) (lf 1188972292462395396)) (node (lf 7315365933) (lf 774711499985092648) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125265038) (lf 882786897200971796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 7674512144379207122956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 15033720848) (lf 9003074068540780544074) (lf 14161207443)) (node (lf 101717107957911) (lf 7084369473998944649260) (lf 101717107957911) (lf 101717107957911)) (node (lf 134154714497172) (lf 1826904) (lf 134154714497172) (lf 134154714497172)) (node (lf 66528440393817) (lf 115458653700116) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85835946946058649289785356) (lf 123157785894970) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 123157516746806) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892581) (lf 122608700588100) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 115460130095146) (lf 2023663) (lf 2023663))) (node (node (lf 30239724199943) (lf 105557411659792) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638077639) (lf 76972189384712) (lf 15638077639) (lf 15638077639)) (node (lf 16175145189) (lf 1099005865245966440) (lf 16175145189) (lf 16175145189)) (node (lf 3244331) (lf 134153707094086) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 15838576728) (lf 1204357)) (node (lf 3825541159) (lf 981902372551442448) (lf 3825541159) (lf 3825541159)) (node (lf 129207314768011) (lf 12818513928) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726091) (lf 936839987327189000) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 3195245) (lf 1098979471933505592) (lf 24740957921293)) (node (lf 855780147877691534) (lf 1080956277062271016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222141603906) (lf 1004410480183771174) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408773) (lf 92364077555752) (lf 14295408773) (lf 14295408773)) (node (lf 35737953542185) (lf 1008919577772015660) (lf 35737953542185) (lf 35737953542185)) (node (lf 189121973370964) (lf 945860937054306354) (lf 189121973370964) (lf 189121973370964)) (node (lf 1153058410315284664) (lf 7748515297854340235284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778273) (lf 963883583041880142) (lf 778273) (lf 778273)) (node (lf 11806492703664705601592) (lf 1117015865776078912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 860261) (lf 1062972120894373958) (lf 860261) (lf 860261)) (node (lf 3162371) (lf 114361155321906) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73733) (lf 3342663) (lf 846774592655032370) (lf 73733)) (node (lf 127555698237606) (lf 837755296490618908) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132727140421) (lf 1004396184787566604) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429734148748914294828) (lf 15838576648) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1140973575) (lf 3342709) (lf 1098981670956761148) (lf 1140973575)) (node (lf 1089973376620322978) (lf 954855485617045544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 1004418177033715754) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 882782498953134092) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101165808402580) (lf 94568939356204) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064487979) (lf 1080987067549089838) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 882808887433527356) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846332141) (lf 101166210285606) (lf 16846332141) (lf 16846332141))) (node (node (lf 1564823) (lf 131956429054064) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 131956428636236) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 114355585351760) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 129754720993336) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 9002947954557074407474) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 1008919576698273820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300615) (lf 76972190007308) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 1098986069003108360) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 92369915805712) (lf 1062957271447470148) (lf 1204243)) (node (lf 4094074901) (lf 1117015864165466152) (lf 4094074901) (lf 4094074901)) (node (lf 48933972254741) (lf 13288333382) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1098955282677727244) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 15032934452) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 954876376337989684) (lf 1548349) (lf 1548349)) (node (lf 140752589668560) (lf 1062952873400983612) (lf 140752589668560) (lf 140752589668560)) (node (lf 974959) (lf 936839988132839462) (lf 974959) (lf 974959))) (node (node (lf 1400995) (lf 1080956277062172688) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 1008926177660452950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 14966030424) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 13154058308) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 7748515317645549535288) (lf 2885787659)) (node (lf 130303739125901) (lf 8855211866882985787432) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 936830092729516052) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107241) (lf 93467883945996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 774708756574732316) (lf 1098992666073071696) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 7084387488397454164012) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 15570821224) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 129752305074196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 981890282822516800) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1008926175512969270) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 1062972120760156228) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 129753781469226) (lf 1958079) (lf 1958079))) (node (node (lf 10847144912192706764806) (lf 864791188308672528) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127557309087940) (lf 105014769303560) (lf 127557309087940) (lf 127557309087940)) (node (lf 15638241449) (lf 747674506507681800) (lf 15638241449) (lf 15638241449)) (node (lf 3506479) (lf 127556905664586) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 16375513180) (lf 1204359)) (node (lf 57728185999399) (lf 136354475212816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 6376095752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 11408850952) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 9003074058645175894072) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 9150404808059149271080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 122606687289382) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 801717705660317708) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 954870334661230632) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 1008923975818592300) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794139) (lf 122607492628530) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 9002893894868871446548) (lf 2056315) (lf 2056315))) (node (node (lf 778255) (lf 1080977171206242382) (lf 778255) (lf 778255)) (node (lf 106115557171361) (lf 123159127375948) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 1004417079669555274) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 127555295051826) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8707746006181656166450) (lf 4630618117)) (node (lf 58827026571307) (lf 1080949679992504348) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132727140365) (lf 801717705861644300) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 97862709297160) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3506553) (lf 9002902928456405270596) (lf 11745222795)) (node (lf 3825639475) (lf 1116985074618302504) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610195) (lf 1062972119015325738) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087123332661300) (lf 7674755338759085572108) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12349341846) (lf 123156846370860) (lf 12349341846) (lf 12349341846)) (node (lf 94905178124558541550600218) (lf 123157516566580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567303803656110156) (lf 1004411581171810364) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 17248985277) (lf 114360350015526) (lf 17248985277) (lf 17248985277))) (node (node (lf 8191210140627507527822) (lf 85765396856848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565911115702338) (lf 8043744299713359953998) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257863) (lf 1062972121565462608) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 111063291478076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 1098976173398622258) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1008923974744850460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 1062926485121916940) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943791) (lf 114355383959560) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 100066497314832) (lf 936857580318883910) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 1008901985585709100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 13959299135) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 93468420816916) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 107214598144054) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 1080980466318344244) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 909834883244310596) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 9003056034351061729318) (lf 2105591) (lf 2105591))) (node (node (lf 1315079681447624708) (lf 94563100622864) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 15503843527) (lf 1117015867252473942) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860028456) (lf 134153237332056) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195173) (lf 134153572876356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10403029131) (lf 3318163) (lf 9002893914660080746552) (lf 10403029131)) (node (lf 129753983303820) (lf 783718699239850024) (lf 129753983303820) (lf 129753983303820)) (node (lf 1513254010252525584) (lf 81370236551188) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 132507057856721) (lf 97865930522636) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801187861) (lf 89620667269148) (lf 8707908153360427843666) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 864785691555921964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 15838576735) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 7674647256766074994708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638229) (lf 113260637044812) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 8855301948771138011194) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 8707755008982864412714) (lf 8658034753) (lf 8658034753))) (node (node (lf 100616656707719) (lf 954868679756480528) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 1826824) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 909804095508938760) (lf 16712016041) (lf 16712016041)) (node (lf 3391797) (lf 13959364688) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 14093582418) (lf 155653)) (node (lf 127005875298439) (lf 131948912148496) (lf 127005875298439) (lf 127005875298439)) (node (lf 99739700883462732043010058) (lf 122608700391432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 882786895388639240) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3342691) (lf 936849883737489464) (lf 11476885643)) (node (lf 61026049810471) (lf 837761893560385576) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429430990) (lf 1099000914557960212) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085498367919587536) (lf 111060070252556) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840616371454885892) (lf 1080953531236483100) (lf 9003074085033454960744) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 927836086473424940) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1004406082942500914) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 7231970434992514236436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 846764701413228692) (lf 15033720908) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516143) (lf 123158187835456) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 108858027212870) (lf 1990819) (lf 1990819)) (node (lf 2105537) (lf 1062942977796276266) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3293509) (lf 7231952437086679138354) (lf 1597579)) (node (lf 57728185999369) (lf 774704901304713244) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921869) (lf 129749620613128) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722662989) (lf 13288128520) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 85771370446980) (lf 3482023) (lf 936852082760745020) (lf 85771370446980)) (node (lf 11289920813158069854226) (lf 864783492532666408) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 133605361377491) (lf 1099000915765919782) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 1080971124227833896) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 123156979679278) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 882806688410271800) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056411) (lf 945837291514511380) (lf 2056411) (lf 2056411))) (node (node (lf 1564833) (lf 1117009268907638868) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 1080980466318344268) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 122609103241290) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 108863999754296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 7748542335944778924082) (lf 13221601413)) (node (lf 129204361732267) (lf 1008911880116764700) (lf 129204361732267) (lf 129204361732267)) (node (lf 59929625468941) (lf 891789698409218060) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 1044936275599491080) (lf 1957999) (lf 1957999))) (node (node (lf 927837190347636870) (lf 3359103) (lf 9002947964452679057476) (lf 927837190347636870)) (node (lf 64324987412501) (lf 8855392010868080934952) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 12819333180) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 936825694481678348) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107144219) (lf 123158389964846) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 105558217064500) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 103360469073980) (lf 778331) (lf 778331)) (node (lf 140754267570364) (lf 134151559610406) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 1319069) (lf 1116978477548142608) (lf 1319069) (lf 1319069)) (node (lf 15369674949) (lf 1080987069696573518) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1044950575089516626) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 127555966140476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293829) (lf 3211609) (lf 7674692312553558081592) (lf 22541129293829)) (node (lf 59927477723179) (lf 6715389554328785485864) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297862) (lf 9932890132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1062977062656868360) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 113260637044752) (lf 1098989367538155594) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 927836086473228332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 14966997074) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 1116992774085738550) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221912093) (lf 7822284278442500816950) (lf 35738221912093) (lf 35738221912093)) (node (lf 843843) (lf 107758515585092) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 108863060230186) (lf 2056431) (lf 2056431))) (node (node (lf 1368103) (lf 95662612267024) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 105013293342740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 134153237332060) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 13288308806) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 9518817189505810874372) (lf 3350935) (lf 134154512400466) (lf 9518817189505810874372)) (node (lf 8486322021408760414342) (lf 123159127375888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 114355585286152) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 11140382728) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3260777) (lf 945857082723811384) (lf 1155085)) (node (lf 131403384971431) (lf 954855485616848936) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 1004400584578973734) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 9395994636) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 878301994170105896) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 123156845658156) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 1004411580500721714) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 8560136008302017871892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270363) (lf 136352529055820) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 9150539929242110165056) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1044943978019749958) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 107764085456946) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3227975) (lf 9002839868166017318962) (lf 1089541)) (node (lf 127555698237606) (lf 1008900885000323100) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625469003) (lf 666609717040283660) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 720904) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 94568470126724) (lf 3195253) (lf 9002956967253887303740) (lf 94568470126724)) (node (lf 133602945163411) (lf 8855301938875533361192) (lf 133602945163411) (lf 133602945163411)) (node (lf 8043744303020015894674) (lf 882798991828877354) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306159701) (lf 7453367388276404027404) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 123156979875886) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967331868826) (lf 1044936275599810616) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250203) (lf 1062930883168403476) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 123159933378650) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 1117010363385823308) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 1062972121162809418) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 12348751928) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3260753) (lf 9002920932959310135346) (lf 1006706695)) (node (lf 102816082649227) (lf 963856087936237596) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 1004417075508805644) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 945863679390810120) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728588) (lf 3539327) (lf 107758314258500) (lf 10035389081661512728588)) (node (lf 3825639445) (lf 1008926174573445160) (lf 3825639445) (lf 3825639445)) (node (lf 64327672078421) (lf 13154115652) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 1062926485121859596) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 13086851124) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 116553870311476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 122608163717180) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 8560136018197622521894) (lf 1056879) (lf 1056879))) (node (node (lf 1843361) (lf 92364077334544) (lf 1843361) (lf 1843361)) (node (lf 47834057990151) (lf 1008926177526235220) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 1098993770618060882) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 111063828348996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972292932182022) (lf 3342681) (lf 7305793459875714990136) (lf 1188972292932182022)) (node (lf 7315234829) (lf 7600833269868454576168) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092016033906830) (lf 891794096455729172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 666609716570521612) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013756563) (lf 15033982992) (lf 945870277131780176) (lf 12013756563)) (node (lf 135802102669491) (lf 819749695282135084) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 1564764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440295513) (lf 9932832788) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85837127537679366701088780) (lf 123158390063162) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 1008922876978036790) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 1044942878508122180) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 11409227818) (lf 2023647) (lf 2023647))) (node (node (lf 56628540203047) (lf 5100699664) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077637) (lf 122604941836296) (lf 15638077637) (lf 15638077637)) (node (lf 132506789388457) (lf 1099008064269221996) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326251) (lf 114362765934666) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 16375513176) (lf 1335429)) (node (lf 2751782921) (lf 123159664312336) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398212802) (lf 6376062984) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726059) (lf 91265639432200) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 3244397) (lf 1044936275599786040) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 7084369471799921393704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 1004411579695415334) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 6789203536828359393292) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670533) (lf 107213658619944) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 9150512896649229615148) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248486510676) (lf 1004418177570586674) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1121531563521933496) (lf 882786896731209748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 954876376337989708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1098987173548294214) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 115460666966066) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 8560136024794692288562) (lf 4630585349)) (node (lf 15570763945) (lf 864776894657495068) (lf 15570763945) (lf 15570763945)) (node (lf 59928820162629) (lf 12818939916) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 16375513096) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154255887) (lf 3252619) (lf 1044938474623041596) (lf 3154255887)) (node (lf 1089971177395601554) (lf 981877083783921704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 93464864423978) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272185396) (lf 8707745985290935238668) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 10738647188) (lf 107213927055404) (lf 10738647188) (lf 10738647188)) (node (lf 32439015923739) (lf 1117015864568119342) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294557) (lf 1004410481660166204) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846332093) (lf 103365233573926) (lf 16846332093) (lf 16846332093))) (node (node (lf 1826967) (lf 131956429316208) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 136354475212876) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 114355585384528) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 134152767569976) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 945853784457363506) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 9150512887853136592924) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967755) (lf 122604942458892) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 111056580591624) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 107213658325008) (lf 1098986069003305028) (lf 1543675923)) (node (lf 7852236853) (lf 9150666016837537234984) (lf 7852236853) (lf 7852236853)) (node (lf 64327403610133) (lf 14966898758) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 8707908114877520871436) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 15033983028) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 123159127375924) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709957996704) (lf 1098983325056270396) (lf 123709957996704) (lf 123709957996704)) (node (lf 909407) (lf 8560226090190170095654) (lf 909407) (lf 909407))) (node (node (lf 1466531) (lf 1116985074618007568) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 8855419057754612645974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 127556167467096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 13154091076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 882806687940509752) (lf 5033271307)) (node (lf 130304812884109) (lf 9150359772062875484200) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434513) (lf 1004418175557320724) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 7305676342096147333132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 89620667072540) (lf 115454895652946) (lf 1220629)) (node (lf 100617327796375) (lf 837764093791649836) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 15570108511) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 134150351650836) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186389) (lf 123158188548160) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557073053) (lf 1117015865104990262) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 134151828045866) (lf 1827007) (lf 1827007))) (node (node (lf 100617059377319) (lf 1116992771199516688) (lf 100617059377319) (lf 100617059377319)) (node (lf 15570878660) (lf 122606955347976) (lf 15570878660) (lf 15570878660)) (node (lf 16712081641) (lf 9395339272) (lf 16712081641) (lf 16712081641)) (node (lf 3522863) (lf 129755928952906) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 129757942218856) (lf 1335431)) (node (lf 57727112241161) (lf 756690502795198492) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 14966030344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 11945787400) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 7748515319844572790844) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 7084387486198430908456) (lf 1466419) (lf 1466419)) (node (lf 133605092925651) (lf 91265841201190) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 7231952416195958210572) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237139) (lf 123156577935400) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 1008926174841880620) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 1044940128856637490) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 909808494763917332) (lf 8255332411) (lf 8255332411))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 1117005965339246668) (lf 141300197728441) (lf 141300197728441)) (node (lf 958565) (lf 1004418179181199434) (lf 958565) (lf 958565)) (node (lf 3285391) (lf 129754318340146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 172037) (lf 3490125) (lf 9002893911361545863218) (lf 172037)) (node (lf 10994736874783114616842) (lf 7084387479601361141788) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928820162573) (lf 1004400582834143244) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 1062947375842476040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706443) (lf 3539321) (lf 909834882774548548) (lf 13892706443)) (node (lf 31339638579221) (lf 7822347321140702724136) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972369429) (lf 1098983323848310826) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114419) (lf 909804096448970764) (lf 16712114419) (lf 16712114419))) (node (node (lf 12349341844) (lf 1080958479508570156) (lf 12349341844) (lf 12349341844)) (node (lf 103916399648939) (lf 864793387331960884) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839352759550854397980) (lf 1004413780195098684) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17248919741) (lf 11140792358) (lf 17248919741) (lf 17248919741))) (node (node (lf 1318945) (lf 85767007469584) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1008923978100293710) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257831) (lf 115455096979538) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 114361826410556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 1044932977064902706) (lf 13355901063)) (node (lf 1417261) (lf 1008926173768138780) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 1062972117002059788) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 1044949469739221000) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 102265520603152) (lf 8707908146763358076998) (lf 5570256915)) (node (lf 1499191) (lf 819749693805723692) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 13960208464) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 97866467393556) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 123159664312372) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 1004413780731969604) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 97867943788586) (lf 2105583) (lf 2105583))) (node (node (lf 1315106070263595048) (lf 927836086473162768) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 13893165191) (lf 9150666042126304673878) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803303) (lf 134155384815704) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 111063962566726) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 891813887463702584) (lf 11476770955)) (node (lf 1062952877763674252) (lf 7822203205952626606120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206735) (lf 122605479362580) (lf 15101206735) (lf 15101206735)) (node (lf 141303419347153) (lf 101164465455116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182836931262867980292) (lf 927831143905607708) (lf 9003074072938827055186) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 7822284272944942678060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 16376127604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950812216) (lf 801722103438393364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638221) (lf 113262784528460) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044787617948) (lf 954865381221695546) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990891) (lf 945864786217418822) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 909820589391822890) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005875314855) (lf 123158187737104) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081294923) (lf 105015306240008) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063144) (lf 76971719622664) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424565) (lf 13959397456) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 14093615186) (lf 90119)) (node (lf 6715398561535624495238) (lf 136347495530512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 108864469516296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 936830091722391560) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3178857) (lf 8560226100085774745656) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 864783491727261736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1004396186532397094) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 114358605185036) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981059645553156100) (lf 774711505823563816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953558581) (lf 954857684640301100) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 882810542271004722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 7674692292762348781588) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 846764701413228684) (lf 15033983052) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581247) (lf 1116998268757835840) (lf 1581247) (lf 1581247)) (node (lf 1597603) (lf 122608834773062) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 1098971775352143914) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7674674294856513683506) (lf 1335443)) (node (lf 10920940896786378440712) (lf 6862963500321660567580) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132458688581) (lf 129757338238984) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 13556596744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 94567463469188) (lf 3506545) (lf 9002947960054632546364) (lf 94567463469188)) (node (lf 11289920815357093109778) (lf 7822284270745919422504) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 120410953375891) (lf 12819185706) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 1116985077504344104) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 7822257252446690033710) (lf 12953526441) (lf 12953526441)) (node (lf 120410684874907) (lf 1004413779926663224) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 945837291782946836) (lf 2056379) (lf 2056379))) (node (node (lf 1826977) (lf 123159664943190) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 1117009263874179148) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1044946171204460618) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 111063023042616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 909824987169898546) (lf 13221666949)) (node (lf 102815948431499) (lf 8855301932278463594524) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344237589254090412032012) (lf 1004411577950584844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211051) (lf 103360267517960) (lf 7584211051) (lf 7584211051))) (node (node (lf 18143082815497) (lf 3383707) (lf 945863679793578052) (lf 18143082815497)) (node (lf 4094107701) (lf 9150539916047970631720) (lf 4094107701) (lf 4094107701)) (node (lf 46734814781461) (lf 12617244732) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 8707800028486463782924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959644179) (lf 102265520603188) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 954868679756480564) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 122608163684412) (lf 778327) (lf 778327)) (node (lf 140754267504828) (lf 7231952430489609371686) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12953329821) (lf 774711497837576208) (lf 12953329821) (lf 12953329821)) (node (lf 14295801989) (lf 1117015866715603022) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 129754989428796) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188959098322862084) (lf 3227993) (lf 846777890921480248) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 6862963506918730334248) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 14966489108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 1099005860212703240) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 116561319460880) (lf 1062960569982353482) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 954857684640104492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154714497220) (lf 1564760) (lf 134154714497220) (lf 134154714497220)) (node (lf 9150697582724241866934) (lf 111060607123476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 1008911881861595190) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 122608700555332) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 111062083518506) (lf 2056415) (lf 2056415))) (node (node (lf 30239724216359) (lf 123156979630096) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382981) (lf 122608163479612) (lf 14027382981) (lf 14027382981)) (node (lf 15638257833) (lf 134155384815708) (lf 15638257833) (lf 15638257833)) (node (lf 3424553) (lf 127556637229126) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 753752) (lf 1106053)) (node (lf 8486322024707295297670) (lf 963886874261880848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 115455096930312) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 828753594659684360) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3309929) (lf 945857082992246840) (lf 15944059559947)) (node (lf 131403384971407) (lf 981877083783725096) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 1004406082137194534) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 127552744914956) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312389) (lf 864783498371137576) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 1080958476085723180) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 1004413779524010034) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284712) (lf 9002857866071852417044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270359) (lf 954876383787122766) (lf 270359) (lf 270359)) (node (lf 1581121) (lf 1008923977160769600) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1044943972181205062) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 108863597101106) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3260743) (lf 7231970451485188653106) (lf 872488965)) (node (lf 15570641062) (lf 7822203199355556839452) (lf 15570641062) (lf 15570641062)) (node (lf 51132458688525) (lf 1004384090159480844) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749316948012) (lf 753672) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1171471) (lf 3277173) (lf 103360267747388) (lf 1171471)) (node (lf 133603213598867) (lf 9150449844055423057960) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 909832139498405930) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306044981) (lf 7674728317161321299980) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12416376981) (lf 837764099630121004) (lf 12416376981) (lf 12416376981)) (node (lf 1116998273120780456) (lf 1008922876441165870) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1126021967331803290) (lf 1098983324787834936) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846250171) (lf 93469628776486) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826971) (lf 123159933640794) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 123159932780620) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 12348784696) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 936846584934170674) (lf 1543577607)) (node (lf 129205167055019) (lf 123155771916316) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 945832893937762316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 107758314094600) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728584) (lf 10939293712) (lf 1062957271447437380) (lf 10035389081661512728584)) (node (lf 7852204085) (lf 9150566937645734903848) (lf 7852204085) (lf 7852204085)) (node (lf 51133264076821) (lf 14966882372) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1098955282677694476) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 116559171977268) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 119852807847988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1044940129527726140) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 7748515307749944885286) (lf 1056863) (lf 1056863))) (node (node (lf 15101075617) (lf 954855485616750608) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 1080987070099226708) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642341) (lf 1099000918718709842) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359007) (lf 114362363281476) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972292932182020) (lf 3391835) (lf 7453367412465659838520) (lf 1188972292932182020)) (node (lf 103915460059277) (lf 7822194198753371848744) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 909808494965243924) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 91268860657676) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161240211) (lf 131952334995472) (lf 114355384025168) (lf 14161240211)) (node (lf 101717107859607) (lf 1008906383632285740) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 778332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926621122649) (lf 9932865556) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 9150539923744552026166) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 1044942872669577284) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 11409260586) (lf 2023615) (lf 2023615))) (node (node (lf 10847144912193109426215) (lf 116553870114832) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 127557309087940) (lf 81370235961352) (lf 127557309087940) (lf 127557309087940)) (node (lf 16712016101) (lf 1099008066416705644) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 13556711498) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 15570108508) (lf 1597573)) (node (lf 7046766631) (lf 123159932780560) (lf 7046766631) (lf 7046766631)) (node (lf 981897982089117834) (lf 14965997576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 1044926379994693640) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 3260781) (lf 1062950674377703480) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 7822239234749645635624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 1004413778718703654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 6936777489418304241676) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 927848736896958504) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119913) (lf 8043735273822407524396) (lf 66524279119913) (lf 66524279119913)) (node (lf 189124053770326) (lf 105015306551346) (lf 189124053770326) (lf 189124053770326)) (node (lf 1153058410315186360) (lf 882786896999645204) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778267) (lf 123159128072270) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 963883575726948428) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 1099000917913403462) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 11946098738) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 9002857882564526833714) (lf 1409392645)) (node (lf 1400875) (lf 954848888547082268) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9396019212) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 882803388063301640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 3424633) (lf 1098981670956793916) (lf 5301739535)) (node (lf 1089973376418857106) (lf 123156577222696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076883) (lf 122606955724842) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434528969722038816768052) (lf 9002893890470824935436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 101165808402580) (lf 927836092177694764) (lf 101165808402580) (lf 101165808402580)) (node (lf 67623924949035) (lf 864791188308672564) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398229021) (lf 891817742196850748) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846266557) (lf 107763280150566) (lf 16846266557) (lf 16846266557))) (node (node (lf 1564815) (lf 136354475827320) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 8043735292514105196622) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1044949469739343952) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 107764756545596) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 97862709608498) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 1008922875233206300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967751) (lf 76972190040076) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 1044946171204288520) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 94568939094032) (lf 8707908145663846449220) (lf 3422724115)) (node (lf 64325524299797) (lf 783720896652492844) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 13556768842) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 131952334995508) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 981901273039798324) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668512) (lf 891820484734795844) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138689183988937637950) (lf 945847187387596838) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3557138473) (lf 94561490010128) (lf 3557138473) (lf 3557138473)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004648) (lf 127550328922200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 127556503011396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033517067) (lf 3293533) (lf 882806688208945208) (lf 5033517067)) (node (lf 103365704237196) (lf 783718697629237288) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843418129) (lf 81370236518420) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 7674611223571009454092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004465171) (lf 837759151358033948) (lf 1098993765584666706) (lf 29139004465171)) (node (lf 135801968418983) (lf 7822257251347178405932) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 15571083368) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621024345) (lf 6789203541226405904404) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 103914386186381) (lf 123158390112320) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 7822284280641524072506) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 801734198334734378) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 96218610196615) (lf 954865381221548048) (lf 96218610196615) (lf 96218610196615)) (node (lf 15570960582) (lf 1564680) (lf 15570960582) (lf 15570960582)) (node (lf 136905372803241) (lf 801717702841434120) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162419) (lf 134153975529546) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 134155988795496) (lf 1597575)) (node (lf 3825541129) (lf 756690504405811228) (lf 3825541129) (lf 3825541129)) (node (lf 44535388921925) (lf 127556167467016) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 12348489736) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 3375473) (lf 882808886963765308) (lf 95118293049483)) (node (lf 32439284441139) (lf 837761894768394280) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211795902611) (lf 122606687322150) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 7453313345080875483148) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237127) (lf 123156577148968) (lf 1237127) (lf 1237127)) (node (lf 136902151184567) (lf 1080987067414872108) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626072694859) (lf 1062954527366152242) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 8707773011286746021908) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319067) (lf 123159530725460) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 963886874261880908) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 827461) (lf 111057050468426) (lf 827461) (lf 827461)) (node (lf 3293443) (lf 134152364916786) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 7748524321546269409330) (lf 4630683653)) (node (lf 10994736881380184383498) (lf 1008908581581832220) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 59929625468997) (lf 1004406080392364044) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177901) (lf 1098976173398310920) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222791) (lf 3187075) (lf 909834883042984004) (lf 11745222791)) (node (lf 4094074931) (lf 1008919577503580200) (lf 4094074931) (lf 4094074931)) (node (lf 51132995625029) (lf 1099000916034355242) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320661) (lf 909804096717406220) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 107214061273134) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 954865381221548084) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567303803656110108) (lf 936852082962071612) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16443613373) (lf 11140825126) (lf 16443613373) (lf 16443613373))) (node (node (lf 2214830097) (lf 927827290380009488) (lf 2214830097) (lf 2214830097)) (node (lf 11953940561512599404548) (lf 9150548944137946316878) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 122609640079442) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 115461338054716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 1062947375842820146) (lf 13356032135)) (node (lf 4094009387) (lf 1117015863360159772) (lf 4094009387) (lf 4094009387)) (node (lf 113813078204559) (lf 1099000914021089292) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 115454895603720) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 105564055535632) (lf 936859779342139466) (lf 5570453523)) (node (lf 31339772796967) (lf 837764092583641132) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 13959422032) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 101165002326036) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 123157517459510) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 123159932780596) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 936856481008582724) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 101166478721066) (lf 2105567) (lf 2105567))) (node (node (lf 1315106069726691332) (lf 954857684640038928) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 15503909063) (lf 1080987070501879898) (lf 15503909063) (lf 15503909063)) (node (lf 16175145191) (lf 127550328922204) (lf 16175145191) (lf 16175145191)) (node (lf 3260709) (lf 114362497499206) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 8560181064089500958776) (lf 13624254603)) (node (lf 129754989961356) (lf 8043564134837543878696) (lf 129754989961356) (lf 129754989961356)) (node (lf 16174948559) (lf 1044916484390510612) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 103363488743436) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981046450943836164) (lf 954870333855924252) (lf 134148203970648) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1008911881190506540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 16375513183) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 801722103706828820) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386137229) (lf 117658683621452) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 123157785182266) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 945864779774967878) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 936842187156095018) (lf 2105593) (lf 2105593))) (node (node (lf 127004935774343) (lf 1116998268757737488) (lf 127004935774343) (lf 127004935774343)) (node (lf 58829174317131) (lf 105015977410568) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 1044912086343319560) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 127557308317776) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p38534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c80644af81e212ba92fc3f507f2114c1f2525d876a187c2c4525b8af2007c10645578a9607343c18556869b0e241a65259833e495e0d48132a4ab07342ab47ed901a1fb2929c7c324a307140d48184a49f039c258524d8a9a153c255524b8b8a17043bb524984820d2a923c3b701ce12ba922c7270699470e3c091c2a4870edc25752418b62014c91fc5d700d648f644787ab90f61eaa91dc1210601456e0e885bd04111fbe8ad87eea47302d4144434f87120d3a91bc3890e4e0d3a91ac14f030d48ce30f808904b10a661c68298a41f16442eb4ed1852a3afe32f865b0b11145627a8514877b0ea41de4eb580e608fa2acc4830f1a1562759c3f907ea115c1f247e984ce1fa2756cead1d6a3acc2148ed09d6b3ab475f84271d693b062c883c09d7f10b4756cec11d7e10fc75647af8c0e01cc907823f22aa1eba918ce1f019239f2917c7630eb21c5a916c1230a11434e217842b21a548ae01d9224a453067c0d48134a44f01dc11f52258b2e0f0a3f4c4430b2e181c1d48073007608fc3f483c2904b21ec4125223833e06a409d522181b200f416c84c922ee45fa3e2c87b0f89487e41387c7901a1f1a89dc5c7227548762d085bd23c5486e3c28746a4331e440e783a2a42f19341c280b5050d48561bc878507451d2e04f874b00ae00aa909c3a9086a165c1df52118b2a00cc8d3520f80e6466a906d1550fb1482e34984d501ae040c15292098fee1f02903d1e30efe1dda902c3b30aa2153c1f251ff8f2247fa901c7050e1a1dda900c07704791fde45f87f6a3ff152c0e78558a3fb16742cc90d8827b085479b41398272068409e51fb81e212ca172c38305c947e601a83bf00ce47de3d3881ea3eb00d41df51f38766016406183e4a3e30ba489d42ad8056049415682fea3df01fc20b51ed82a2053420b51eb901e47a646387eea3cf085476c47c991861f228f2c1230275478e39187210b11478679d82151c5102b630b8662815302a400880ac8417074410551df80fe106289dc1d12275477680084291fd90e961c383a4a3b7168c36285fca3b3168c38585fca3af065406651d58c9a19ba8e9c64d03ce0a22234c551018611a28e8c07f0835473e39484a10a5947362d086130c85472e02180e10055472609081cb063a04ea8e3c71f02920ce28e2c3890e5e470e3288776a383152c2ab51bf8bc61c3a8dec6c50e8946ee35380f10569062e34b85890dae1b2a0c4c189033e062a8dcc2c509ba035c08251b78b2607828dac5b500aa0f528d9c0850af615e42ba825b02a600aa8d8c215235f077c8d6c06923571f6c3d3c8c10f4d46a632b8686a34f0b5413581e2a34b121c27347198e4e1dda38ac7190eb61c528d1c7810e81468644a87dca33f088c0ef519d888a18c28cdc02f087a032404d51998f2a20728cbc4db0d71465601c826d03c5464e30382670c591f0e0e281368f3b208c3ce87c301fd4646051817302f206ea8c7c343037546361df8631230f208444ac8b511291fa68c387e8a3171e7445786b8a3131b9409682fe906b20d48c3c8bf1039461641a88bf0fb1460e3528731056d460626480d9020945fe2ce82d903c545f6372812d0a1145ee08291798fbe22743e151778fbe1e743e18102a2eb1c043838776a2e7195434351718346068414c876b060145be32b8298a2db1c94296516b80fa028a3d0c54b0ab118ce1da87a08c5f16f411482ef00b608322aec6330aba18ba8b4c1310d1704bc0dd46858d0a1d7434551678c0a10b431847a18c3e022420c47998b1e1e9c3d587990f4222b444786b70ac6175a8b2c72f0695458e2b085d481c3038c07081baa2af1fdc45f88aa8fcb175c8ab87e488d319842344297871a0a5a8b0c17f0e91445e2a8866108d91d2e0b98179013e06ec07091168e931d243ac874aa22f0744052802b02e605e488b513183aa44c27b2cf6907ce3d928afc55108d120c643d8830a2bb1d5c33788c522b7231c44f4829917e20d23cac795105145664149157917e221a8a3c3b1228d455645f87e8906f20ac41b5153885a3f528a8c1230375453e44388ab2295215e3ce8856a29b16c41e948898f3222228a5c5d70ac61aca415c799105545263788e92a28f16ac27283c885270e3414947f9917e1f923f5c7f9116a1faa8a2c5b30bad1eee45287baa287049c095802a824b04a4092802aa283047c08e802a87470e1c1d1513f8e4a0544296513d816a033a89dc05f04190e5e1bf839696d3039415a4a9b8ec21d741218296952b2a5418a830706262a6a54aca9516d20c245574a9586160c5c54a51399ce609b47b9513784da3a4a57cd13706c20d5457c513796f20d6c57f513586b62dda899d133096e132c8395133a0ea12fc846513181ca1a7415a512f834206a40c3512d838a048409d512b829a054420d5129a2524204221906ea25310c42159078a24f068c0d58186a23f07442bb82ab041d40b68169127223d447688e82c7057640c2893c2cf057640da892c7610eb2091c1a7502d858e40b2890c2c72241448e1618f8aa23f447c816c2d5057e40b2890c2d51f69447e81182c320d5447681382bf20c9446e3b0875f2233015c88bc05b037544563af875902b614b2889c321024204e2888cbe10a1e2f4a887c045079144360218116a21712e42658f26a2130ea426983bca20f00cc01e80391be1) (ReplayFast.packedGroup 6 0x2d8e5b18783259d4b762cc826d232a4b6e8d08630a5b3056c398852ea5af0f6423586718ed6142a335c6710e9a19aa96ac1c125a71df41cb52d18f7a205a967d25516c54b3607a8134a597048419752c9824204da963c0b7089d4b16451866ea5873f5421b8e8ca58310d474052bf8e4a14ba95ec81911514aee7d684d11f454ae6325866ea55f195c14b52618cc20a5a78acf1524c11f2e3dd87caa557215c411528f822204d2941cfb31ebe3e8c3f48e7c8f3f1e7c3ea525f8b7649262d085fca477072c1d24883833a220a91cc0cd0cda1efe3df88a8a457166c94d52258b4249b290ec3d90a15480605b80cea3f3195434451f59d1e40741338f70a387195c14a51bf81e21a9c15b51bd801e006c08b51b9871a4aaa3a5c0430e9546c61c69282a323010c8c851a7876a497a156c38b055946361d4918ca297163c8a5519d83a24aba8cbc38b24753b461c68ed0a2ff0ea48fc5171806646c28a7c58f229d45360e8928ea27b16548cb51098b2a4672291c5450a45434e21890d28f5f099c3d74ec1888648aa466c0351d81232e39191c291930e1491c48c7871a4922462c1d12439230e1d4922491830ea48fa48bf8c1a480245cc1a522e122d61d5914c915f00f48bf48a5807e46e243ec6d7237d21ee3bf91bc87330dfc1cc4287870a0a1a205c3ad0815210e0e1913c879f0eac1e743d587560f52173c38305cd0a261c28288880f0eb4203439586fe0e521c9c37f07250e461bf8390877f0ea41df481b807e44221ddc3a907750f0e1d483c2892f0ebc24b43d187560f421e9c3ab07a50f5e1d583d689270ebc2494495875e1252290c5450a41113e2a4844e8f9f206c3e74819903620623fac81b0fe91efe40d87be833b21f40ce47cd90fa1f3241ec87d1079203643e88428f7b21f43de400d901a00323f1c80d0fc51ed640687b48f5b20343d6479f90f61e7a43bc87b10ed21ae43d886a909f21ec42747b390f61eca42cc87b10b1228e45288a28ffb22e43fe485f9172217a437c8c310dd200e46188028ff7230c3fd4881918e22023d1c8c70f4520fe463883e9003231c400489d913a22ba43ac89d10e921a644e8868901722744054873916a21ca425c8b5109520e645a88388f6322d43d8486591822192424c8c1109121fe45f887e8f2722fc3c94851917e21423abc8cd0ead221646487569107232c3ab4881918a1d5a2b4c8810ad121fe43f85688faf22142b447d5910615a20cec7d503391f4e3e9819c8f9f1f5c0ce47a38f9e0672006c7a300191e7e3cf800c8f371e6c00647978f2e00323c9c79300190e062ca91a686730e0419c433b87020cea27cc54709f113f62a384fc89f7151c27d44518a921142202c3ad080910261d6840888070eb42014499875e1262885c4d322154a361d8928ca50f15349435275871249d28b6c54d22d915662a58558a4ab152c92a510f8762443a916c54f245949760e9925ca48b0e24922524f876e493a8f8c5c723e1489e3069226a3db0ed48f651ef876a47ba8fdc6a723f547461da91d0a32b16648ca52b7839247028c1c1d52305471e1c091c6a3bf0ed48ef51b5875646d28e7c54d239d45be1c6916ea2cb0e248b24295871a0a5214dc38d053511b62a8846c84a7074c129425783a6095a12ac1d304a94a061da910e8a53153429443c987620f2220ec3b50839105e1da8416882b0ed420a4b6983aa2da2233c55108cd11962a8846488d7154423542fd87160bf2180c38b06010c0e1c5830289570edc255435187120d421a5c38906950d261c48348841b0744106420983a20822107c1d1041d09660e982588563075415842b583aa0ad2259c3b7096512b61db84ac840f0744103450d8a9e1432285c54f0a1514262a7850885f70e2c17d42ff87160bfa54dc0bb15350ae60ea82b88567075415942b783aa0ada12dc1d304b50f961d983e488330ed420c441b876a106a258c3b7096114162a785048a0f153c28343a1870e0e821cfc387073d14c62a685308a5b1534296452b8a9a14aa297c54d0a5d44ae1da912a8aab152c2aa45538a96154a93dc3b32501496e192927aa49b0edc926523383a648ca2c3c58724b548560e39214a2fb153c8be51bb83aa46ea8c4c38b231118be0e8862ea56b011c8a352b38cae1a22958c0d7054a482408252afa27608342de83f4a55b039c08b47d18fa20672955c0e701c248b48f952a9807e0f02953d21f07811f9e45c87e6a54b048c09a486190fa21823ffc8b90ffd4a8e02b81baa543195c341529f82420cbc09c529d838a04d294dc6b725330f0494bc82511614a5606b9268a527072c1d152918f8a22c2947c05724fe082a946c5a907914a2e0e6813aa51318d431d8588a50f05648b6528580be0fd2941c777052206ea940c05f0b8e0f9293fc0bf017600aa1e0c3a9078149f62bc801f041549ee1c586db02420bfa93cceef1f86058c746512582ae449278acf15097613542688f129e2b49e426484c51e2949e679284dd218d12be1db84aea4ef048c932452382921c7c2448522a4eb1c9c1a552738a1e2e3a564c50f159149c632986510b1149be1c5812105f522de45c88b6a4db16f42fe4ec38852110c761526b8eb61d8c3a05269875200fc081921f078112be35384aea4cf053404f8180a4cb153c37083df0a15498e78790ad098e428a930cfdb1dea)) (q (ReplayFast.packedGroup 6 0x215c41753398b26345e99c91b698271dbca4081b307121d840d2838b070e04ec09a92b509c21c3c9d5832f0422524c68b8c1f2922304a68bc053292a37546ed8d17058600cca4754958066014c03587a70fb652546f58d1d292f167416181e0a92b014c03587a50f2a16c4a4483d509ea3732a49c7610ede1c3ca498d82a92330a4a488bfca92736346858d9529231bc41618b62a91f46dca46d1ab00d5522e8d581dea913163c3789240a88f035c1609446a90f21643f054858f261e94035548389e6490c689548187160e34a3fc5c700be083aa3ec03d059a511aa3dc5f50e1d51e62ba8019041d51de0bf8744a8eb184c8e854738b32078c8d09166a8e30064052546f88a618caa36d36503c551ae2d883cea8d3179c117546787120e2c07886a7057151962d2910ea8c7225431547b18f62026aa30c003000a08fc3f582a6a8bf0e241c69448a8bb0e241c69320a8b7040c948d2910d6d51660bf837ca8af1a74159545580e60272a29c32d02751ec63d887dca8a3457c1f2544f8d3651362d186caa8971bc45b1544980fa094aa23c10322f246daa22c5b12887014c1ea5441807a50e2a1fc7610ede1c5a907c5b1241d50f634a80df092d50ee3b0876f0e2550e68bb81e0a86f078ca1ac6b7286722743ef5431a84a0cbaa17c6930d6d50b6546830d168d50ae0d981a5027550a634d924ea84f06cc0d28134a84b1d843b7870ea847193433654218efa4bd60e192f4a83f4c240ef541d83a6074414a533f8d4a4cfa9c7c02b24fe4e3aa0dc03d03b5506636086c91d7d505e14b8299048a07e42c454158f42504e0d1915ea68302e49a05411890a0fe2a07c75b0ed61a0aa06c1cb073d502e03591ab03c15026028803500d6501e8fb83bca80b056c398852ca8071dfc3628712a8031e2495b53ffa5a20e629fec371246d4fee3718302a7f31d7488d8298a7ef1b4c08d82e6910b200c44253f58b3e0f029f9ce1f04463ec28e5c07d03a6472a9f8c26d1d1d4fbe1368e7ca1334fbc84c86f522094fbe37886f921354fb604c8e90a573174495c53eba02609b474553e9825a143289bd1372041439e36786fca17f3ab486990bf0886439a077c0ef01d606ea867d0e31d9a10ac86753e7893614129f2c187246a053412c53e3801e4f8600c80aaa7bf286c2398bc6a7bb0e240a781baa6df030432a936ea7b7053c1a74be397c6286c23a8bc6a7b31984061846aa52f4a5c35953d79cfe09847b053d587d208ba9cfc11b273d4f4e1ab92e584724b929e8c3e904694f3e9d5902c90230cec1cb880310214f3603e93cb8c2a095a9a9c37326a54f2638f814910020cea9e2d3c514354f1e0a79244a78b2f8c23b8bb493eb0c1c4fa53c389ca1b2a9e0c69d0d954efe0e192170efa47a44078398a72b1c7c9ca51d7837e1ef43e691d6a6af053c9ab53bd817e080414c53bb8216044c01551158eb244523ddc7bb01994ee624d8508a7634ec40aa82b0a76f01440f953a18cc24e829dac29303620c0a9d8d1bb27620aca9d9c2c31c694ec6352852ca75f0bec36f82b6a75b0a7c8e34339853e0ce29d5c0e505614ea6096850aa74f49fc14c53a5876e0ed429553a3853e3e2a9d0c0c305314e5611c9217272a0cea9cfc6d305c94e760ac852e908b04ec09c811322811f3e3e78844a7371d643ae93998a5e4e5e0d5915ea7131d6c3ae9388a72b200c3f85393808645aa9c8c04301454e3e1218296a71b048c90e538b835614ba2b4c8890ad14c8e0fa829505261dac991538983ea0a64991c1b1060144560ad93232229051e0a38338a70f0904930c0c324c14e1604d87b5104d4e0e0f285cb04654e063b48746a6ff0114946537d87b21192784d0b31e12137484f537b8f02154a9bcc63f01514dde1ee8466a6eb450409d51dda3ba3f3a9b9c56d26e315f436552eb84ae094c30f92eaa6bb091c9ae536f87ba11aa9b6c72304b14dae1ec83ee9c27397410b8e1282e30e5c0b893698f9a205a9b3c0b701994d9698483c0a6c709ac80053618f064b7a9afc1c503014d76154802aa6b71a84373535982b648da9abc241246d4d560a5814d00551f4e091850a8f771eec3e95353829e48da9a8c3cb0b960fd29a7c75b0ec61d1a9a6c63126971ed444d53499d1a3a042138e84907f20fc227534784723d829a2c6dd0eed4d0e1fe93418c9e113a99fc6a10eed4cf63c783a2a677193c14353398bae4cde44487daa66b4cd4220842f1f994cd67ea842b1fe14cce397834ea663071409d532f816a193491c532d8d2e1b2a995c78f25254ca605a80cca64f1e149495325a2da46ec9225323a3760d32990c61504a945462a79150a63f1e3c344531d8386025c97a531b821e0424015531983924c5e3c191c08f231e449765315822204e2989c49b24594c464448892a61f03d41828138a61b0a4c14c865b04b14c2e3c181cf23814c263f18826a60f47a43db530588de154a981c78f25d94c062fc8688a5db072c97652ff8c7a162297ec1a3036204ca97dc12105fd4b1e32592c6a5f302d497a52f78086029297ac39725a20332978c64d25e14bce1208296a5e34b54977d2bd0cd94bb619383a4a5d7056c29752e98bf21a12973c26d1ced4b960a4871f067539e673c826d1f091f2e0b887cb01994b8e0d181b10269475e8eb8170a5c316f410552df83921e82967c1510a5d) (q (ReplayFast.packedGroup 6 0x526e2b7949aaa7706d40d392b502691f5e5f987d6aa73152c2a68a5caa6f1384a88553587864c24a5c529584ce4a52a99c54f0a9a154420b8415004215f42594d2f9a5e209aa98c54d0aa2022430f841caa5f1a7415b552d81ea546aa95c54d0aa2105c20a80110ada0f22a94c89d0d65549e2a7854d2a19549619e837caa470104a0f83c2aa4311041e1533b81724ceaa8fc5132a3b219440f551b836a069c09a55198efa192c0e184752a2f4b141cc48858e3e22149d655158efa0e4a962d2c51029522ea45806eaa27039c2594c3d858230f2a88c54f0a9a543a926c69b2499543e07384aca317462c411550d876e47eaa85c2d903c15426623927b1861541e2a685512a0b184c20a534984ea02a299ad3352691540e7348ee708563b8aa80c1cb06560e92a7fc47f08d553f63c387168e331e0438c54fb86420c02904c0d70d260b140819209054d086e37c821b0bad53e6174911f056953de2de94c283e7085c0f9520f80ea10bc90754f584da22baa79c567093153c619e9232a9df0cf417482b0a9db1e1c38794eb8ed61a02a74d48f0925538624394e0a9cf0b5413481e2a9cb1bc428854e38e4a14a2a70c5290a3a10bc5d054df8a3a2e828c0d4db2301537630a8642a9b71f1445886b8a9b315dc10654d78c261062a6ac25d2399534e37886b2a9a3187c20d54cfa66e077aa66c37b04fd532e96d81de983f18143338c1ea99345f415a54bf80ea1814a5f54c78b62014c1e94deb8b6237aaa62c60704ce3ad2a61c2e904194ede2d993b6a98316c42eb54bf8862101a8cac2e9056945de8bb9194a97b048c28354bb88860efa9f4c6e527d152e602081e2a96f00e40198df8a8cf037c15f82a728ce078aa5ac021015552b695583c2a943008405354798b3a1a4c0f082a528cf1fdc3ec4171838205c2948c0d722ed373606f869509311bf63bd86fd073222f640c88bc9b531dec1cc4d2f8f8e040a3e0c7930f810ae614e82b90b3e16746d442b99996529c61a8c6305721ba4a3c946705b213740208d2f04ba52b44574d2f8152338c0af86912522460215cd4670572131c26e94951b990ae602094a129460ae416c81e10fc21f14697815f020d50e600c80a69a5f0e241c594b305610ae6a518041057234bca1c54b3802600840524d2f87120e2c1668d2ea947528c35b54a1a8f20e241c594a10d1a0acaa50c38b070e0cbc16c80410422528215cc0d3057134bea2b8d2ea9630084158547987120e2ca3c54ada95a338aa57c6b7042a2fdaa56c4c901b245daa55c6910d71529e1c4838b2755528e1098cc2a93315f4159547985661a7467e546184da077a94ac6072211483e28e84089bdb46843164deb80a611341e94de586665182445c8391115376e2d885d4906f20dc2034d95a356506a6c1c69b248535d61c4838d1a9132266c181e08d6f3224a4c86b69adb05fc05542b981b20e241c5946705721a746e64d4f859e07826a4c27f04ee185412d4d4387160e348ad822919851f5641887d49a6f462c4174c07806a301a65eccbd111d34c61c4838b071a0954a3c82529973164c2cf8d6c8d6f1adc65c8c889a47508c3f788c89a3b184c8ef4d1989ba4a52689c03d043e502a683c577041132e6a4083f4995700cc029940a97fb37b45fe8d0729460afc6ba873f1a6130a634d80e709c6490a5fed4a717fa0afc6558cb91851342e25a83c099730104a40873f1a6e35246a184cb078232e45ff4c2999560104a408d951852014c60383c11bb6132c6f24cab995637ac1118c28995732ac39f8d4e9957088c5fb4bfd9bda52046918d0b1a3a32ac1118bfc995732ac0208d1303bd32ae12e945d1956097c39f8d009a27169c3f087db104a22241e0920f096a1ba4365869b1a2612fc68c54a987160e1ca1854a79bda0b0c66054a38586341aa50c1e123161f7aa43d36503c1520e029806a9bdb0e241c5838d1bab0acc15885771b8b006c1074d0b87120e2c6854da987120e2c6ba94571a0d342e68594571b29363603e825a9b071f8441283be9afb012c0354d1f980e0efa65ec053294532e60198053180d32be029948c9827187c044825a980f209c5f9c7ad00d51ade644948107120e2c1c68c130ad6162c2b6856f0b4a16ac2d48209041e084402580190036096c15c8bf3078a1adc6ca8deb1a4637b465e83ab0b6200cc303826303be1f643ca887f07aa1a5427992431b991ade1c4838b05720e3412d86b71a1634746558d1f075616c4019860704c6077c3ec879510fe0f5434894828d6f0e241c582b903661dbc603850b248632bc65c86b7097635f265cc6f1294132be3498d8d1b8a00cc16184f50976037c0f09487092d301e6c18dd507561a4c1c4838d04b616c46d4879510fe301c45a8cb90896181420c8cae9b531f64611c033058646da603c5b10756301a60fc4230c59301e3ca887f116a1834303844b083236a25f9cc291846301c60f8bf317fa181c1d585b104c61a4c161887f0fb207722b4c5690bad5296a4681dea9471eac03554a18066490235bcd8d1a163654019869305861bc435b9433236d304ea508c13191152866449499836606941c5838d2932456a68bc59304420b3468b549f8c1a101aa4ec00f0791526e00983c8a93308a409d4c138366069409a804718260f22a4ac3890716515aa49c3d50ac6125aa48c497291f) (ReplayFast.packedGroup 6 0x36c67b875f0eda1c3c3048a8b190607bc30a93cd00fa0a0412c833d197607cc019805100d607c43fc87a483e7305c6518c0083df1534a3a8cf70b26549c0f78c99192e321c64d83af0d2218340f941ef8a9a51d467b85932a4e07bc3788cb71b4236fc60b83ad0c1a1a4401980510fad07bea938cf70a9e15342eb8887111a1fe444e8a8f05ba0c849db81ef14ea2b2c567892917ea304411d953e951f03943b381af16d24eac346834f02fe443425a86b28c13164c6188c5517da085c3788608951733dc2a6947504ea320c1178cc905aa15342a88a8916c62a3c54586f107fa368265dcc8f1936328e16a944a993f0104a434c9380fa096419e804301ca07543af81a70eda0ba45b483a30b0600ac0fb870f065d30ce03e8256956b33c4a8d80db187230cc55a854d28ea3362619cc3319c932160bf910c956b54ec28e8cf70a9e15342a883f524f608bc6418ab5084e333a641c21719151826019860898fb1eb44194c79897e109ca6f4c4980a2502a619c4e32a21309e1118bfa983b0ba41594c05986654c46244be9aa4e33925d8cdad0a3a372a3cfc5b30b62182a1e6c021022d036e06d8cf717622fa41e68c830f9e1e7ca998dca8f9f153c2a885b30b621f3a3cfcc052a622f5c2c9854d0aa21e7c2ff8414980b54c45eb80390fb21fec613479f875e455443f8eb50d2a1a441988d210fa237ba247c2e9040d12360289170879b2fa4303807301b654c45d88bd7007233dc2c9808d04f615342a89533082e105467280190aea481466a85b1079a111467843cd875e153c2a6855116162c14584848f079a12343cf4be981b654c46544bd784da098465d4bb1aa0e036a5d6c44d0b691fee2c9919e8feb164c0ef47cf9b2649ec65145698c2a0962200c60d10fd07ce378856881b7036c0f98c7d18e210bc6428cf70ebe152c3b68c790e1e1bc45da41f381b61fec20087cf03e610bc3af876d0e1e152c5da41f38ff6036c20087cf085e54dc67b81f30de236fc28e8d2683e7152c2a681f31b9d1f3e67b8daf0fea1f3c3788da08feb1d7c3b6870e8f9f3684a9b8d9d0f9e152c2a783e71af613d45ed47cf8a96366c21d8bb48f37153c2a885b30b62325c93d8d7a8eaf1f3c22746f78a9e15442d985b1192649ec6ac46ed875a2f9c06f879a8803036c2008cf70a9e1544602802f0dda324c93d83f48ddb359c6bb86f10b1e16cc5eb460980a248fa200c76d01b61d7c38787fb19ee182420086f119d510065d884008c17153c2a88c9b24f6361a304ccf70c1216cc2d88ba68c1333dc6ee803b0b22327ca90881d105236bc5d6881f1112209c3d683a90eda1d7c38784010dee1bb468d8c1d0aee18246158223290518265f487f919ee150c5d38d9710fe1834304860b0eae1fd4902804b185608742ea8069242e07c268dc54b0a9a139c6e7851d1799327e26b84cb1bb92ec601d85910ac616cc2d88ba709ae4a5ca904ba78a9e1544652927b1b2d1006220803b0b220ea42a68ba71b5e37742659521103a20a45d6887f1762152c2a88401178d30762a7854d2a252eb62a7854d0ace1a3490795131b9d2e9e01d85910a96135ca908823113a2e9c2738bd0974f135c2c8854f0a9a039c259868d0d651fee06d8cf70a9e15346d28de70b1e1fec25a8ba7175a35ac60e8dc3076e47ec68d8dd30d261bc4161929a983b369406d87fb174e46945d6ccf71bce163c3af876d2a6e370c3878dd30de234ec2a78551175a13d46c5927b193e30745ebc051043a48fa5d6c54f0a9a15445eb8bbf07fa2eb23fdc7fb174f00bc60e47fb9bce54446e1869119ee163c6d28075174e351c6b584c50856153c2a68551173e2e845ca83c3091e10043fd881c9a8f011c9464ba7aa22370c6f184311bce33dc3af876d0e1e374c25d86f1174d34ee2a785510b6616c464f927b1b15036e06d8d3b256a35346a38d631ad51fee41483ad0ff6101a6b1c42b007633dc2c8924d1b8601d41d6854f0a9a15446b18b9f17422e541e1848d091e100440e87fb8f2621fc02583cd0ff5358e9268dc30972374a6a3cd4d0ece358c76091671a8d52e62a5854d0a6a2eba8b3d24d099636fa6a3c42f1a8d3b0625f94e09ac710bc926854b0a9a07cc6b14d4da49a36746d28d5d097e11046a3c54b174534ee6388c7d249a31d428e842f1a4f152c2a68bae81b7036c6334be78a3a37323fdc5af240a362a3e8c69d0813039415b40db89c6139425a854b0a9a036c20487d11ac635746b5851d21a62eba3e8ccf107523b04410889519ee163466c826d22cd10262a5854d1b5a378c6e58d73085607ce28e8bae81b733dc39f84b509ca138c0f9808d034e06bc0c380db1ac635746b58d350a3a05a4a9c40db8072164c1e080390b262074413882910a21ed43f194b903be088410b8223081210ac03a809d0ff635346a0851d01b5102669e82bf0811036e3558dcd01b6102664b8d271a1e0376174913081b737342158075080a0274204809b0ace06fc05b849901b603743e887fb82d230723e8c54317ce0b6c3fd87d083e700e42c9854f0aa209a439f8d351a9a351c6a08d3d0a3a548440e87f9105221449078dcd0ac2159c6828499092644c400484f505ba34ec93d81f3191d55062cf94b8aa7f123443f45b580aa16d41e951818d2246023cdc8570f3552fe41c94beaa7b06d40d395370269)))) (q (q (ReplayFast.packedGroup 6 0x3abe2138eae8f4f06a4181479780d21e9c3cb54b98a5e14a40aa9242a6a34d440dd54b7868e06eaa46c3d90cc544a607681ba9ccb44a47528e9d08523a7a72bce651cae10c46ff548b8066522aa44c42911851fe63fc81de860304b4180548780820782a33c04128cd518ea3187dca8fb07140545479a1d23b5421590d6a79b03b49e65467a83e362a705ce0b058238f2a30c03d03bd512e04a8a6aa88f49ec8f9829293e700041df49eb93e60c2c4f5542d80b60832a14c07f014d505e8df8302a817056c1a853f980be082a9f0c7ab00d94dbe02d936ea1d7014487552f181764bc29a8c1ab26a20a4a9e6c33f056d4ede3d28068a7531d743b58716a71f4a1410652f9a5f22bc41838b02a6df0bbc1065359808604d2227c431089d4d5e3ca83d4a6a30d0c042930ca6870d0c12c52f986160c5457552f180fa0a4a966c36d056d4a6e3308484a52f1bcc881528f81de12ca946c75d0ed61c3a926c1f51b9543ae01a806923ee230286cc8b711411bb603a86ec8f831f040824ed7a1b243ac2158ed6a47f03a415a4d19858a346204ec6052319002e005809c9857035c615520f8032095a906c28d04a9482e0a580f28e9707443a55181899246028fdc69528cd45de01c9176a3a750749c745839d7e505a156c583055946362cb918c996f070c65b51a58b2a1aca65cc2c328f12ff665c8bfca33f00f4a234d238c9a348a8bdd3f1203945c63be92f0a2cf070c97c513f858a482a85dc4d11ad533ae2db8cea993303b464c4c8d8b3e3232567c593159d40e601c94608e330e2438c4c1f8b1a307a760c0bf27f13ad605c93429bdf070c9944de7870a474a6c5c59f1b15378e3c783a4997f04a465f4ddd86ca4b523fdc0330ff5374e29c94b89b9f08749db4dcb824253ea6e1c65529fd36fe02094b6919b0dc49ab43a9875223326d7c2732799369627194289b2f11fc9b74d938a9a44fa6c5c041077d361e00a801724e136062c888c09afb167c26c8c8c9aef181c11e4d6d89a60f026b5c59b0781359e98682529ac7038408b4d598dca4ea26a6c5b70b721dda69dc24126b1349e03e8079052d348624d8d1b82a214b2689c1c5251d34363b587650d5249c2685c1a90342060a675c60f0b421622664c059037532fe0fd830099773fec71680c91d1532de1c891eb11912e9e06b8ba6994b329416082d920a5329679182c31df5328e85d82c32071326e9259119041932660d781ad192f4cfc15b4c9583a20ecc2e391e297b7151c5ed4c9386aa0d6451c42db853e0b6a647c6590b11114605b84750c961142646c0412a69322e03e8258990f1d743b2874099071dfc3874c318f1654021ffc79510fe0ffca634c2b8d260a923cdd53b0f35308e272951a982f0f2c1fa4c1189ea50f2605c17f00fa09bc9c84c0181ae0b049344bf58a9e15345f8c69b09652fb634e9194974f00f48bd81e0956b487c0824a8fa85a2ce2545c51d29e6483a494c00107811e6e9a8879a917f22bc3fcd20d117d1f3e2388abe8f3f531c41887e08f37153c2a88cd524f6322a305c3730e89182607281168b5f16ac88744018446164c166947d0012344a0f9c17f272107be2d985b11252088c30485b10b6607bc30582c10b5e16cc2d88401192a07bc30586090ab6172c06d951b03e600cc15f879b0ff209743f081de83df06d40d3813b036a069c96685b10b66156c2d785cb01b6546c0f781f30f9e00cc3cf8ba722620ba464a87f90fc2077c12e826b0f351fe62d787ab15151e7e2e580330b6616c43cf8a8f0c12156c2b185af0de21fe40ef95290fbd1fe616a825d0ff1182e2a78551156918262d885b30c12182a567c22303c11bdea1981e08c1316cc2d886f70c122e9a37bd53b0ded2b2e01e81028def1bdc54785b10b66156c64f822312512a3e2d885b315962a3c5d34acb899a34ea547c4b50b6216cc9268a8f096e34ea55acd0d24f63232547c54f0aa2326493d8d80951735f490249298a9e1544605927b17e1182635585b10b661d7c3b685cb0c111fe6a8d80db03e633543cdc0430a9e154493d9205191e00646b646098e1e512c30545658446308a0f7c1ef156a546c06d8cf70a9a16bc2b2855b0b6616c45d381f328ea1e6c3048c95191a4814025801919062fc40198c230fb21f8441287f9190e01dc3c980df193254dca888d0b0ded1fe60218767035e1854139825922d605fc1a6460999ee10062a7855124f616c466a41f38a9e1544a8441ef81b633dc2a7855103de16cc2d8950919ee07bc2d98ab50b622e9c2d7951b0ebe1db402184010c1209d40bf870f03e632549f092048c13164c3b381af069e4eac1748c95190e323c902825f05aa012c6418bf103ba00cca464401808608ee13981f180fa029a0f7ccf72a362ad406d81ef18be08ec65282170a9a51d46d795271b9e0ebc2c98c2b0066014403587a50f4e1fe43ed81f1276e077c14082dd04ba2da49e6868d080232fa11dc54d28ea36bca938dcf075e33dc2c981e505d208ec5d38b69197e1a34306887f18561e941118033290507be55a875f0eda07bc38781f3aa360ba49d585510a9e49ec3b381af03e60d3c30482750faf05fc054460981b633dc5f68609188d07cea8d82e9275615442a7927b01b633dc19e823b188e07cc304c2230066522462a423b85d22da42be827319264f320f7d51b156a) (q (ReplayFast.packedGroup 6 0x63496945eda6764d0440687f28bc317842f691e28f371e6c67b52ef839a0e4e3c487a0820f1df497783928203041c0028100ac4b16842ba8611240617f2b11c1a322dd05a60b281691dc1585e1d99616ac4313749b2561f9d1e09847b84d6d806235b2b0ec6751bfd56463bc9590aa6f1b74a9b520d8c32483285dc03521752b3e0198acea073166481c561b8e4a4b3aa9cc6dd2a710c063728300a7f3171c9fc53c786e64f1a3abc5490ead3aceada8eb29d3f10f42118e9eac333ecc7d184431cf9585e2df8588a1c3461c1dd4ecba19a3b2c21590e09d4311042198ea0a5cf56ec37a86f9203d44e621984211f993e06b01913904c23a42763d2e71f020984763561589a2134c77a4a9f943e2a7c1ac8aa4ab8b185c20a4a2b95f657145155613a6ca3f3ab08d011042e3cf2b07c5a10c85431626684cb218958363b2876b0a1a582e0d4852c9ef321cc4104c898a6e2f32594c2611ef12c9e2cf8041191128be5938b2906b228baa36c04128d94a662cd803f09ba4a6435d5609887611047e747cf95a21f3c55b5607ac0e3bd426b8ee2ac0f136c26c8fda9d9b098445f4e799cf23b327c0d2e71f0157e60e095f69eb357e4186831916e9385670a8223042a3d62b02c5c1041157feaff95c2abef57dcae14f499e92387a973c26325cd580e13191389f0b40741118e329d9b3e141308eccac0316fc22b8662abff4af4adc55fd955628841b28a70abf757dc96955f997260c445b355f7a57a19b2a4fc077293d57d625e84cf21f13c9e26a84cd09763c9a731d28729ad385670a82171cc539c610a8e709bff16a4aa64df39be6085c6ff5365aa82167c0209364abe70c641888aeaabe3087c70655ef8ce60fe2934c0d9098e49a2af6d5412612362aaf5c3dd07e1441601980672356078a722c59d2041385e2c991049c1f57ac70782210426385a707ce0f1c8957ae10f8f49844608547a455e98b2616642cf90d6abcf170410555e5a04213747794e0f842e383aaf1c5b32bc3085c99c55df8b3a167c7ed55dd8d261ae27a0cf6d04c6404a724cf411c9238c27a0c223042a3d02aedc2211c6152d67738eef1dc631e47754f4d802652d2724c223042e3832708cf4d1c92085c7084f4d842a088c7a655d99c5a085479e55d7a002098c7b455d59ee2097c7e24f559c5a088c8084e139c26088c10a8f549cf3098c73c55d3851a55eaae8c45d01593ce602980511e714b6e13692da93d71a9c4f555cf8b3207829a6c60704ce01cc9a6809aab8f09b474352c5ab8e4b12ae6cf7104c64072ae5c423086a3f32ae4c2631ec5571e135825f1ee54b167b082631f8d42063be92c525a93a967528425210157161ac836515e902ae00a80230155570e3be8398ab833a2c7e98fef0856519e2cf9466ab7f3a3c3798e929973035c65c466d8efa19b2aded00f1fa63fbc63c9004ab773eb480886f3202956e63be8668ab6f4af496947518ea20ceaaadd2752ab64912adac3b307620fd2ad9c3b307620fc2a46c0e70d511ff62df948c85b71ff416d5549aa725522acbc75d238143960d481b101164502869c7730ee2186412d9597010206ea860c0f5027142fe767843121c93ab675690bf21a6111422090c093ff0ac401089feab63074c13b55af834247024ffc2b1003627faad6c4731789439e45e90e69e470b4c791558f8c821622951c7730ee2563c951820e93ff031489449f587b235624f5c0f1096127a64f489eb13fd27a64fa8315061e27a24fac9f516c556ae1e483f0ab5311f42a9554b8ed6552c64755a781ce139aad2c01500460292ad1c48507e156861ee8060ab3f13843545471801e51c2aced4b3056d44a63b9877101d244a2acdc247011556663be8394ab2f0214ac65595853e2daaac9c77b0729414e15f905296f740c416190a6969716fc1f24a478d3a0ad251dca3b16962dec1ae8a46ab231dec5c851af806646ba8d6c033235a076aac7c05b2ae9563630c825aa6d315ac9b4556f8d3a55baac5c1d304f556269dd81349d673acc2df83f4ab0f1704117556797222e242388b84a6d315b43314b438d92321a520c1c106c6559c9b4816a9477290451d8359168529061b18355148155d63b987650ee21d74aba55858c2e1062ac1c07b00f206eaac0c04501454d463b98771051a0a3c9a8518f8ee61dc4ab69501231d55fe0078011018955f6076833f056155ee30c8256aaf3039c642539f853e4e7aabbc085037555d6925820eaae70adc1815571876e0ec4273556faa8613b2ab6c61904a94ed60e981d103aa4ed2ab5c65b0cbe1dac1db95431d7e07441815569901a205aab3c1c106c60e52ab2c1d10455558e25286a8aac3120c342555f8aee15f43314a27944e28941ac8ade944f0d8c1aa8a26aabb0bfc17e81290415556e0ab8256aab3067c1d155578eca1d743608740aaab115c285555383a2075417e4c338c3230caaa8d1bf22f9553e2db85fcaa9b183c321554b87b254da647c65d191d55262c49547876e0ecc2825545825a0c0c8be954383aa0edc3538588aa7f0c54531553b8d361b2aa9cc49d245954de24e8504aa6b12748be4559839a1562a90c321041d542606281baaa03020412b54ff867a09520e7c1cf0ab153ee09683029cc310c473054f390fe1e92986c11b09f14bc6978930c910b0e0c44254e198fa01a2a6fc19f0a59) (ReplayFast.packedGroup 6 0x269c9b080a490ab12d42758dbd2d7e216c3f187fb159e097416a87d71a89212e3ca885128d65afc6bf447b880a33ec67f85491412351c25a84e1242610ec42a96bf181e36f40648c3b08f6212c433539b8c22184c29452139ba2370461d8a0fad725afa504c40519f6484c2e58cff2736282425a8c1b141e30ec6e84a0f90da1f8cb678c7a9413172c2028cfb24264e6c67f946d28a228240648097182a2fbc61d88af0fc621b2504c54714120f645074a098a922822a36ccff0a8e51b4a288b9ea8db15241ec8b9528a331ec26a8dd0a7370ec40e48cff0a92151c237843b12fe4dac5cf966117294dae26684db18ed25fe2a485450a8e13ac9b5897f17562e5c5d4855307b612849cd937d8c2616229b5c5490a8a0f6424d8b98a427172c23783f697bb1f8cb674a4d8876316a202cccd080a33fc2c796d31bc1101667f8405149a10dc2198c570b1e2f742688dd097bb09d412e8d4b05aa51b2526ccff0b1e5b42424c03b2d5e20d41df4405880a10cc677484790b222c2202c5cb039233fc2a4854708de4dac202847b08f21994321954d0c2621240548847012629249be8a4c909315149b0961b175d211e2c796cb18a510162c796cb0a92151442388491052207c1df802d000600ec2028d9f2852314a5e4c5490a8a01dc306840a912715242a2854717a60f645e045178a2e1f82427c5750c851506b5896a70a750e4e11186670a9211e4424884f1126223c2ea85610c51072690985a50b5211bc67486852d8a33fc37892132daa199c2a085a50ad615242a3846f03922f64b308bc4839301141fb8bc9251a0e4c3c481a303921c3c05294710db201fca284bc98a92151c5e4966117b95b5e3ca946b1b09145e4358516adab16a467d54e58de2151c28b4c3b8a8e53922a0c5a90a82199c67d4541987616a42c585492daa11e4427888f0a8230946ec82230de2176a2a0c54908f2213443a815f0a815b5667d843d0872315a2a0c5452daa150462b55cf8de2145a61dc5a90b165b5c62d8667078a30ec0238c2d17d60b6411196d9159d30ee62d866718762fac01982232b9e5b663ed88890bb61bc46294c3b85b230b4161811701ca30eab6bc5a919f65b562a48667087a09b423c884911261572b62d2130b4a33d2699d2111a6546168c2840aa6d715242a38b0926d62c126a7c2211a9d484e6668cff2d8a484ab69c43309ae5b2c1dd881f109237642a484350cce11e2b62c58b2da610cc0208dd10a8e134437896c507815b4e2c596d1ad9633a2b67c2d9159d5b364168795107220742028003077d5b2e2a384d10de20eecb62d51d0a215abe2a485452d5d484e67f8cf50b425b1490956c189ba0b6408052138b165b2c01a88c124265b02b65cc250082484ab62d6c52d931344b63c4d71ba15b16411887519f610d4677853b8a8a14eab60c4332d815b0e26283c125565afab60cde10b42377ab5fc5450a8e1a4424956bd8a26014c431879507a15aee2a384bd0a265aacb5cc85110c55adea3585172d6b21a441756b380f201fc8af56b18a9215143028402a8d715242a3946aad5f01d420256ad82ca14f2b55c5450a8e036424a56a9880a5a9e4148870ad4b1b6491656a380a60f4242ac54510aa21cc29d56718a9259c2b50c01b03f60ac2b4fc6dd0fa55a760178068ad3720cc3ca87e3110e1fec3138ddaad331e2492a569788ea2d52b4ac6bd0d86323ab49c38b0db61dda97fc63725fd5a4604494d0a827504c2aa568f839a1552b46c5e90bba1622a50c01329415a2e00a8023014d446688c820ead135a244eb809913755a2604a809714493a6e1618e9aad0f1b842855685876e127c93f5683868a4db28b7c65722de59d6b3a8294ad034cfc15954378b3a50da78fcf2d1e32109c78f567f803202ec106916eacfb09bc054567ba0323fc42188e8c8d471a8c34f8776acf31b743bb86a30a1959dea6b863301760a5ab3ac0bb04b159c66c5967108f159ce2de820cace3212c410566f8d321a5c3bb50e783861dec8738398acdb1c9c1a855899352269cac4558f8f0e46a29ffc6d70daa1622849c6392b1d42360e193fea0eb423484984c520e904b6372812cacd70c948cb56698db21c3ab33c6d92ccb0f6490e81b108d5598e2fa94fca7ff4ffc067566187b20fdab2ec5e32cb9597e3628c82acbb17bc8f1565b8efe1d026f3c3d927b11fbe2e88779016a47543f78de6acb31d4c33756579996339c6768cc5099644d2b2ac769284e05fc3a356538d7a320ab28c4df079112a636c850a80df12a4298406d80de0004036564f8f1256a2b26d0152036132c7ed564b8b861ddab24c0c91d25591e9148182ac8b043c084838d24fe06ec0a6931aac87074414d5641838657ea5f8c4f117e213a2b1fc321225958f60e18396ac774ffc0665639807a078407ed17901f958de34d84aaa26b44d4b1b8ae706aa2bdab1bc36106ae2cfa89acafd226a2d1ab1ad6071faa406c26e8eeeac6713647e8563188ea508286cd0d90cdd58be7ea9007098e3bbab16c61b082958ae1bb9326ac5338bc2168e26ac4f1d943ac8682aaa31d943ac85e10d05505e2ef85eb23c54626aa89188825b04b46ac917d27f2505a9a0c7590ec61c3a408c7650eb21a1a3f9c5e90bba478a143c121060506361ab82390efa19340c6828703220654408418d8fe247a4401880f0676))) (q (ReplayFast.packedGroup 6 0x29362a2854717a61c944d389a9096a150c3a38bdb0b4e10345d58a4d14b614e46a58be5280a2e0c1ae8b5c97cb12d4a9d4a4d8e4a1d1c2d381511b261a6c6148589191e06140d181a52c9611aa426c5450a8e2f4c39280e308de1cfc5ed8bab282616ac940884d149a37825edd4b90d36314a425c4a5096a038c2a285430a8e4c145e989a9134e2f6c4258a5b16ba03ec39296950d7a1b0cb2a94b9185210345f2964eacab1c94b4a86bd0d8645b4a5c81ad081a593e0c58776832f065c3a78305148203245f74a1382b61cc41a6484ba60a12942a3854301c612d42a28bd31352269c5ed81c502a21c94b4a86c32c36364c2068c29031606140c187770e7e5952252c46f094a068c0d8884b14261e842a28be12b131b6490e4a13894a06c425a80e308de1ba41ec9671265a4872425c4a52b121434b27846f1426119420686e10db206dc2a180e32cde599442596718b56168c1f75665896a038c5d485730d95598645e86fa97530ed4071846f28da2ea2b27d58908de12942868b7314271d8c27f8a128a1b06dc0d8854308de1ddc1ec850d0a4a1192ac4c4a503621dac231850aa8db224c2d59413a82651b2a9bc9d108ee2b42a36cd69086a3782a09c433087235c29f3c4352ce14df632e83e308d5282634d922c91270ed42d3937c894b11bc25283d908d5212e1da869b0b12154c4c2441381c6169c2d584131b56107c6b844a58ed64e32209c423086a356a201c75d0eb659920e4c5f50d11038e6508cff01c6504c07184030a8e072420983d909ce2f2a209c46f01c60fc20e4c0e308de0fc41db8403112607242a3846f07b20f741ed89a7179612846478589081a457c0d181b1017a5622071c403112607242a3846f0762104c07184a507b20f744d38bcb094612841e3802b191e103c05e915e894b0ec42a384a5134e2f2c25184a1078e323c909846b081e212a252c4a50936267c5d440e38826100c44980e3039233fc2a4854708de4f9c1f4946d182a36f45048d84a8db151c23784030392038c449841319fe4f9c1f4854928da214cb5f8c0f2d7a35faa36c547082651464328512a7cf0ec42a38dd707ee371cb5d83d907ba0f6c63f89a71786011c629852d081e539265ac3d9271a1dac232441399fe072425a946d0791100ea9b93e72d4e0fa42a481c901c6224c2a38bbd132e2664209964f177233fc2a28bc32cc212942c485ff28a2361460a8d9f00a60f44416883908062f242118cb50c2a3762a28c5490392224c2a38bbd132e26649f384132c9e2ee467f84cd28a25ae602383c8ad4f15240e480e31126151c5de899713324f9c209964f177233fc6eb9667899a377ab30c5310352141c1f48dd70976371ab27c49b078e2f541ef8bc30a51104e9f385491332265c2a38bbd112607242098bb909360f1c5ea83e107be2f0c296808729cb05540154413a7ce15244cc89970a8e2ef444980e3039233fc23794e51bae0fdc25d83e107be104c6e354e583924f9c25a85491332265c2a38bbd112633fca729537293a104aa9bc5470a9249dc5de54e5a7ce0fa42a48547297a2ef2209c4a7094a1624209802b28db011c9b5d36b28a14f9e2a4889319fe4f9c5dc9413a826134423d5413ad8e35929f3c5490a8e2ef424d84e6a28754e42c44bd5893654dc9f385070ec61b840d491430b12104c2984ba9991e1194235840d03625a1c2c44b3188f63592509c1ab08be14c2449c5490a8a151c2378b3114262f4c5e0889316e7141c28281b10ed611aa509d4130a8e15145b9878d17aa2ea423b8a12a8272cc4916846f0eb6154a650c46f2d1d32463c195a896e7151c2a285492b522eea598c46f2d1e15144d685491782151c5e983b7039211bc4498d5927b22dcc5989413179a127caa5846508d606c404180c12d0e487450b841b0056083c3ad8baf08ee184c1e38bdf0d0217e456681e7192210d465054138a8a11bc67f8baf28262f7c23b8a16a82715242a28bc10a8e2f4c32a966717c21ac45af539788ca119c3b581b10a194e2e23b8984a427119423387652715314e294852b0eca4e5a627c1ab08cd30b66ad84331b452fae20f84211ad12f0e394872d0b112efe2ce84c105aa52aa504c0532d7e26aea4783d0932b166cb614991810e106a22ec76b08ba14324bfc5b90dba162242ac7810d0d213621c843d0792011462b4479808a0e4e03f80a481c733fc07186670726152442a8479109a21a4a72485581c610e4677439381c60e4c21c8dd08727305467f80e30b1e0e4a3ccc5490a8a5b3223dc4cd1ad11016a358c0881c733fc2c781c9080a33ec23d80e307924dfc6a3802d18a630b45f582d904461bc426a879900d60024a20484b818200aa071c4b50762072467f846f10aa1bc461d886310a25afc4c884eb189e212c0238995273626ac1ee83d907b625fc2c48729239e14a40718087005526ae4d591df0a5214ac3b181a90a11264667f84b510aa30ec43687e30de2172c0e4846f09c2264461696cf17d526461d8804507ee26444ca84a30942126c4d583dd191e5acc01549ab8a92151c5df92ef177926562a4854528ea224c2a9875d0f12504c5e149918a9215144bf83d9093626524bfc5490a8e26444d3964f135521561d885cb039233fc2a3846f1ba2314c60a804507ee2154270897f0842367ca3a807f29ae128c24d83dd0056) (q (ReplayFast.packedGroup 6 0x12d4823408fa07e12d421e8431088a410481b808f09be412482890610c3e3ddc13383e72086411e02985952099023e8278f95011e111482b408fa06e40fc222800d81b20ebc25a803707ce410c02984f5208e158c1ea88330f8e1eb400680ff011e019a823c0d9006e014c27a8497208e216a827c43d1f2541062228e3b088a10c421e904120a240fc25a904920aa106426f906108a61654821805304da413616c94f5220a1f8404a87c50201410681f84b5087a10c422280d92092414420d84190a36112c2298e3b2086415c4d5c05309ea26ac24a503f887a10c42229037207e004c0698021079215b42d585a520a2410483084d505b245da820d04120b1411e3e387ad01fe0254033503fa07e40dc21e844520ae413482a924309e6411a826d051208e13d41f39042a08b163492184f32089411e828859907da0f9c82e9045a086088cb4d9444a07f40dc21e8431088a15f42b783c90022411ca4584d5097a41441f3904507da40fc82e5045a08a1a6c826503f8afa1064225903f0d36418281fc58d207e088cb4d94c6a08f10f421895f1209e41062c683e72082411c11184192d36112ca6355f1a09e0fb482c548b887a1114a45905107da4172a45d0370b1a00dc13687fb04461f84a4587c50f560254035800901fd40de2228e3a9df30b0c16a82d91df13c0e78182c105a640da781cf0f057e3c0aabbc1f50531539e0d881a3022604d2a72c6db2cd552e628786fea5a34b44065546d864e5032997c1bf012a4cba96ac35925a951661c4838704ea51621d1c3770745408e14f9022a68b153c9a2545b88ea57eaa0dc5a70c8505c604c8170a8270d8c5b153e78d220364a2d539782aa128c29553858b560f22336c59d29cd06467af8f8906663e82068c6270cd9032e065819101a14df63bc8813102a22dc45196590dfd4dc626784cd1de94c4e05b9630a2a710a48a943a18f1e0e82982c72724354a461bb940c84a7094c04095768427084c10a8e1ea4cb57c479952138aea15f415b955c844f17441134d218c26106a2f8c5e50be21622650c1d31f0224ca62cc5750ada17f2629c5790ae217f2616c57b0ae617f25f5c1d32c852f6e8be913a97ab35649fc8300978b0e343c686570eed2ea69388682934f16646f69038933f16cc2ea485d8c0e18c20b4c1691cd2059c73f484d80e61e4a402d38511811eee27a94448def167437b94aa8d8f01f40f946bf808a0292298d1550479149e2c982230ff64cdca6044a7839a04d222fc78f0d050b6e16d880488bb02d43dd441390de21721f0c6c70d7e16220cbc38d0cbe1dda0acd2710d11038e650845d01c615242a38bbd0826149c1f083df032e0564091845f0a121a5c36c944c88bf151c2a4845d177a038c209852707be065c1f081590d3651342a4845d032e17d45e28a0d08ee2e6a0acc5490a8a2f044cc89971786151c5de849b1332265c2968159277648a20cbc45d0a9215145e08547177a14c436c93130a9211742a38bbd0a621b642a28bc108be11bc91684a7032e0fe40238116832f152422e8bb90a8e152422e8bbd0246117c529813502722d540e580fb1712065c50645318a8e152422e8bbd0826038c426853103521b2c34d86970a1114c6209845d0a9215145e08999132e151c5de852707be2f0c4d38531133e004442680e326e210624d3c0e3109a104ca9d499f909a104c23783c907f12136209845d0a9215145e08999132e151c5de852707be2f0c1f0846f09360fe41e3852d10970564a72452788ba15242a38bbd01c6149c34d86970a09149e22e8549082626644cb8547177a15145e080e30a4e212c09184a90d95212e1e38bd48a4f11bc1f8450d8d361a5c91644a582464a7222fc45f0826152422e8999132e151c5de85451782129402283c91a422f541ef8bc2894b038c22f92b50a9211742a28bc108c30544252445f81c611742a485451782212c0a884131332265c2a38bbd08c22e6ca09845f0e7e44bc93244a5838a060a230c0e308ba15242a28bc110960544209854908ba26644cb85451782038c5cd941317d6117c2ba91df1859117e5e188930a5d104e20980e30b46169c2d5856d08ba15248ef845f1736038c2d385ab1099117e62d8c591882199c9f3441388ba15242098b9a88bb117422f846f0805117e2a3845f08ba2eac3c08bda88bf1e0c22ec9a707b2269c071846f08ba1a6c5b9445d88de1514982845d135e26b44d384a5179a1184647846b0362117c0718b732d0e137c4499413175d1186071846f2ce1117e982854508ba26b44d789a701c611bc230845f272e119434d8c8e88c315142098bae88bf0f644d3445d934e11bc22e83d9242511764d39305094a038c2a1845d035606dc230845f2cde14343b186e10a5a126c4cf8ba917451176392846f134e4df41da9305094a038c2a1845d07b211acb06849b0a4e267c5d1946d17c9117634d852d035206b422e966e934f4c1425280e30a8a151c2378bd31352269c5e586c10e4a1b246479399081a162462983db08d5314e2a393051352269c2528bcb01c61b24360854517a611bc3928c8f273210342c48543035606dc22f852d1a9a137c1f74be597861624206852e949b506c01e9290894b11bc2a984a4909b10f421b8d7090971a6434d8d1a894b129442586e9096a038c237884d14992f6e5ec84771429) (ReplayFast.packedGroup 6 0x26c4287891b1342239c2ac831726165a3c4d189a512ee11f4a8c898e91c7045c1d883b70af3442c78b84bd2191007e6f694011352500447193a502be23fc1d883b7135e255424496eb1242007c19294e524fa073c1899133211d007e490801f0af20edc1068e4d1eae085472f4e4d87620edc2658f4f042a39326f6c8e31bda26c2758c64b28b537b6629850f136f155c4db4c538aae2682471c3b1076e238a4d8c5571351267625b8f1293273e8c7d384291f652636a338fa29317595426884b921210a9e34a82a68303071492b81809307488c92245198a3254741de4981865a04e2437c77d0cdd2106325864d13325ba44a24757a15a12e4851452188ee4cba27bc3fd070a3ad432780b910821d5c43784f70a4125f610a8e1c82df07040a2816e92bb087c64f495b9eda0984745493f8082167c21394ad17cd1fae2cf948685fb1b6c17e42a781be0ccc15387eb244d245e2cf952291c7044427443b5a19e0ed485e84311d61147e765851f217a10bc75848d5a30614a21dac4290769161e01985991bda077a28fc42708823af21dac4431d7907a619082b4804b0ec41d995b307ea00940f48e2d0a3e0ec47e980350422007c2bc821f042a3eb479e83b529863e5a28fc67b11c6245c80943b5876e401434a83b11fa615e462991d90dd2405426282e5858648aa0f4c3b52b6607a4241898683d30ed401296e504220ecc1d883f50b9656cc2378c5313162354618858712b625dc79e830d03d2079cb74847d128900961d983b107ea56cc1728025076a147a492c59f03bd0ed61d883b51fa63fbc213900e8a3f17ec2e5846f130e263423e8779124a25f42a4893f129a260c28f930b12ed147e1da83b706fe40147f7851f22b924fe326864b127e5ba44be49258d9a1b3caa38980922f0ec41da8fd308523fba486d199078100961d983b107ea0b942fc95b3131600941d88017076a26d423e899d1fa63fbc21583fd1d1626c49d280a49213165c133862d230e23021d3c7630eb21c4a172c3b307620fd4ad982e5074e314c618897711aa2434183890891ab0ecc1d883f518a656cc77c94e5090a5ba493e43a7874e56ca172c2e5074f120c49042e58b96314c4928c3112ee235423e892083d31df41d381c32a32570c4be899312ba204c40a811b0da6217c3ff88a309f613e417382e50cde19ac2da81e90d2a180431287d491ab245ca8c88d49df30484192928a9da7023475dc6232c05269648d89a30ba22692757cef91e053a6e0518f809ce30bc41064935844639c21d0c7852475073e4bb83a1126a073c4764935add20ec41d9930b2b450e864bb9215074124564db877913690e864bb8025002e02941d0457f9d363b4a2b8cf990586406a1d0d6f32dda5ba42b8857f07620ed448a894d0742190c1bb9219090a24d448180951d763abc76243a18f0a007c2bc863f2de25bdc1b6955907424cf4a619622adef00a400f80250afe15e48b7825902ba083495781a3037206c41d282f123615bc631f80250afe1c9c39b82592de24cf24a6c3b5076e538a49ac473133124564a696ed122a58ac0eb8934ade70ec41da8ead2dda5bccb7ac37704fd5bce48a893503ae2532b78c1a3255d5bbe7ae82611cf555663c2836d2ab24912b76c78525d95bae2fd95b492ef155c4bb55718d8a55c2b74c66107660ed4061846cadcf43d486684c521fd5b961d983b729794e960a893a491ff5b9447f51178186445ab72d31913415b8e2b585770bba2ea2a9fc325259129d6534953f14e94f760e293dcadc3072c3c7831d07495b7e84582c7214d5b762d396d2adb7114ca6b56d9863a49baacdc1572b355b5630786110eed5426ac19508a83f167ca0f554587be1b94aa24f2b8cae57ea77ecf2b05863bf2b69cebf0b12185414b54b785ea52dab68c73909e15b3636d9402ad9711a45ed56c5a7425614b6256c7ac560cbab62c63305294b7e3c492dead87049c95356a78efe1c5ab4dc69b096159c604080830c4159ae35e86c30b11507e020941f07814a5e94b91009e1f0714b2281369e133c24b358f0509a23c3ab35c4d309aa428ab32d3a10c6559661c680bb010e06eab2ad073097641eab27c5c30db20f92a7ac61529e9590e2398b88a08715f4821514387660f7c8a1563188e62afab06c03f077d57ee3c08688abe309fc03e8278aa531d6c3b58688a9f718fc13c54f58ad209540408298993f167c64f4ab5807e110426c8ab5077d53a67fd8fff0de2400aa45c65516954cb68018ffb09a23f3a953c6d90a1145de2de9054a0bb18541398c8a966f0c4459b50598f024a8282ac1212859413e9538100a09b09ac1348e90a0931b94a7d50479f3e0b0477a504583964b22821c2451da1086e2d9821a8433014410c449180a60ebc3ca8793092251125edcbdb24f54106a749444a07f11540565037864251fa10cc21900d53bfe2f493fe9c7731f4a4144978b464cb21eac20d22b6015c14b400d88863e3421e844520a20f5400684451dfd0f561f684970796111495a804720c238ec82e90570b2a023c82a84e101ce0f242b79044811f13d42d886f109761a44047800907aa54a4417400d801a125e82783e71f1d023e348859509ea1bc424b885111561aca006d03f087a1114828808f20c2137c71d9057001a4152047c4451c7611140478431209202247bb8267207e))))) (q (q (q (ReplayFast.packedGroup 6 0x212e00b884a82b3005c0ac5207802e55428fdc01726a9178600b85e0a3c7005cb2e47f3802e1fca8e9c01727fd472e00b9644a333005cb4a518f802e505a8c1c0172d19453600b92fea283005c9ba50e5802e439289cc01726b944ce00b954a991f005c6474d0d802e3432675c01719d5439e00b9418a1b3005c8e94583802e160a867c0172635432e00b93baa193005c8e54ebf802e3afa422c0171089430e00b914ca17b005c94450ad802e49c2768c0171da11d2e00b874a918b005c4625091802e481a0c5c0170315411600b91e2824b005c0925023802e4502015c0170055162600b8588880711f420195a89eef00f44aac69312a93cbe2e8937c9e27079c7974eb58eca1a2249cc56f1271393e0e18398928b13344a2493f897e24fa437c64d10dd212621588489b731c943a04d4f8b26353a481d35112050ab62c282ac924b01044924db78cae55da336c0390cd936d63c791a89b670c748224db18386570a5e2c54b178901be0aa806e9b331b54b2946d380fa1b4a639c0e318e5337e0718cde9abf038c6af4c0d81c63032688c0e31b6d331e0718db49963038c6884c8981c632c2625c0e31895314e0718db892f3038c6cc496f81c636c24b4c0e31b65251e00b8281015e49fa49cc5772add24be18292e6920718648c742ad8dbe0ab23d1c539191118a626a95f48a47170495143378182568219ad261288d046608c80ab06f63dda08cc0ab06f607549e3811903ae0a12170c5970c510a160578947047224aa08cc1d103a63cbc10a8e1a815702bc0e98903125e4d1c08c80ab050a3e1c49d8c5302310a1608c81d329f602ac2c080230832586c4818933126e24e41fe8fba823302ac90a8118850705249ca411983a6046413c862304ee0a0c055931911d50a0e05582830386148a141c1d112063cd40e98f61011a02ac14182850efa148a142c0ab263226ca141c0af05060a1448180ab05c225e48b3846f26c226ca170c0ab247211bc23b9361130904664818e4f12d224bc057838503aa07440e988d7127a24c405a864d03861df49698f611e6a331c4078335066e1e8c170888102323c4c4964969925e240c05781d3268d24be0ea81d324ea25a449789032d163ad24b4c1d304f207540e99275015625a446e8903015e188c31f896f242a193423b964112cd3e1e24093609eef4c6449d4f0384be39ca481c0ab242a240a76bc477012e189c91c490381564c640ea81d324ea25ac481835512a1240e0558523a63225d2055c557120624ec0ea81d324ea148c0558eb49d3702544994e5f86aa0c1c8114e4f83aa3e2a69fc0e31a7d23de47b8f349bcb10b47274beb8d2a37948fd494183aa0744b6c48f7842a3882471c08d1cbd220e2e8866e8a47148c441892f06ce23da441c35b06ba23ca291c92b128e0d7c47a44a9824612a21c1c1d11c910d4612e802303a6005474d42e383a2238a057c0af12822fac2918f57090902be291894117d6265c781891d1eae26cc325854903aa07440e9941d052623ac76b876b0eba1d9405781ab276a0d444af896b05c64bb44ba42e3870607540e881d30efa070c7c98f691e760cd4170c33705c20b8c4414f5783a2074c8e14f03928207440e991c31e053d3eb36837c9e271b341814f038a4607444d98ed723c13be605b908c9daf148c475852312822fac23a89969d9756e495e95149be70c642e888fe926b24d46f94eb183863ac2761c47108ee23925f5c0c30cc22faa650d58b1941148e4a0941d03a2074c14981a32b2d104e20985228f83035c3e04ebd8b0215cc32181d32d163e02755c1d31f012ca65948eaa9d6f0b040b54eb583a64f5a72fc6232b15393631f95a52b1537b685b82c3206534de0ea81d306e249d24a0c5571281238e19688e298a7074ca7d4ac9985a383a48ac15b122926de3309584936b005c36287632cba320a4d8c64b11fd26be03f92f6935319d433e966e934b2b2456149a38b66164c10b85d68f3b00fc3ce49a19dda4dc47774999842e467a4c7cff920064884774479d8f3a0f024c3c98722723fc420f8fd4930f3fb47fe84271f9d25de97b92a492db4d640524961a2463f224aac2c3286d253601a918c928b134425d90c89243133426584b7219505a60b49278923707040df89fc922b07540e9873106a1240ead295b091ff1df4a8b48ed8f0e51ea369c26f2d05073e36981ce8913122467248e78f0e17dc38848e38bf608ca442c093047239ca109c21324c921063b2874489ef1ac418a90e6876f00d468f43b3a032454c7f843b18ec61d120b8c1450a6e0d940b8439f9dae3b0c86184311d6d073e244930c82df163c69b88b480533ddc1618f86804b3d7c1318fb2803f3d7c1308e7c802f0094b72816f2ae205bcb4c89a1003e240c0148017129a26bc29a88e282df05bc2ab895482df26c44db850f18a605bc4d889b70d9e151c00f83b1076e139c2ab86ab120625344d795b50b9617e44da89151082073c4bb81c106c60c54b309592839f072c19391c9073e25841a9836d110a25b20b7c9b1136e1b3c00f83b1076e239c27384e90aae1aac07a89031242253418b816f039e25141d989b5122a56cc42085d10df611bc86c43b3929a26bc1d883b307e2007c48188ed037e05144d8846f08fe261c4cc853709ed05be4d7831703820d8cac988170f9a05bc29b898691cf) (ReplayFast.packedGroup 6 0x4c6cb36846f033e15544a841c9815e02ac1b98285242e255c7c389508233031c08c895701560ddc4a4837b11ea0b7c4a5411981560dec72640c7818e156447580c70ab21f2448e8351027e031c23f88dd0caa0724343811911ca032446b41198156008c00a82750232028a0e4c1c90f92031c1a881d503a21d6c3c7828705c5072609f80c70caa1e1c23f81c88f93031c0e887918bf208ba357c4451fb11a3e32a847f26010ff675382c31d290dd616c8ef685bf1df40558353015e11dc133c09522cd031e063826705be1f2446942df83a208bc06388ef05be0c14055835304ce23c419388df2a2a20544518813116e203c1a883fd04221de4057864d0b96235c765886f01c60c8418288f1119e02bc1c288db0da207b444086fb00da180c34786af29e50b7e06382672aca074456488d284cf031c1a880af03aa496c46d83fd05be079c401832d11a5031e0ea81d104ce031c1ba896524de0c843e4892686eb099c09f81d503a20dd4090926f06060c843ad8c2d070656a448e437586ea0d44063826701560d4c05781d112b2258c17181c3062a0e4440a88a3045e21542e5886e86eb031c133894112be25040e88791185a392448540c7818e0d4405783fd03ce0dd416f8803064e244216fc3fd03aa0b7a1bac0c706a202ac1ba88e5012e02549ac837711e50dd60558023002a5a2c1ba80a491bb07543dccf930586400a063c35104ce0b7417180af07fa07ac0f3813f089607540e888d7045e08ac182885511ba172c1a888e111ca031c04a935126aa24143dc88f891cb0754471ce7b05863a4a470c0ab00460054b45837b0149215609f8c9110a92376019806b0f4a1eb43ca88270b6a362c46e82c31f1e0fa47c648dd9fd60fa47ed42e3865e2a54401426785c6099a16fc2df059e3e7a133c35118620ff40ea925b015e099c23792ef123a079c4af4267815e02d4055835311c2079c4ac89630386237432687b9277e57dca1082671259238605780b501560d4c48789230386237432687b9277e57dca108267120d0ff60ea81d107f9237618983071215235e0ea85ec900707543dbcfb505863e221a8c13f06a202ac39f873b0ae711fc8b943518f6e04fc055873f0ae60d44ad28ca12b1623cc46b80951d0e11f449d457381560dec39d87b7256e15cc75e893c8ae702ac1bc815f100602ac1bd85728f6f11bcb4787b691a31e24a0a47b788de04fc3db885593664e2c47547b78caa02ac39f88548bdb4ecc70e43fd9e620b0c7a2413f8bda0ff409f87b70bda04fc2ac898508e6265a3dbc99b08e626222f6c3fd11de156447543fd827e3b0c470847512f504fe09f80ab07fa0de4985890087fb02bc2f680b507fa04fc32680ab06a6074c3db88fd12e20decb2094211da624da401c0af016a1934055835303a625d4480964128420dec311808d1f0224ea3dbc0af0bda02d41fe813f0c9a02ac1a987b711f21df4b2094212c7a205c40692c7086223ea3dbc0af016a0ff432680ab06a6074c1bd89730efa5904a10963d0c46023440b8f81101a4b1c21889328bdb04fc1fe80ab015e2344472837906e60dec4b988dd11ae08e40c685ed0e361c7c1fd92cf11d115ce75e88d6827f4b941fe813f1006238c011815f002a028c0df80af016a25ac06687b723d2485c2b989310472259a2b9c6650ae616043218eab261624ea4b5c0931d35238e05780b501560d4c3be942126363a6a401c0ab06ee0ff43dc855712e91ee605780b50c9a02ac1a987b88fe33bd41618edc8f9330b41c147b9ac82238ca10413f9a6e02bc1fe87f1016a057c32680ab06a6008c00a80a3027e0db449896412842188c04a8ca0827f0ff43f881bf015e02d4055835301264ca4a1087b90f92008c0af8015014602ac1a981d503a60db4b36813f1d6e25223f8c15f01560d4c057802303a600541b8836d0146235c46f8ebb22e10ff62ab87f107fa34dc4b543fda5ca1fc42ab880301560d4c4cb893b12d625d448a89ad07fa2612401c7f10aae02ac1b6896a8fe3200c3f88e4d26c1200e40192e58aae23aa401c7f10aae02bc4cb893b120208e40df809326764c1c99447f181560de42ab80ab015e25cc4cb837306f625ac49d82390bda4cec1fd87f12c36200c9e989ac92e702ac1a980af12e20dcc1bd8967126208e42f6933b07f61fc4b0d880325ca25ca9b0c55713653ade75b8e7aa6bb0b3c5b1535986f202aa9aac37b01554d460578ebd127a24c432688fea68f408c09a4cc980ba332299ec5ef0bc616228ebc09523ad4cbe0ad8731280a12bc1a653258d821284273531b81264bd2986c15b26494bfe8fd8182907f022430f825687fb02dc0e18097263a0ff43a6c0cd0e9a20fc3db52e7838a4b223cdc1e5249616f43cd42db85b64eb2951c0c100554a262d184e30d361c2c365527f89c6513a93ec07f0207011405340018002002408147d58faa0f4a93cc57b0b7a16ec030802aa4e347040d093b8a4cb0dec0c44f0f8d36137c9214bf38b7a07442d1870722ea59bc30e85888bb72fcc41945d98bb6156c2ec45bf806201aa209c5bf2c95073e20981ce802f005c7875257802e5b4a91dc0172db948ae00b966aa127005c8495221802e5b8a90cc017274d3bfe00b8efea087005c82145f1802e17c21f0c01707c12f9600b8be49787005c5e1497f802e25fa5d4c0171751)) (q (ReplayFast.packedGroup 6 0x23e06d81490a96023c0da8b8516a20e8c5bf8355023615345d781a7035e15440c38d4123de122206dc14906f6036a0a4c08f0a960e8c5bf81b5170a046c5a8854d175e1d9c3af855106a2293c0e08149176a1b143a09505037105261aa837f0a9e152c5d586cf062a1decac98149101d0e8e2a5808f036a2e1408d8b510a9a2ebc06d81af0746293c1b893fd06c654c46a084898a3a34f21d1c54b011e046c2a68baf01b6069c0d7855106de061c8f781b98922339208dc54b011e046c5c281b581b61d7c0d383a28237152c0479527036a2dfc5a8854f17560dfc08d835509122ed4367877b0292203c42a83948293152c2a68baf02921c7c2a88b9b0372150c40088810676192c327823717664abc59644898ece1d7c2a7854d09121d1443d96368913152c04780db16a2549c0da8b7f02360d542a88b9b0ece1d7c3b6837b06a2293c36281c10e82188c31f8bb30c961df4acc88152cbe228c2e58668836b036c3b381af06e20d3208dc08f036a152c3b6830505fe2dac1838b5081b7023c2a58b510a9a153c08d950d01b6152c0478baf161a154424491ef17d2124628e8cd88237036c3b3875f0e82153c0d381af023612446148bf52942060a248c0db0a9615340478baf161a1244244c4890ee254c45eb477184da2ec2248c11b01b6152c2a6808f175e2c342a891ef176209ac248851d1a8234540bf82c118e9124669e8d0f02fe0b04638448998ba3144131851d1809046e2a5808f06a21b145da80db161a15342a88489023654c48f78f808913023c2a58a4f06a2138c5fa8f4d091205946334489987a30ba08dc54b011e2c3424481d7156e4c0c2a5854d011e2ebc06d8bb1161a09b452781450ece1d7c3a38b85062a1dec52082c10ee2147468740db8a96023c5868489034e06bc2a685512a0a046c06d87c9278e2dfc1ad87750d361cfc36081851a8e12423bac54b130a1dd44018b6a8eeb1dd43b381b50ebe1db4181879b2179200e2a58b0d16fe0d6c14f873f1a091f2606d811b0a96023c4c28b0d09121dd43b381b50ebe06bc3b68351149e1b0439f90bd06ce34141a6879b16fe0c0caca40db8236152c0478b0d09121d9c0dc81af01b61f4489881d7156e36dc4018a4f0e7e0d9c3e4834f1b5e30fa401c489037236dc0d381af0e7e4d4c6d7818681b715342a7950d1006046c2a685512a0a152c0478b0d149e1cfc1b38c6901b634f2401c11b034e06bc39f81848237152c0478489034e046c18288031bc62e12401c3050a961db41898315156e239c5da411b8a96023c2a68baf0ece1d7c3a288d306a62c3424481b91006063c08d837906e62e145bf83910e3e203c40093d306762cb411b92ae8237023c2a5854f1756200c08d8b6b0ece1d7c3a284890c7618d44c28b0d119e06e40da876d260636dc1908dcb197e07f41be82ff223e1622401c54b011e15345d787670ebe1d1446983530912234452788d7156e4c0c5c281c11005235e2a5808f03ae2c32468c54b011e15345d787670ebe1d14469835306f223445c248d3828a0524527837316fd234640188558386280a401c37f0a9615445cd85430722205c0ce80b714051f262a588028923153469e8d3518f23502244c08f2a361224248854b01ea2c341b388550f920c9c467c1d7156d21562a5854d175e05145d98b0d170a37740e088170f9a05ac401c09314051226401951b011e152c2a68baf0a9e2eac088951109122e8a401c08f0a96293a3e4c75f034e0e923b8c08f0a960df424882c11a2a0cf4659826316191246047854b16a112062be856f0c85036e047854b0a9a2ebc527851d02ce3502047c54b0aa2036c04787710902357421984851b3512063b88491011e036c2a5854f0aa20fa46bd83ed0902366c6d0952d18e2028c6ce84f5177a11c45ec4771884e333c24883ed08423382248c08f19b2109c667808f19b210842488ce107ce3352248c3cb01b6152c2a883ff890a0fda047c54d0aa2541c047841483df16a432140db83de15442a680db082a33620f7c5510a9a036c20a81ef084e10b43b8875f090235cc1f6868283df109c21786650f9219ec67b8c39184e33dc0f78ccf17f601141f38593006608ec66a85d519520ffc4438077092254f467243ff875a164c2ea83ff110d1f26213842f084206d46b08c4d26fe344c9bc40db8aea15f42c090bd01b515560079438827f014c09f40db8ebe023c24080db0aaa36b42138d728aab10fc2168d5c8903120421c842d1b3512066d684211b75036e2b685810afa0fb45d4408f8aea15342a8953323de105c24080192a5648142aa80db087211146238c5f189a31442ca83ed19ee023c62a40db8902317421d8dbb07da036c07a84ea8aab308c240c4811ae611146214481887e110462e43518a9615341a88a57149e14cc52e43518a9615346e987a317450b8e19286db29ca1c5c2de820b027244b48de42df89621a6c3908744850b088410f8e56839311d45e7413f89ea036428988630f2a2144a494119817a030486540c78b36135c21f918b1185028e2708d468047031c46c80c7027e02ac01181d3002a046449581c912920db41bc828511ea028c0498e72839302ac0118581071e07243be877b12ae2d8c4a886551f0e12041be88d1122a106a0e4c38f125602bc05a80ab06a607540e9963d101e47a40e488f506fa) (q (ReplayFast.packedGroup 6 0x166472253599cf600347ce41f3925607ca9aacebb05fd378e0e58de2a6a33aec97d5343836218bc14c533f8bd2177438288eaa67302149a1532981762112984c33d056615f464553079d760c0a980d28f04554b960428258a58f127c283472b8e5e1cac99e4c6798ce492295bc90523b14aa60218138a52f1de437f528f8b7a248a925c33d2376259c310521f924e1a8c2765217927a190a902c28d0455480e3b5875d0e2547de2dd9686a3df0e243bb8f7b91ce3dea8eec62112fd455e8ab913ca3731d8c8dc4dad9b5a094a8e5d1d30e1d4716309846c9d573aac8bd43458c3a0d128dcc6211d751cc6398940aa36305fc09c51ab82ee24ac4a0800f014d4646942820e868b0d1412a51898d46490a8bfc235045e40dc1fa51758f021a0a75ac7591d6945a68c4927a818b008406249a5934a2b4a8a2ca8b040d447e47889229b8b371415a51199a62068ca808575124543262c99638a17318d43c0863b0e6e42c675d8776a14f0e3414a829700ae419a848c057041902fe05f90cb0269420695b8484a0d71dfc48750698cae0a04057838d0f0e474c3bb506791e20832827c1bf13a140ee3bb88f11d7608327c3c2f10eed3dee39585889e334d14370858898eb31d45c94efda0760b0478c4ef78afa0962769c4dd1d9d3b2e1fa83f908fe49ea3c6c78d09061a22761c1b1034604ea75ed099252d2f0e5e1956281df03bc9214ebb8dc61b7c2c44eb9909614ba75bc77f050202bc38181972455186e30d87769d571be49f54ea79b960fd274dc32704693a5638187090eed39d68dd94bc9ce353d414a4e4d8c2a16226e9c281015e0e3430a828d19c9372e1ec84849b770d0c6dbc0850ad136b61a181ba9b431cdc39e87769b3b553414c4d9b8bc21d1a6bdc081018935566aa8d7b21721bd48584d7b8de61be48594d738ec21dcc3414d63a9b604126b0c7210b1135768e987109aab41ac83486f120cd35363a287630b9241126a0c0ab0f02463c3a14d3d8b8a39c269bc1e50d6e23f417b893d0b1134d63bf87429a5f06ac0d181849a331d8c3ac87108f9308a4936479d89a635b43ce882700121f22680c07d1a024e4268ad2610909343e2d0870d0cf249b2682c2cd2881340603e88f302f2016c47d4cf789ba0b6464f4cf1838a4542654c63b0f0225443998ca8855f0abc2c44c2d985a429a672d1d311d5338639c892699b311b42424cbd8b2632f46ed4cd585d251fa667c78727521a22664c8f1041d32ce49580a6995323c42c44ca1a9fa1c542d391d2993703940154c978efe31f6822874098f3192c84047c3a0461f0a128c2a904a200aa63ac30b16cd31c697c8add15c20c3c5b14c69ab8e4002633c7371209317e74382691f7931765e1852898ab1d6c3b5868698a30b648234c4d8b3a00f4a854c49a7de3eca623d1a10ab9310ea028c1292cb18544b24c3fad6a144261ec8690a2130e61368605134d30be74382611ed130b616c8f06985723f415a4c27984e3ae41308f7a984f098c1368e7498472f0c2974c058e4a0572600ceed05823e5a5fdd1bf25b254323c5c32b0f161c4a5fac2d305aa3bd25f9cefd05b20b0482d4beb858e0aec7c54be982ae054c01546d58e261b5415a4bd79d023f3c2128fcc97634774ae58ff5083e3f625d6c38b024206ea171c3250db61dfca0196a70e26178c2f785fb245623ac32d82e296d70a2c0dd4ac9867a46fa55ac45324f52a2e02d805703752a0e07886a7232926ce1118c9e835f00d421b81ae935b163c8a249a98b3e30024cdc59b2551265e1628c2a914b1374452921f1ad526264858173037525ee6aa82c31a0125d6393836d0e8925ce04281ba92e30b64b10496ba03e088c71a49678832105c30d852c92cb09c4a7f4963851a56324afcb4906da2d024acca9515062d8c1878a86811f023c6644957811e2fca209c08f0825254604789a89297023cb404949811e59624a0c08f2a1124f604796d49277023c9ee4017811e005a49bc08f296d094e0478252832f023c0cb4933811e59e2498c08f192d24b604791ca9257023cac146a3811e1a8a493c08f2cdd248e0479118922b023cb12490f811e5a4a485c08f1ac5241e0478c9a920b023c6a64719811e1c6247ec08f267d23ee04790c881df023c07748f9811e46e247ac08f236123ce04791909197023c46548f1811e492a3a5c08f0e9523be047920291d7023c84848e9811e45d2473c08f2389239604791688d17023c34540e1811e03823bbc08f0eed06ee04781ba91c3087caed48df811e1a8c94748dda3a61c4a46dc61504e2095441f92d8880f158420348d99a5e0ef246bd3df1769234e5d6844d297e20b2468c0c9086e45fa467c7db1112376a440c50f16b921561f885bb0bf920162b785fc900700cc99c47eb8066085462447e98b3634623e4c7ad0b7d1e6e2be841c8eeb15dc3654771aa3e42ea3b6cc7d03711d9e01993f523ee193a3afc26d0886519a38fd1ab0c9d19a625c941e8c9f00cc028821500d5154611494f68a9f1fa4198837c811f023c678454d801e082a2a5c82910a22a2a2a1c033043e1bda248c26310b912262dd83e4874713d40dc948f287905262cf82bb02910dfe1998bea86a3059455a41c9807e413a0dcc4f5236906d601c9436835f032440241a78b3a0b0caee414987764c243f5411b83922ee206dc03d2bc1) (ReplayFast.packedGroup 6 0x39a2b6cc2cd059e3bd2b4bcb612d2e27c2a67c9a30b26533ab6ac2cd1dd15b4e7e7900312e23ba2b62c73526815ad636287149fef25547c94f919f220b0c7fb56958d8623aab49c46708ca4f640d181b121a55a36ab182b6ad173ba416c9002ad03187430c8e94acff3164b075679842e3b641608f30acdf519c7e955539de20b6480f4c51aaa61fc662887f092671dfc90b870e8ce319c4499566bacde59e4b358e90acf310f42118e84acdf3a1c7f68431200159ae2128ff4acbb3a1c7f6842f1ff959663bf8744a1630e2c85852bb9f464aec9b25655ad8a5812b29ca132d2159366cc9092ac971904a8e56478ef21482accc2452b315916044827cac7b4f64319562594062e6c23a8bb2aaa73234aa94f779dd2400c7c984d51eed588e77484db200558869f582af09aa44dab02d6911426304ab01c46b2beb1dac3b286a9191d57ce41f8f80900b15dc40255e1897e43daaedc4a118b9572e88b8484ab935934ae48fd309ae403a95dd2bb1f6954763bf951cab9313442668fd4836b57b474081b51fb54dc69b889a109aa406aae3d3b31b423c0aaddc60f2c1d4336af690cc925f24bcadd8fb10de23ed2adccc8f08d556d675f8298ab673a0401b8ee2ab6357b47e755a59d1e09a47e253bda77a436290bc5a70e72485aad0cfcd1dc63d8c45f8fda909f15ac427559984061622acbd5ed1f4556569fc85c7066955ce74582691f8140d6a6e8f02946712d45194f0d9f82405416b8eec9e033c3416982bf1e013c3681a82c11e19545e77882c11f3550767ed8ff708563a4a98dc6df0dc64534a074d319f4e39f42158fa29a0334c4680425183a60942171c38b05c5200e11188028a870b3c2a1530986ca4c6a92bc1212ae513de28784f6a477008c92b4a27804648ea484c443121124b60e2892c86af289c1b08356a43309bc984511985164462452c03f114912462cc8490a40f507490c50438ada410a7abcf57240d24e62be89388b07008c2c14ed180463b429fac6a52a2d343e1148d0e92eb1e144ba4dbb80824fd2394c2711b7501be394806eab2718ec31a958b80461622478c1e511e124263038908a7cf13249f352b98ef24ae249bc38b126d5516aa28d58934f09b44d34915838a591a307c60f122944e60ea9138ab073b7c7d189711f69440e76d82611cd1036e2d980da97af440c7d4441f883e2f5c7f6842b1d0d4f4e9e98fc0a12f3f641368e80855f3bcc1368e6882a7054c15748d9807e236274ece9d212d55de77182c11f1955c67ed82d91dc5554e7ed8f8d1eee3b8a9aac43f1ff90bfe17f955302492e1e05590cf26bd0bee9aa81d105f52d165a28b87062a536c55d4b87954a0c5c5c34b459512536c5a2556f84f6558c12d52c1aade3a449608e86aadf55bc7e78443200155be21e84371fb13a7674e8433087241e2ab2c0190415558e13d833d04fd5566a0f9070a2073e9c2128e7ca17f42fc88153c9975e4f245bf5089a01e3a2c2178feea10b2ed45a88315170918ae8c3862a9d3b4224838843f21092de67508b7908763a72a1dcce5245650ea1a7c37104b50abe05582af069d425e84b9077086a4212aa8c0ed0375552e31b8ca09927048c3e9876f12652de67509076947f28fc6498b4906ba2de2649cc9306c62d0251fca45192628faaa3d28d065d0abe12482af069938062be861d27be1dda291c523045d37eeaa38dfb08523802aa3c44308563962a9ec08504b552e636794b8aa6738bc10a8f3ea68b1b64b5350bd8c761e0485e9045268907f63c081e50d6e07440fe4f199e321dda910c787244154c61c58781274a1a1a628c0f518a144a689482b0aa5b474cb2f552b8baa4cdc49255278f021d1aa91c6572c0954768e991cb0e661ddaa8dc31729b62c0aa8bc341056554460438416aa172a2c10555098bd61622a83c341126153ee0f38adca9ef2bbc0f38adaa9e717d4667518391ce460aa75c1c107315396493944ca9b70c4c18c8b62a97f1d943a354b789ba132484e51dd8ec6477258dcb191642143c58d4bff8d6e08545ff54ad8d3a42b2578d5f316060c3457850e18b2e438431650b59d7617225a1cb4321694fce0f2820911e31adc47850b5aaae42b2723c3f7287204d251ace47044642d21afc35f146928ce2578f1486af0d5c1b28a3286970d3c0a98c2b069524661c189189ebb08e47ae52c7aa52320a29acbaf174614d45274acd959a14dc51048e191c24fca751c019279524ce49996870b11049e09392c69d433a8484284371d45524e749948f84c23dd2a43cfdb05863e32a3dc38903752a5609e8e2292b32a544ac545b9d0209847b154478086242aa1cc05d02460f92a1bc75b29d54aa69549140a8330b3c64f50eb8b3e0854875541795560d9451054158c3a0952a05c38b0b123aec47e955c9d4b18743bb4e9f9d3e3a929c5c7870d0619449c54b37986a09b467c495992b22d8c18c8b36a807048c37353ffab923f629f7cfc5044638829efc5b90dcd4f76b3f825483fb07f49d253d79dc20b647e453d384d6404a653c25f194d4eee12f8f5ea76b097c7b44f03a7ae09a478153b384ba51749ba53a79f4209a473e53a58c6a18ec82290b0a09b413473f826d1f8d4e56a0794fca717194c915928ca6fb1e0431d8158a6f35a1c1075375994e098461a441f97ae10dc20f8e84a6c316442c68fd89c8b)))) (q (q (ReplayFast.packedGroup 6 0x460a4abc9572cfe255c33d867300462f5c2ef953097af0e844ab867b027207645eb8ea10152365a750c1111ba726944ac8fac97af008c4ab8673024647948fb81a52179255e4ab81d917ae319e7c08a7097af2f5c89680a897af0e844ab81d914e2256401249579d86488c0e98dd3100a255c912924928ba33aca7a82990b72319c9e59197248a008415a49579ba60e8409c8ec303b223cc5eb912d1d42483c53883eb18b2074c9f5854f134a49bc089810b12ae0804ae5802aa41f076476181391ba623cc5388c69220b54dc55b4ea1824249dc1808d590bfa5cc41f585a325ae4b043e78c69265a3ea26e9c1d30bbe17ac6e9838b02423a8430a86790ce6162447e82fa9d43374c09c8ec311e60e840ec8ea107da11fc3198a712e7a3122750d12d03b23154538854f25f5374e09c8ec311e62f5c33d83a103b2365e4ac8e1f1cfa3ea406489d097af0e845eb48f383a6010c03e945f204623ca5ebc1d92e7e29c2578c3eb19b1255e90792e09213488c89681c50efe241a0ecc8e103b25c82127d4db2a362b820ecc139042616f482a813b038a5a1c007801b03b217bc12789090b7a07448ad8af11ba60f52127c21303b2093c484c1d105c5153e82696f306f9093eb9d94a3042616f40ec85ef20aa04ec0e2968727c6006c025800f03a204e48ad854f15e20f544ab8909049e0fb4b9b8aff15de0c347d98e1f1f6a48c42ca910495e3480c32d83e1022d24268ad85bd20aa04ec0e281d129460f544ab824f25762b741868ae0849f093cba0454f8426456cb9d85bd03b25a1c82a85ef027607149f181d1209a3e04146824f86fa093ca1d41d9842616f482a813b038a5a1c9f1805f00325cec0ec8c590bfa4894b9885a3121208046ac82571f022c6c25a8ae92a365d047af8fb31cfa153c7d1490984265a1c02f81d92e620fc42de85fd0b465cec9128c5920aa04ec0e293e30032456c68a82592e7e2bc495d8fb51d420b0c19e8f8883b3084c2de905502760714b4393e300320744b9d85eb03b219cc32b8651215a574c10482fb0d3a0aac7c08ae906fa5d020ecd6871b2e084c2de905502760714a5193e300be012c0d181d102725cec484867b0cf20fc49d286790cf617ac2de94a322b60f5491d863311fa1a8c0ec8af117ae2c320eccd47096a256473e8fa71f123eac7d781d90dd9242633282130b7a415409d81c52d0e4f8c0e8973b2e8e0804ba48ae92e8a546c7af8e1f1cfa3ecc48497431f455d1657482130b7a5a1c6cb9055027607149f1883f2e8a0fb4b358b0cae8b5d14756831716215d2662495f32a620fb4b9e5747ad0e365c10985bd20aa04ec0e293e32e76456c1ea973f15e25d141f6878123515d163198e6516195cfe4ac8c48ad0f084ca5181d12ce64b84b9f925b0bde5d14b439202ae8b1b6c2de81d111d55d068908ea1059e3f22b9fc21325c216f482a813b038a5cfc91297312e8249840548f812b460facba25741842616f4b9f85fd0b465cc4b9d922525c259cc82a813b038a068c0e881391a025d04ba283eb1ab22c6cae590caae8b4b0458657419892413484b91370dea13441be94db049a432c5c6573f84264b84b3985bd20aa04ec0d181d10bd6195cba0973f2e870fb4a9857418cae16f40e88679247634dc36f92faae7f084c2de90550276068c09c92e10cae0a5c680967303a25cfca98847f0c663ab4586573f842616f482a813b034604e49708657052e3404b3981d12e763124a98847f0c665cf67568b44ab970224ae5573b91c2072c09d811f239259cc10953c3924e4f0ab90d7211f595ce623580c125c15cde714821f1f515cd69188fa8ae6724142c457318b4a49b24dcc099012e26e214dc66101860a6a1eac5bd07a95cbe3bb84130dcd057600c815d1515236600488d8ae5b38cc1368df4ae5700d403357298b4617f2b65d6cb07ed421e9fc83f0987b0d1c0ae46bb90461bc461e46b58d76157c35a479d83ae1e72720d08704463902b93c2d520c95c965fd84e6ae470b0c8455721843e38b2b43c69d1d7d484e970801b242550b638088ea97ab45f489d85050a0e1714a16412b97aa081c9fc820902565a1ab8fd551056d3a868908fa096f32de47509070ae3b30ac8dd80e509d55c6e23b89f0a063323c232499d94ae2e2c1ac8b808af3442c2bc84cf13393c1e81882c11e0d284e50984acae332d6c47f8b469e470b5479155ad88ee56b2b21d64313f91e8e3d18a56a7930e449e4880e8b6b1e542da4ce58b42178c67257178de2036a828d0ed1efe437c1539050ae2b0bac19f81baae270b5481ec2bf2079592e31c964aa13b134425d909cae231ce439990b0ae1f11a493d570d8fe25a5a633c73d18cd3dde7bb8ffaae1705f40bb81baad975b2c9fc5709adee5c1e4978b62a3731dac8dc5705a83e3b8aaa8c0e92aa15c0e7708fb71f9222947c557019a920d1c13b4a278d82289ab7fc61708295bf696c91beadf73b9416c8feaadf3291c34e947b81da03a4a3d82b2adef5b6476f82d91f695bc616996f08d5f5bdc74086af1fa95bdeb7b843f08823a42b7bd01908863a32b79cf81067a4132b78c2c11f155baea0f8fb68e231dfc388532d9f9e400c99682cf19195ba6901954eadcb1cfca0656e39dbe0b047c4461baabe249a30bc6170c3557ce12e95f2adbb3b947f582d71f7156cead9803f0076) (q (ReplayFast.packedGroup 6 0x8c8cb86df0b72453462a471f9612097438f49259d76465a38fc2131f46387c799871f124941e64ac8cc2961308ac0ec44f795c62c444ed8b0915f613dc58350778142027c3e15075810225ca839cae316220c5457d4dadaa0236b2837c92b2721409607289309f6308cc0ec4d9b8046366a2f0c5e123453b4e8568686937326e450f8093139904ae2fb812a9cdb3b4c73642e185c2230a7a4ce291ffe26cc7e74eab9cd203247744ea59f463ccc7d8859f0b6654aa750c0892ca93806115812a9ba7517c7528c8a877f461c1df4d738e4e0df268dca29012a2762251c4a31a350b868c382e097af374c55b412b97ae04ac0ec83f907ea11fc9fc913b0cae3b0c979916897af04aca0791971bc653f44ac8fad02563d2434284830272503ca7e81d91ae626940888ab7096a0fd412e8e01135e2f5a6b9c12b1e921a141fa84831d86503c09c92231ae607649168cf101ce3a848868e01156d3a86a07922d2c4e138c8d14e019cca51bc13d4ce58d821b242c44bd7a83e41e483b842d20dd0c0649580a4825704ac24183009317507c7d14301a6f604aa0dec98b20e904ae0ec81391d8650ac18085bd025617a45eb9213041219dc957918323dd04ae18085bd20aa04ec0e2942b1d8604e40ec812b237a4b8410685eb255e091432b802319ca4d443c088fc82570c042de81d90272044c0858de302562564755820b27f2415409d81c5037a008c2f583f10cee19fca058b4528e209ec30f8eac825704e409581bd89ca0fb440891a2825717ac09c810b022612d418085bd20aa04ec0e280230cca076412e812b1d564fe410583f1003219dc33f8ea12816029436f85ff04f649747328fb321c23e8a095c1d90272044c18085bd0256415409d81c5037a378ca158ec3004644ecb39820907e2370c00c8657255e4bcc33f82371c02106405285891cca09fc4938b8506a636e49e44f47942228542878a1a9d57195c9de4ce58046566495743018bea0c024aace2d202a3e5c7e9803512a9328e859909f098a42a2180c3010272378c0ec8fad1d5625648cb926f0dbe0394b4680430ed61d8c01185eb04963aea180c13904260c0465183e907da315440887d319ca2692180c1390426378c01181d91d5625642f585df232e49bc18086df215a16243b180e5134a5a34089824b8496029274ed025058641ea651c13904263b0ca1592230046076412e8781231e3a7433b83eb0eee48c454889a5096a044c0858ca3024249bc030893122724ff2651d3df18561a7c493941f1e8e409483983a3194548c63c094bd24fe1d0274ece9d156d484e2f4802324421e1cac78c550d0e456caae94ad0e2547be3c38023074e1c4c4878eff23de0822125c07f049618828fbd643170904ae011812b17aa1274b428589048a4aba315c5970c560f028f7c24507a9311e2cc8c4703bd44865698aab062a2a42755d12d12b13a862ef80230bd6456ca0591ef242522065b1888116b1374eb1889d09b2f518c0ef4c79a56a24ba563c71515334ad409c4a4b9f42448495d4a098dea4d724abc9570132025c4e049579496024c50041d98aae0762484c5a50791140e2138ff485f723c4a8540ef8a0603ba0ecd22302720764a1589571b2e0e8417d8a09121202ac38a85a7245e4ea4a8e906b0c2a44c491b8eaa94131cfc38a490992ae0bec38a8d970e7e008c6cb895705f61c542d38139245e4ea437483a128560764504912d121244c4a8e86152baa2b1c54c93ba958f38847d08f3500662facaf14a099b2e255c17d87150b4e4ea4a1580232552547217dc1d914e2365c17d873f23ee255c0ec81391a8e24bcae48ac685f70e84a158ec303b204e49118c7923ee365c4ab81d91412048475085a727824aa417d4a0992ae0764750802323ee0e846cb942b03b21ce439985a72552374c338c1231e3219c43b58a092c2d47de6cb91f70e7e255c0ec8ea0a04f5c8c81351f7827204441d0895703b247dc055813902220e846cb87390e66169c360923112b24aa42c48ebb11e2465a954c61501523c0a918c1391d864e9c7d088f3277547deba08b63143a2a1c1b28d54a38b011c4854eab94d229945318e5f14cd365e6cb8c310272255c91793a91d8607648358a71238a2a6654c8aab060e2a4254bca97154e0c1c5464d9783b229c409c89571d8607648e28ad323ee365c75551f79e821be4ae651c5989223cc0124ea1925e2b4a6cbcec311e604e2672c4e5234531e68968cf11d41255e4ab8d9723ee31e4a158ec303b24aa4011923114e23c0c39f932d240633941f591c4a65b1cfc901915f0c263392954c0230b423b0c09c8043285202a40e292a92a9a5acc907c3eb08d931e68fb8d9712ae04e4a1581d9241e30c4011923118f20714087813b239a439263cc7cf0b9631e2918c5a10c2a474c3bf87130e662414915402984c200a2907d1f71b2e04e4a158ec3244602a40e28cf1022204ec9bf811f0912568a8fbd1f703b2319c8fb813903b202a40bf92c514e147de4ab85ef02723b0c47989571b2e074c0ec91f7241e20fc30f93a10cc216f4a1d520f827207646cb8ec311e647dc90783e907da119a907cead156d47de31987cf23ee0fb4634966b14d547de3e78ead14d612146344c7994e22b445108aab282e31e455f518383a650b26cbc5f512ad2f5e011878724b61b6c38987d10d3a) (ReplayFast.packedGroup 6 0x29f45538ac5277e273a4b9d0d1065d2516060820e803b00741fc406f8c8209c40e98a13272100762428973003a09cc0e9825d07ea41dc95d946f07b20f7422b964d00de08bc72489a52b8101be00e81d32c9a424c139827104ba5204670903725e6090c866804906b24364731806f042234ec5198535147e2512866c01d03a6424c670964d04e609c497982430262433c0708e63042207d41588d3b84ba484c69d8881257a147c86652139c7e2d62731d4c32b922d64909896092e70fe400e81d30c8212141fa907725760f641ee909328de074c30a952d1cc625cc117832f02421b7cb92830292e7121422b948112e6487eb68921e92e7074c098812f12e6432aa56c09f014200aaa51d41f1fa5523604f80a106b150b61748dd486b307148679346803b0074a168358a8f7079435b80a1013e07149a381090e9550b6050827501560fe41fa9077090a1164b2683dd23f650b4117832f038a2eb2a31d595066a5482a1dc73917ff186c365435997fe0d6400e4f1b85aa507c7ed45f7857e3e4a1acc275285a08bc72483f907ea18e468a960108de19040558623060a41dc849964d065e048475d83031e365c448df85f709ce24841ac542d87ea0fe468a9037a06e4fe252eca5d0a692ffe5ff801ca8173f147108fb90f3f1e7c3fd4bff84ea09745ff940aa82f40dc117540b84ea3f0413a825d1f8a38847db8ee10446134ca0f4bffa966443497b8131025e12d45ff892aa8133aec14353c9a83e3f529ddc46708ca0304af353a7a48e543c2bb8c2288e311c4b125391a1264114354532da83e3a02992c1f5045d4b0e99292c31ff94c96b048e8108663a1a191c20f0646082a452ce031c4638744528e34a63712dc7e852bb87f211641fa52a3a66a2ada733ce6707f1497e14a8ed105261dac3b2894701ca523287ccfff044638a2868d5451349414e4a382969233519c7ea4911a02e088c7174383a45a1dbc87c40bf9e6a3884a048fb6804f0a4c0d181b1017602fa00ec6390c8209dc39f873d06f600748298027045e0e0ca3f83f4870734541fc4027865e320c6cc91cb0db2005401389192486045c78a401d84ee0dec1b8873d0e6e1cfc31c864109e2139c0739053003a08bc0e881e511e21adc84993250d461274098815d1d650076197965f2cd2472c36b801d070624448d39334a0a709dc1fc873d0e6e18e43208d150716008c75d8e67a0a60fd270cce191ccd3d6e1e584509ccf0b5473382151eb5386616a8223042e38625ffcbff218d42ae89891bb09d12866850846c88e356b450684711431428605e92a2a0a724f4b0087769e370aac93a4e63a0ee339271fd41f1cc638fa420c75d10811bde01786f6940b28145104e63a83e5c4a502c9d115a22a04b238ad293cb28144fc917113c92dee3ae85c887631d6c1d84287850e0cba263d0ab1e16131c8504b779cc6541255ec8f1212528ee77f8508945f2d1cb8c81c313dd0d665178a3b0c9a0d6252cc095126927068298b7a86b30d644e0836306ba2dda521caa7157a273ca8c8ac493f70b4c16a8f1a93ef0fe492f83f09383296452181c32bed0d664fd89c106b227da863d41f199542ce37895e2943f287c55295f9157142be4829248a0c7070c95d4d3ba0c634ec22e509f96c628dc4f78b2316b6591c5a65063a13e42ba81ec0ab0c8240be82287449c7f40bc16190a2824b1c94943916d0a520494425833729ad348615f82d51c7e088c8314a358036530a4a2ca35283e4282490c945124240f426b8d20a07b2484af090d09e47431c5a84d3b9e46132c266903c8f4734ecae145358f4614d284fd09f09961334851509fa166135c84f4ded838a37b28a6d6a522fa0cba87cc1230a1243563ad914c928b5b9c4a290d5097243e2857d0af216e134485052bd947214e45a852bb8c9a57da954c5d10cd5297629a85330a722972909cb8b06c6295a83bc3f920ee0fd28a6c7630ed63c62863c53316bd420e9428206a0ef0f6c242505b96d20ad408e81349bdb062491a840888bb416c6f64385870a1172065c095019534ee95e866a93d727ac69d91bea0c31b043998413212513b627691bb1d5d414e16a9052a0b70b5415f90609e470b5415f905a9dff1d8c3b5876f1e31264630989909d4b51ec15a4e018ba22d6a690c4c1218d30b6209858896732ce45a84c05a78a3d1c23b8bcf0a1e2f625c6cd21083d2dbe7918c2c96735c6c5b04a759d5e46ec78a424f849e29d2316c17919650efe1df862c8e27082447887270e251c7e2b585750aee10249a8471383ca1adc1048207228a23c400c801b180917de5428a1d06b22a1a0c0d077030104ae09585f70e3e008caa58e008bef3ec4095c71f0f0e008c2ee85f7025619cc31b914d1dfe1c4ca158926825704ac38f45f78e3e17dc0ec471f8e3e484c1198de32106484c38f825d0cca383c752430b86162ce418a830716dd0c2e59c8b6506162e328fcc47f23f1497600c8568a10749744ac44c5a0e21314841525d80464c6c8cb52138e3e3ec28f7c9e1012a28b28c3ca030126293a187cb7516c62d241878b3aa2d352cc8864b3996c62d1c1878b38a1c33ecc7d1875f1cf91c7e38f867b1c0142a657f8b21061e2bba83dcf391a3d31d604781bb010200aa5bacc75060e0c545ba4d9b8f02366a030d02300c11c7e6f1822b161241ec4ac871ea0f7))) (q (ReplayFast.packedGroup 6 0x3e4c1d18ff89d430ec49c846ed9c523f7c7fe8f931fda3a1c7fc803300a61bb2731d0031ffa13047fc4d439c6a33c6b249002854f3db47e08fef1f2e0a9c8024ce39f8a1bc47e44cd18d6e33440dc8ce2996b50241974c51871650c2521d1950aee530a51dc7f116710d0617683410eed287e850846a93833c1416c90a292ff507c7eb496d9d4209da4aac389056124662e1935a919b0b6477647fd810a31d23d3c73920c112ce117832e804f139c01384b28a335804a3f8c95216113b602991af2d3a12b62ad93570f49118e7a282151c69116e3c18744803b155c00e435992fe1f4a16fc7eb1e6d06d6609969282a73eec7e1851d1f7d01be39992b6803b58ac00e40618e661ce495b4027ab4e13c200ec01d004e1c9c1bd93db04e6233431c81c5243d0076030802706f6008c00e806f0e16478cb2c406f8046168491292492a9e16ec1f8848502a64e8413b8d4905be5572030c027036a028404f801d0c72008c2f3806104520fc40e2806f28720d64689813508e2016466e8988836b188c00e8639004e179c03082290b960dec13b82df07e206d46a4953d0032020422d847107ca3374678445ba2be07149af812f21a506d61f8837b04ee0b7c18293a1038a50e409a810f0212481c322841f170a280c0e195ff176501861148023090a01840a9c09f014201be1ac9023066d0186114848527420dec13b953d038a4d7c097958e804f009c0da801d09da008c31c845b06e21c9c385838911de16842f181530e0a09dc0308241048e0fc49fc866308c61ff41ee802b00de012222dc3710959018601387270712007427688ef090a198422d845507d6008c1b885a10bc6054c382870b036a566c28c84a900c1146601182e322b513b60da801d249216ec1f881b5004e00741b883890e4e492448291250e7216e4912848509da09cc97b9229246d13b6ae4837104ee0cbc143927702420cdc89c804902262b0c9978a5d2a65131e28c8fbc836b009c1b884ad003a168431c8023004e0dc411485e72126131c3938153036a097413b824707e2084401184ed08e218cc7e7841f28cd13b61ee802b0092044c98692c309d9146616a9002836b00741148211004e0dc401185a1090a0fac2f381b5095b09cc91b819f0352055c4b641b58c720dc484984c704ba06d4256845519ca4cd496c84ed94ba2462263cebb05561e9c92244ad86e209dc123872702a606d43b5845b0fa60186037804900c200aa037c37104ee091c9d08389026204bc19b81bb21965c0403741b586e209dc1239093071209749869691266a11b448c80c11cc62972013c02700460074276870b23c606d413a9658836b007401384ed036a0fc401191e30e161ba412e86232b9213bc477864505c64b0c182913b095a4414aec8519152912b68f08a1e836b0074011802709da0b8c00e83eb090a11bc0118639004e13b499e868d23c61c2c374825d0c460c1425682711a2a456cae484ef11de191422a9335143e54cc0da93ab1272131a0dad5c9266a06d44aa94870a33010428c44ef999652bca0f44ad8e161ba412e830504ee08dc25693a105be3524a9e802101020ac4236877311ca3abcb1a8c5114665074a819299152913b601186390b42172c18292252492553c402832f0b725c441c59257050e368401094b301e210246a484ef1e2a4e84521848508e24782256c30522b6350c14688ee85bf5994609402786420b7c013873f0959131e9d88a5c895b084412e95c9095a4eaca0f9570895b521cae4941e804f1cfc138801d0bf6008c1148623004e57245ac42df86425664011801d0bce084431c825d05be12d467284ed275638fa16fc01d2b32008c2f390930422097416f94b3221a0ac4757869b147e3b847e190d12dd50b7e00e85e70452008c31c85a104ee0b7c2378a3f08e24e846098d492a7a308c20f8cb50022008452e8ba3095a045c26342df803a56642fd82290b42270416f8b6f27823c1c16982bf1df50b7e13b85e7004612141f5922925c64e846098d49184611b4010875d05620b7c83149c184ee179c11480230c721684098812f237a2704ac792890e720fc451d83e52742552cad1ca5d1ff927061148131025e4eacac789c0ab33008c00e85fb0452188cacc95a304e6009e01394b4ab475664011801d0bce17ec31c8ce5167208a412e86232b5a568ca5a55ad803a12d459c822904ba04c4097958f2c25566600e80230bce424c95e95ad29664434acc869b2c5e2d62ad6d2bd003a2ce4114821104ba09dc7fe84852742304c99a8918ab474e8424296d2ab3358d45ac558f84ee12141f593a118263524869955d810211b2aa5cc132a7a14aa6eacdd512960a4489452bda57a2d62149c947052555160fb802a803b58ac00e55318156432c345808504ed52d65b18b2514722d845a8964713e128165028ab6a13b02849a35063ade252d2562ca23012a27523abd09d0ead2a9eb1a84f1139f29f44e78aa720c62b12062d1bd1216031408b552b83ca1adc097804328f60c028f9d1f3053100762ab801caa373f8c80885271c5927968dd87f0937b27944de47898f12472aa82cfb71f925bac2688fc0a43f061c91a953ca4274984b489116a1a3130cb1950cd8af258bc80284bf1fa534866908960a06f11a42384e63a196487a69dcfd70446388a519ca93150e27249df8a769427) (q (ReplayFast.packedGroup 6 0xfda264c9490d4e00742d483c90992004c1b889aa931f1a9c1978121024a04d40e681c5129209c400e8d1507da1324311837109d646fc7664949931e1a9c092801d0b522524519954f07d25a3c971846b213d28ce353832f024225244c78125094e391a4a4c98f0d4e049400e862307da39249719229065e2eb40e281cd1291263e3538125003a5cc4264832f05d23abc090973104ba263c1398045094e344c59c94b328e211e46528485136a4984af3498f9d5e2d8c88392650aae0b74519922919c6491451f496dac463ff2353c6a70642049400e825d214625b413a873d06e2184c01185a927aa495411783ed0bce0d644c784eb2a8630163f88b391169263e10885a90792004c15887f111023dda4b6d043003a428c3538321024a0c1430980230b52188c11793d50bce4b8c914968f06b216244b6937f239e51d24b6c22f0b96084412e827712da18ccb4891bb08d6473c3228f7f131e3d1c6028bb3170a070caff50a3a0861a9c092801d27aa4b8c233968f213f11c445a5043803a1a9c609c3ed045d1a9e60981e50d6e08a40928023003a16a412e84c924521a9c30985570e7a1cdc27588f12a8616243f8869f239e1a8c59c96ff08aa3292353c3210452132400e83c7182609c413a81250046097487284a7213e410c1fb86a70502505a84fc023078e43942538d1324524b8c31183e71a2a1214236957527fa5a84766c7f12969304e1148321024a008c00e85a918264dfc13992e328f611e4766904307ee505c2e3927b2a7248ea766c47928e252cc0228557090a26d49309574982708a41908125003a16a413b8ecd2d2213249868c1325c648a40fc91cf2475410e114832108d2505c8214ecd84ee1854092910704520c84011801d0b52188c26492650aae4b8c9148ecd07ee450cb8794169d9b084412e83e7090a112c766846d2aea012ca5a95532dba16c41e988330fc61fd2844c46927f24eea831d0a1191e457a830d3cd0305410e232846700ae55d27f7d13f1f2522d6774900305b2400c71488b51e753dfe7868f779c5a32ec79c91ac9d9b160c8e792129467404471682231465391e72491051c8e3fea735c2d91db1391e77490031ffe3cec16c971699731a443498f94994b53a47bb4b8788e23372519d0151dda32e47cb49eb807a00e473546a7890a11c47b48ee9200622fc7f644c9824a2e1c6528121094e1a9c2648e4913d6188c1bd8a0493d700749bf81250b520c1413b82370c2a28cc4b98f0c899300742d483c90242129c0098011001e4dfc10582e90aee49dc3f892431c8e13245ac46a7824a00742d48ca50242129c1c58b87004609747668e4920864e848828ebb196a12144c789eb0d4e55ac6d04ecd8502049400e85a907920484253801126fe0ba43f88b391efe09c49308d151ed2535c7f68ee920063b347434f7fa4ca05a451c4ca5865e2e1e00e8125170e3292794d2e3052d2e1e2d483c926fe0044007837b24522e1a723c37b278e3522652c01d024a0c842d483c9045e079435b8013001e188c6529575041e15dc93b85c5056a490c6d08eaf0aae427c264d2bd099132962d483c9045e004c008937f03f23ca4652827704820ac47578f7f1c8e073423892bd1ff93dfe6f3968f167222047fd4ca585020974138873d06e249842a982b129ae11c465292bd21be3dfc87988bf1e413ca61f38f291fc7155c2424f2984ba112c930847d04e2090451f940a9e0f38bc0648e8c9d430f9c6ac44c9a00e3bbc264901a94333ca487f84c921e904967508111024926d601183e702df28642424125824a05bc38283251d42042c00e84e1004616a42f19391136a21ec1b882b082df0074750812507da5a3c0b7810b004616a4912954f07d226ac6ea837108e2131c8f08a908b8304648af412582de52a40118125251a592a092c01d008e3a840b784e100460cbc2e082e91c923c1cb478125220a2adc5668ffc9e0f39247834fbba2923a3a783c6230aae252624293a11409170600e85a9025e3a8409884e102de008c2e089490c7232d24a4c3f700be5b2c9fc89492195170600e85a91d4205bc01183e70b820a1c65a875b0ed6184c92a8485023211b22e0c16f1d420cbca5482f10262008ca95801d09c216a42ab9391090a170410281191b4254c25a7cb4f202d3a866a3801c9357492491288050b720adc14346ed9cc61bb20b7c16f0452007402383ed004616a41e480a30bce0fa425a8321025e5a3c4d5827506e24eac9c8876b1baa2ddc23886ec9bab046423549ab8216008c750903d05624494865833708e238a48018f3b098e22d62ce87ea8d6707dc86c41ff8dba48b20b7c211003a011c2d483c9014607fc098810b0642044411781e50d6e12d4011825d0e6e1cf41b8855711e2375484993910d1a1dac782804b00be05741fb851b090a112c0b788b50d6640347f58e3509ea410245ace3120123f9c7cd80df13551ace2c786f10d66453c45987950fc622d43fa80331c4905be80a90111f2e3f8c161816e9df70b0c7cd4b4f9c5e149c7f24347a02a3e5c807900521123fbc161851d169d07fe117801d008e16a41e485570642042c09888410146008c77d81ff1d4240f478282b1068e446a0ffc1e50d6e008c2e381f903fe0fdc8d990cb090a02f44724cd987ce3362782d0d9041d3bee09880232a5609da1d1cf3b1fbe) (ReplayFast.packedGroup 6 0x28960b49635146d277e4ef836706c62bfa4efca2d06c229124ddd5ed20e1264667591cd15e1263e0118ceb15e124de29b8a2c8b832a7c5528ab115723ac44e6451f812a277a22cc6152ab64c82164c22907f108c673b8b0c83d34ed47de415da64e05720c0c0a914c6275c5718a59144905762ab815d030207a4164967f015208c419781310046147c75494dd0b520fd41fc848507ba27d422c8bad010a432c57488812ae5147e0c082c90046147c2d480471a8e190caa6810b0c2626d42e08471098d147e0ae818103d20b24b3f80a904620cbca5481310902008c1fa83f9090a0f744fa845908a62eb44c7890b0022147cab98f03134a15a472489371a41147e27b8b1b0a3d263e25a90cb02ae02142048f031a4238fa118d7412e0d0576a3685570302057410882c903d208c46a395c9132108c60c08481059208c41908b6902ba08440f480a9131e1ff42d0960f29ba4594781835f2a09263e2d494dd1cd51ff611781e50d6e042c089812f0262008c1fa928507f2505c86584850ffa4982118c15d16722d8c0c082c903d202a4240802304622da49118ec3248a0d7c6aa85a119d6473457894dd137631c4832423182ba06040f486231d8608c4a5a415da8da155c0c08481059207a4ba0832116d204bc098884f145608bc4c781e50b52011c6a384e10d6e190caa694dd0762042c9cd861322ca14244da815d28c60fda515c0a90b42583ca6e91651e06258447183571a3628aa4c7c18109020b241908b69025e04c40f48023045e0fe41fa8bfd250a1214a0b92bb24c206ec042845d219615a49868a5c85934c9c0c085352cfe0b245b1892f167a07a41978121094e02a47548ae929ba56942d48a912c6a3802164d3270a6a0b2459e832f0242129c1648eaf05d23c340c0967f131e27d472489a494673f241348e928a6b04e4193942722264b8c9148211167a07a40c0884f090214d451985a90c865534a6e86131b3a1e0c2539403127936760548b3915d233644dd4a3393223c5478491bb248a0d7a29ad42722262cf40f4818109023abc82d80ed056646ec0e694dd0e4e16a42d08b6f1e2a445429a8a3316320d9c52b423183ea08c42d08d9c967b06040f48557167a13c42d494dd1d5302a4735cf0315d13296993832e96df0fe41fa848508ae0f64b974b3d8302155c2408eaf131e13c42d4864329ba184c07689f516dd2ca67358f4481db0ad415980ed246d263e242898e93773294594435f86ae2cf41af8ae0932302a451b8ae7168e255c1b28c9f1d5125ee0498ae2851f025c4dd4273851e54020f4c181090226440f48043076250a411d961b26a64c64088924f245a48540b981790086029c03c8bad0222073c08884090086029c03c817904e604bc57c897b131107a60c08991294212040e28ecd09e207a4b3f8eff242a4f1c0af97032c6a44d277fc1c51d9a4c64a508481056a0adc0909353127636bc061941083d34c640e284a503d23bfc15a93c72486364c0e7c1cf1e173c8c5ac41cf91022d645a08b5f16ba073c59d4eff86424b220f4ceaf03d20b22766c103029a061273bc9e108ee2c7a4c8c1810902062473b93c70222351c98c81c5030e05440a689910ad23c0c99a8b0c9cef042408784091cee4d4c4a386152a0139de2048b69024224ea733ce6707f20fd483b8dcb0dcd3296134825f1ced0bd617a822c97c33afc14b44c5aab21314845474ba046344a16bc1e50d6e1d2a139c1c5004640b4164840901ca2da4087814f175a428424284711949060616b8181242a04920c0cbe1071a190416b8181021e042476682730e96497a766c10f0046071413b82432281060601181809c8f1d6c77f4be197c20b5cba08b63125e08ac0f286b7038a488c896928e994b391c16796de97c30b5c32097410b72297e98c8a909497297c29b8be085af0b5c65292908b732384936821285af0b5c2ab8125004616e42d4974116c6292c497895924da31644924e47ae4e5b7a525cb63167224bc1f68fa88b730b5c0928a4b2e822d8c49785a10bfa49b42dc919694970b5c4ac81251495215642a83f894970974525412983f604a419b4d23a10a2e4459589fd08ee348a16bc2d7024a5d0216bc6230aae049416b82cb29690b5e7668557024a04e4761862304560b5cba094b485af044c08580231c8e210414b42c985920b5a766c557024a04e48b491bd046a08ac2f3820f04ee09049e78b39257a0ec480788810fa60fac7fe4e4784865512168c75b2b5d0b2e0fa822a85930b2c77a82c91f910b2e16582d11dc10b5e7d08fb505ae3b7a671d55105613296b15812487bf0f7c2824bfb814a01ec03c88e496df2fec2754a339e160b6485b49eb93d60aca1a5c611071245941a589eb87160bb449e496d8a1e2eaa092c4c9004600742d4863923a60494977894987da320a092ca3306e213240928023003a16a44a48b390fe246fc27583c900260b8c1584949803a132431c877f12da28cc1b882750dd2049412e89eb12923ba48018e871ffa46fc2ce81652d1646047fc4a33899226ae31c877f0e8a40f42bb8023267a4d024d0c46508e125b601185a912d9263e2388b6e92db0fb48e54949a00625b47fb46a7a6e2268480a84db201d13264c786a7065e0494264894904e2008c00e85a90c721cf41b887371d7613ac85891bf2a9e32d447895492b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2205cc0b501722772262cb1b098914666fa87671cdd1316aec841f9976271a165cca709dd0a6e01182cb083e14642d3829b18b2553c262429b8a320b2c20f832f0716048409285570b4e188c240921705361b2c1788d131c92281228cc125083e59fc28c813107ea0b2c19781210716049420f855702ba121439e873703e6114c22b877705e23924951451985960cbc20f84f107ea0e2cae4855702ba1214561873d0e6e115c7c38e48883f0b2c01186750c6a18ec20f84c5ae220cba20fc63b0c6a19ec33a867d0596008c20f812f065e31446aa8ebb1eee4fec38c9024883f19ec1fa863b0c6a19d424182cb0046509c278832f217235544b98f7707df3924548429b8b4e1214a6e921705e20a6a165d3270e7e0494993930b073a0e1c18e82cb0e6e42bc185c48116dd0b2e18e8125264e4c2c1ce839b070e008c23f86750cf6485431a863b06da1cdc0548f19129609c4841932105960fd4209972f07ca1a8c27391bc859713c41f789a517e6256c5314271871a429c7388729120d0496011806f0a9a1cfc31c86410e7a049413885fb1ab909c603781250e7a190431c873f06ee18fc2a6821104ea09c412e862305963dfc9e885530616498423889aa8617154c9e8821100460c2c4d58b39278a2dd418a9591124a0794691430b8aa626dcb9a8a02859701bc092873d0c820dc431c873f06ee18fc2a6821104ea09c412e80230a32154c20f9261207a0b2c23884c513d232ec783822b046a0fc486281f709123aa418544c596f2131220fc51900de049439e86410c7218fc2a68023083e2a9483283f12ba21e9a20fc06f0a321cf42a9812506ee1534108827504ba107c842898c87bb003c00d83dc8a3301bc09287370e7a190431c873f06ee18fc1bd854d04ea09c41a9825d0c46008c11588f1212614649308fe28a3308ac4788519207e079435b88f1004642c4351820f09ce24848de830b2b051466011822b0a32155c115846f004612144de88f12162251423649bd8c8a4cd44de8bb32c822e124c6cd31131926ee2698ee8936f3ea473e843b1f5d26ae74390031fbe167401c81df0fc21eaca418e28898b26ec26291bf204d237676782c31d3117062a385491779153603780230a9a17042d0863f06ee1cfc31c873d0e6e23742d080232a9e42bc85890788f4f34dc49245c18c7e1534037827504e2188c01188e113560dec39f863906e2190439e8557220a357450292611a2a1e9c2e049ab8a9a4a423d3c92f158a3a1a00bc1b1002d153603781258c7e04921f7d6110fe22202092c3770e7e0492037c25d004626ac2d3863f0c721ccc39c806f071a15340cb83ef0f4e1b2c2bb869b0d3a33843308b7718ba155c2428471045644741468f0b20a242923d3c639207a33921f7c9ab07de4ad42a6813887df008c4d5854d0b4e18e4399873900de065c55e8557281a0e3431f83ef0d9625646708661090a11c47d443ef9356008c2d386390e661ce403781970aae18fc1c690af1d9a1e9c9d0848507dd065e91591d3032d1536037838d13561ccc31c863f0b4e008c00e8eb7256a155c2a68ff726fe1b2c12181890aee1a6c67089b70cc2317424284712b4515362d38ecd0d824b8c73b406f8c7226ac2d3802300de427c01189ab00de2af439c86390b4e1534627823504562cf42f381e5041e062c34e86b7001e0064a7281392282071475e4c4f8c72339476685e704652af639c87330c72169c9a889250d3a2af22a6d62b0c7e01bc4d585570e721ccc2d393f30a9a25643658fa10d3a20147c48e0f057e2a422a6c9ab0e721ccc9f9962b0c7e01bc2ab825d096a25647d08cc3215e383c548941f05a63e8c95a8ede80df18fc4d585a70046007495a806f0d8a0b8c9bf83c90022004c6a48a4724524912037c63f003a26ac2d3802300de0c842a693c10d964dfc1e48ff70aee003c0089605041e35d46a48c1327aa50ec62792448a9b18e46728ecd28d101be31f801d2c5626ac39c86390b4e008cb63838b2e2201bc83893c10d960f2465a85770a9941c62ab9070a13f48ac8e985e32d4d422e478820ea0ef3ef41698ee8a0e318e431f89ab004633943d3865d07fd4196115947f07e1410e2728d46a07b179c0fc822ca0673edc77084d91f853fde9bf82769eff0fb411a4b7b8eb62dea7bbc5df0b8e0fd24d5c9ab0c7e05727a2d0170de22d3a791ca1108e62ee2783cf071ff925ce7578f0d23e239244b94d379a6e4d426bdc28b1af5397624483f09c83390410f82211cb90f6e1ed95b89d2f3c8c0b282c11d2d3c8e16090329e131eac004806a9dff17ec38a4ecd8d821ccc39c8abc9d7b46f497d95749aab0e2c6aa437f8c6a32a209fc4bd027d097e12f837e9d53391caa44e77804656d2690c7591a413936060937687bf1b841ef4b37a7662cda71fc1ab223138062bd922084e718641394c9b83aa326a6d7c1d31c990cfe19f924a8f9706fc3e547d587561f526cec76b23b935563c093a4995307446544d3783aa34da4c4c04313110dfe15f837e9a431d94a834d1ba6fa1a1262fc3051d7926eeb4b89ba97fb191c324887e8237046c5084b3d8b422ae62f38588954b179c1f985c7045d0f761ee8a1e953f2c7c52cc9e108ea2c4a51ed5b11f7a317c6d793b4946f0a6473881ab248928ae8fd818686b70d9c1ab835b1479045608a810d0055) (ReplayFast.packedGroup 6 0x3bda725cad729f6298a71ec607047d383eadb886e9bf7245c7d14df98eba52fa5ffd36917fd37de33b88e929c936b6ab089d08c8336b4b378e2d1fa60844aec8df72bda405467382d50c823f042a882e92afa015c4724df78b7a3f4c2cf91d90cca009c4609013104222542ae4dad9eaa59ba5b5d339025e04c45b58dac9bcb126c93891c10ec6537a6dbc77705da252a6bac0332949095e0e9902304b2095c4a3893a9abb0fb40134d498cea42f2285c63f00390f8e1f1850a9a7b3e6c1118e1c931f06ac4c74d379bea088c747416d837e02540b64d31951634f2691d5e51fb1332611182de96eb16a45ba49e580d248f4a6048dd8c3a095a2bfc8dd0afe27925e3c77705e23322514d1b906051e5e3788bc68d3f15ac2b78dc4868b0d1448187768b87108c7f8435f97364cec596435786ae0d6c514835e87570eac0298796801b37dc0068e3c89ff13fc2e1869f0dcd347e1c583872952509483c4d1582ea1a2a683c805289932ee8f1965a994f166496d9038827704ec385877523b11d0e3c18742992b41346db8f0298bb366482d4b8d803a09fa5b2c7d316350b7e6fd82de951f2e349604309951e0c4c1848b6498a3088c7254c4f85d2341c8ca4c3da60208d2616cf9913523f52615c89510b92fce2cf91fc86933d3c1a44ba783ca1adc964925912452de6189830915d51dd62b5877496eb02ac822965896df0b4ca204b5f8ec24e0259ec23503b12af67db88f7193d2a9e7708fb713523e2a552c43f122d262e012898a941300d4a03972a873f0ed47328a09073d28a6579835d145128f62cd918a86b70d6c1af49e987162eb4aa889e8946f1be49204a258b1e534a502d3412cb527de174915a926f2c7449b8b0c84bf181c12f49e9810a30f2396d40524660964396852893cb415c16190fe8aff111421790e2805300a42bf49ddaac65264ab749998d6e3304631899919e5273e45887c5159514de51c8b5f0a6e2d424dec36d264d26ee79682c120bd264664f8fd8931f06c407990a0928b009c3c080230e82236e8c796268ffb1fc45a845f7966e094a286d4f714e110ce2198fd888b339446f28e4a869710fc2148f1c85bf394472584311bf10b2e7e789bb1ff50b262cf85931fad0a6e6ac8e7484e3116478140bf8c7618d485a8d54804f0b7c01380bf0bf60fe205fc2df11b6009c13885a707f20fc416485e7017e0f6414d850d0d950a6e39c85530e7e169c01186c119ca33ac4498daf06960a5423889eb128a17dc7de40bf91b6049413885a70536008c013827105be0fe41f887390bce0b24399873f0b4e084425a86c1112636bc4c38321017e0b2c675972e8c730afc76e45358b4e0a6a138c2df2d1e09c2277c1f5274109c616f88db004e0fc4164827109de0f64ae4811b1c523f3c1acc7671e750ca670182d91c6909c6138802705be0fe42f985e707e2236c092802309e2264439e84e7064204441be8389136e3aa427f893c86171fc428c42df91b6049416f85a706160a6c39987390e7e169c0138125004617ec19487030d7a0fd426283892cad0c2e2ab830b0642009a185c2df0d8a1b0439987390b4e236c0928023109e55343fe889306164b8ca138af11ccd0c2e1c686c50e661ce439f88db004e04948558a3704520c2a16fc2df065a009a16fc027024a008c19084ef024614d4ae486390be608a41f58359297a1f4c30991bb0ede18b499a82de8c73236c2ab8ea709dd14d627788db0aae009c1908639024a008c9719427094a02a429a873d0e6e26f42f983eb06b215f4309898e937b009c19088db061514d61d88a2513ca48b2277c8db0aae009c19081250a6a57244c889bd28ba516427749bd8e7a1cdc4de85f3024a26da4dec3f5045e5204185499191b6057229ac8db0aae009c1908125284e14d439e8737061617cc4db46398aae236c3fe84f085bf577c108822f07d60b7ca4385ed008241ea16fc63900663ce468f82de8ffb04940138023090212143fe8119132126de42784812a9a1b9c6d0498d8de23bea4b9ce6905b23a4a4aac3d9206125164c38a3c861704941854925ade23b8246dc0270f4f17e401186350c760fe433a822f07ea1e0464a83f51d96520478c46d792aa30aa162ceef1f320b1480d4641a02a0b0c7cb4639993e388a316c0a9008618b228ccc9f1dc62e9c7c64271864e009e13880270bea049401191e30c721462277d37509dd18e6386870b0b42553424088ef121e2da46658ce719fa52bc66084d10586327a28cc271004e17d409294272b75009e13880271b321ccc39f87030e12169c374802307ea131435b8ccb292a01046798cc519820afcaf144c5927a30b2013c3f908de09c41958d9919061b5cac98325271e1b649468623060a0fd472491f3004e57244e7402784e2366419283050656320c36b959308de04949c78e490db24a341fa91f3098a2da4088851906fa009c46d87308a3309c49a0887a898b188c55343f3a55e424414a429b89021b2a138c29b13ee0a6caf782710536008c39f863884e30a6c13886550cae19cc1f993f91c92155c5eb90031f9e38a479d8ffd09ae1d9a138c6410e6e049431d86350f020a6c01190b1065e0e1c1cd921506da47fc78c8da10d1209c49a4871329ea4f7c34f84e712421314a2d89570a31190614d80232bde18e63c086890bbe3554652454da916)) (q (ReplayFast.packedGroup 6 0x6b6a2f81ad070e05fc7a747e5a56a084412e86b71996431c2cf8ce709963ce460c4789896a139486347099d1a09b480c42a1843a1f946e741478e3a0a840a345ef853612ba124c0232919036e06d837b0491146628c84d909a6403a28cceed09963bba124c0db038a008c933909d0311036e09c87030492597c09c832b01020714a9f945701b644d428c8925154e2b9c0c285ab221e325228cc0db26322d6409c8981049202040e2953f28ae036c4cc96c51d2a366401186c31d7e55b438493f30e7e545c2f79679058229f45508f5d14dd036e09c898101020714a9f94570492008c06d951718021464b62873f1b321b0c2f782c1099e3e622f7c70918c63b747798e951d7e4fccab696791db6098c532829f14cd1466a2b892505a60afc6cc82b31db9036e06d835307ff0714914818481b7020409c898104920714a9f80231b321b0c1ff873f2d8a1e2406d9011099e405a06dc7090dd2036c2f786b70a323cf23c4c70918c63bcc74a8ebf27e655b476c8edb04c6392a2f7c7090dd2133c06d8ced1e7e146674a8ebf27e50ffe7708fc1099e3f0a124c3ff038a4b8ca9f8081284e338c94e81390c5e1c340af82492b5217bcb1a87f10a3117be94e81390c5e0fb46024249838a4b8ca9f8081284e338c94e81390c5e09241f692df2e1a22d2124d29d0bc650e409c870d21020fc2040c1c5010204d412485f50492020409c862f06560c143c485cb0712057c01185ef0e5623bc3228c5d18ea2294a008b39116a12141f68c8f12721462452cb5b13de2d3423b8a2e8a33577c452851898eb0dcc78f4c5d81021a9c3c4c24901020ffe385813886df2c344f08473162509260e280812a7e31749e340818212043c83d8325025e24ec4a39353010254042be8b69278d0206040907b025e0e240878023038a04240a7935318ea24ec8508249278e0c940e2802320b644c4350856f0f121c3c3c383fe81030e2483d812f1276043c084894726a602041b78023038a053c850872b064a0e241a688ef20b617d4aaf4081810209cc46e88eea0f744b4084802307124f1c89882b5240615dc2b786a111d51b5689886d4a0f311941398466a0e30b0c859506f8c2607ba3d8c03904da1ec481c50658072085ca6750618d8a13aa82fc75b05da1b5a825c1b10c5a4b8a652c5f907a919e617b822a87ab177c09285f5209619ec33c86730046329482f9061004e0fa42ac8ecb2b261a8c47e832f0b42008c90a836d01520f5483796b91baa2ddc83294e30dda14dc5eb81d7126d41be35384eb0fe22d62832cffd2a662f5a830c12503b1417e339904b194a008c85c4ca58c6a329282bcd610e8932963398679004616842ef812503b217d46b090b11949414646b91f706322f5a6b0c6111ac10f56b39925d07a9412e2fa85f907160e1c1978387071641e281fc0092c71266e26e899aa07b1694b5c44ad8b3a00cc167821f03c110de21b80c921d501a627a8053235e12b403448cf8b26088c46787faa04f164c7c3c2231413014c6ba48d991b228220e4c4d3039104068bc81009ef316342ea931123253dde0bf8131025e41ba78fcbf527ad2e9e5459672952f1ca485349fba5a236c23e1c3f508a60fe209dc12506f63cb42d5813b299a3e1c7bb45bb9d7e563209dd2b51e5901be1bd806f02761d22251d20f22bd04ee54b85a306f602ac09d85e700de37e404f80a10bf607148118d130d964dcc34d869d278e05bc01584a304520b5c0fb8ba68947027c05580a1204605bc9038d8d04f105be084920a80df0dec037413b86f601bc54b809f01423de44fd837b01564c6479685a3094605e46fc813b18b217f42dd87c31e3e138c6c9885523a205ba78fc37b152e128c0bc89fb01423cb404f813b1a0d1f0e0868d06827702ac36290230275128e1bd8a9701423cb404f80ab09461c2c3e144a386f627ec7bc8a9701423cb42d1809f01564c6462c954f0bfa49b42dd925110aa121478f8337030a00ac0d1846d23a21c942518d069fef049413f4a97824a5332184c309152d3de61bd8f7900de1d247c5c4e51f0f49446894f79824a1694a668f7781420f224fdc37b01561e0431f918f0e8d27064fd89c09e73014410a8d749e5b0dec3a44f1f8356052c93c4f178d7a2ea277ec02313771fccb13434b8696454c7e6843f1fe10d2e4c8834b058226ec82584271df9365e2cc8d969e23008c009801b29424bfa68ccd1929420ada68cd06103112cfe2ba856d26e631f2390cc8b167d0d2e78f834b1e2e10b4788430bac6a0c2a2f8c7411a321c8c39085f0967f4ce40c14b238fe2498457389ef16462d5c5ad8283167d3c766d2924f0e421d021e1cf790785346668c8740998b00e40198df4960f51549a5885c86b70e241ad8cc48a3f147c5834f0b9e0605a45164ecf8b52009c7674f079e8e024c52b4ef7896a490c4904a4b94962ed276fc1c5122a34549f24ecf8b422cf2766c7152e1128d62b7856b146a4652765c7810b461ccc31a867319c25cca75dd1bb280a4ec24bec97d1e61229654a95df0fe222940e491e69d6f079435b81d12d293aa633d960e9d3307949d04e758d8a3bfa37ec6d10d621bf21c6c38d0f021ddc38c904503f245ba6b1c69301ae358a733c75d24a9113eafb88170f7a203422780cc945b155c5164e658c26506a72ece5d07f1394615882b30042) (q (ReplayFast.packedGroup 6 0x4cac1b681810472503c6f181cb06b648b4952871309c625121adc1810472117c091878f2542072c86996e12606548c32a8685281e4cac1c387d3254a0f9c1ad80c500225614724827b1f023ab4535423991a258ac11c855915d108e66f1932b2c560db44688181260630c43c796e103960e3c1c389390e6a156411c867707d637dc44289270eee138c097850727bd08e634391a92a4655b4548895f164a2cec11c8f1292734cacb15836d242a06043c789a307da24e24d1c9451bc524e634391a92ada02a47c0493589a25762468c8d10cee1e3c1c38023231e1ddc1f583ed2dc224d46f18181186224e42be923127bd24e62f585df00461624493894483cf079c14f8f3091a34cac1b696e1126a4eac6f183872c563ddc0979215030230c43c781cb0d0e46a462a917321a63e0446885eb1271234693f871311c617b43dc8bf3290e234400381ae9273194432980231a1a48b467291bd018a011c72e4935986224d42d183870f1e4cac39a89050302072cb70888518aa008c34390ad0d3648b43288ce506da58ac8d4956d22e61564a2b9215127204d4600811f16363974ac08f80927330c449a85a3070e1e3c9958735120a06040e596e1110a31540118687215a1a6c916865119ca004400c948b2b55221633b8927110a1dda49ad32b0f1e0db4b7083870396060449a867712961fc249ac687235245cc4ff87f086b707cc137804306b5241e021817f0601221695293de8e27011c27092ac83031c4c33d81808e2724e43398181a6564c0c3c796e103961cdc31f8635242a0db49a489070e264c840c086750caa154c4428e131c2a24d41b7843b230d22165eb8c2f110a3a1a0c0c63f26560db439b8635120e4c8498192150f1e5b840e5871326921cfc6f183871b6e268c0c088e3134f26e4442ca2d2896271a0c0c18113922a1450e888514ed241e981878f26565b840e583870cae429c8b79339120d268e981878f26565b840e583871c92548c39b92150e262a5c48349998be62ae24adcecf29b90e26b078234836f155c0db873f0b420e241ead5c917450e26b5c8138836f06dc2fd8125194a14d40ae41b7824a07642d0812507aa120442791cd2c1e59fcaa695bb23b21dfc0db8389094627ac67e8cc10586357466e85532d2d24e6652931e91bf329434448cf858e2c9a446c033007a381a2c3c6670b0d0d3e13f834f04f51e9e761915e8def18a450c45b58066077c24687d908ea16d22ecd1cf17c912763028431194d101e03a802f0192101c9db421b843648f410c4489844a28da22ec21f1ae90f7e47781d8871b164c333843d22c6269a1a3c5931e710bd615d8f9e83f303248d74159864255d2063c7a705ea07e431a8ca50c76031c31f8f7f0ab2008ca9684e50f02084434781591d6a54a4795892f27a212243a288d7135653fc61742f583f2156405184e5018e1e0417a83e70cea11fc6098b7703ca07f4a7186b72e3a0d1c31a80230c76079435b878103fa5c74a71863f194a54b406384b504220e3471f83df0ae23b7c0f286b7149614dc4c68b6b14650f7e0f286b715d204445b5893708b90e360638ca5042218fc25a8665071a0f7cae3961f0b8a1bc4ac985d90d1a223444e8a2487bf3d140888936871b407c7498feb1c6a523c46742f583f218fc2ac8635194a008c31d952d0146139406382f50cae1954686884116ee53fc1c688d706de256cb0f86f129250e368018ffb1ffe30bcb2e86f116210bd665295fa83f307e41ef863b0f02329401182f502b23cac1fb953528fd0bd63c082f50c7618d401181f921aa0f7c31f80c707ce19d46548d491d42120c14d8da1071a09c437b41f987be0bd431f863b018e18d43c08ca5004612741fb8675195207e237bc8f10e6e5c747578ae883f31bdc2c488f103f21cdc39394150ee7062478546f78d4613aa24ec78100be0f9c2a643df994a08ba17ac7810ee61adc0f283de818f0bd4063942687bf3294609868885eb18fc05485550c7618d43c08ca500460f7c33a86530cae195467286f702fa0dcc8d581b1093a338c17582f4893b008c85686551a1a12745a583f687bf18fc05483df004e4c521efc63f01521e04081927d008a01e4b0d893919660f7c46f811107fe1cfc27543df8c7618d401190bd21aa0f7c6d084e124a124e631f947c8dbb1b745e146f78046339482b45718ae2401c746901b0dee38ba226c1891459101e414879500a6113420383d28fcb51fc9bc4503887e140a3c4c78926363f4a3c4c4bf09964012244d2b52b3d08ce93091e524f6122411947618a1245343ad929286b7470c06242b9a3724bea0d6c1a500862fea0d2c1ad19fa0ae40d2835b19950ae60d68cfd011a069415c8cc1034a332c02094af292e1f7c44e81a686b7134467341a58ec206943c491c106b51e260d687690ec251da1adc0c70ee606dc23c92f719b25acc5c340c78d6e0794063822f018e06b468f40c7994a06b467e87730ec202343438cf907da332c15c804119821a4c16180c719d906ce443888f22aa1eac11f800300d506b635b81ad06b61e246798cc317ee06cc37489a3247a193a3c4c35b035a0e2c1c38305287e25621adc35b0e1650aa1adc1ad285606ce1c591310d6e07943b78387050d06b635b81e504561f94108838b226206cc1c381ad1272344c1ad878892732d7c452d37f004d) (ReplayFast.packedGroup 6 0x252a4a0c1a5128124f60d2893c84a706941294931834a24c2495c1a512551a8e0d286a2924f06944934923834a248a307c1a50c1d242e0d2890a942706948a84905834a241247ec1a511f9232e0d288ca91df069447748eb834a23aa474c1a511d123960d288e48d17069434540e1834a03823bbc1a50eed06ee0d281ba938f069481d4933a772126cb05444f834a008c8d188cb19c90caeb2c815c82af3b947788e0317ee3e1a083c1a520ea096a076cc83034a1dfc32580230d8a1b0c35e96a7060a0cb41958cb30eca3afc9f98e4901da08dcb4082552af630cc04080110042055c08b8a47069a1cfcb4c8a7127d61c2415784cf142503b6b53832d0c961dfc65987650d861af40118ebf27e63924083808101da1cfcb4c844f2cda29c47c089ab2451113e5238f4d18cd03b60769274820f0694b53832d0c961dfc65987650d861af40118ebf27e639248cc86451266192ca2b832b065a0c141aa835306fa5a640af87cf020e3e044d580da820f29a44e38a7314c229b4083877d089e4efc4ab916686ab4b145348a6714c629941aa93a299670694b53832b065a3a5439987272d8a32cca0a92c51981330e7248a7099835a646614cb3834a5a9c74a96992d8a1c8c393873306560cb435e86c30d8a1dfc6598cc1258a330e5388ae915f24fba660c1a50c9638fc6e982591dbe11341e6c011079932ceb3a8e7699431f4409c425184a24cca325c02305c5113e0e1864b016e113c6d843df834a0f7a63ac7631ef527e60d289f88177069412c825525ca02ec47249f98e6a4ada3a8c01100421aca173c813101e1ffc400875105cd20260df81c113f101261e380488d671acc903463da56632948d4444da09a05a422646378c7a18dc3c38ca50046472a3e0c1a50c321cd4474968116791d2e71a84cd1c591c1e3a087251e39155621f8c8c847732945194101820227fc80e8809020227fc80e8ff311c208ec7788125122210bc74783ad825e18b211dc10113fe40744708ff31c92084411d8d37085e405a11dc0f51c6200cc1d6804526fe08ec25a812507ce3dc42aa94a101523f9c03b8a4302be014c7cd95170f81040672481d10e0e3f5c63a901d1eaa328407a8911088a133c747804500fe11e4053815f04ba1d2c4b5955302011d2e2d5874b0791328677890170e0e3f5c0238c75203a1114747807f08f204ec0534c758e0e3f5c72488e1034a184c092906f2c3a11fc33e94d7082a59dc00c8725178d202e092927c8e0f1c1c80e83b91013009c4704707887e405a079c0f30a5e58da1b4c1a5196508fe0c0832e80070ccc15f85990c0e0da4404880b22aa1f7c11f800303c517960d287070e02179449e922a98c712e464f4c5d9bda1822626d3d9107e41e261ac65527b25ce21c6c38d18334cdc81c4c058de23bd2034c03300d12fee06383c8960f3e048008e871ed2255e01c8599160d147e4ab851f14590a862d982a086030694022830097ef16642c9901c97d709740ec49eb856a46ec00d89eb1d652f9632b929a966f00cc10a94ce9457167435bc2d914550e2e2cc87ea870f13d45f241a5a84e069460c8cfc834b52bc0d28b37180a30d401c8bf719e61fd43ec879517f6330c5f586b703ca0e2c1c385ab16be0cbc67393d519a130660d28b3717ee33cc61a8039294e330435b907119cd301635b8bf719e6069461a86e920c92fde5fb8beb0d6e30142728cfd0b3a3ce2602d03d17d52fee182942a97d7509c0d28c3517d6332c2208cec97d752bc0d28b3728ce332a5f2d49128852f86482871697ab1df4a754bc38de60894a604b87a142119a5b5ce91019240025afc4df2a7503fe02885bf0de203fa5a6c0510de25a7407fd23d152d002e00580fe95732f54aca4aa1aca648ca4e9cdad13a52a5e10e89ac94fb1a4c9584a6f82c63a1a37bd4b724c518a637b862909b6130c87b4a3d838236a251bc693147a35aa4f2c05313c91ed665287b494670fb434347b58bfa00744274067819200bc3d687b500ce001c8cd42cd9f425d045f582cd0fa23b82144c64d0511220e3bc88828fb71f6c44487df113a452a203c053080d097e2cc825e945f020c8508418945700f462694411e121f8250ec0a52be202a24ffcff3085a405a4f5d6c32991272625d94aa92ef048c49589768203040445749b9994a32824c4c1a5131126ae0d28f768b77074c2dd4219806a08623b7c76f1a6118b60d2862c8f1f15dc3c746dd8b0a1b724d1cca51b3503be0d080ee91f7069447d48dd91ba4baa4afc7831b7124e63b5905e82df04740b746e186da4c121f1c6e107c51da602b8d7a8e5f1da46904207841a15dc0e8856b17c2081a19fc72f067d092e12580a88a9f09742a745b9842216e21dfc597077d23462d593c2910b571c7c0478f8ade576a38fc3532de115ee2bd871e8dbb15dc36e40ef836203ba344c5a32305117e2d3971086d748acb2d435b8d12329434342398156071451541f3ac4e008c3c087410d822ea20c0d6e12606060411c845f2a463924ab08a9103e6060411c845f2dc24c0ca918e492ac24b8c1ad81810472117c3288653260630c499596e10396008c1b691290fe2300467289a4868b48f42df41f3830208e498181cb2dc24cac6f1812f08be548c3c792a1070e07cc1b590d3120e09ea0f9ce49281e4a841a281f31f025584538435ba42a)))) (q (q (ReplayFast.packedGroup 6 0x218c433879510e651ac5078d888ac315242a38d8f1842014c1e88833105e1f8c43a8561141f111429d482d8a92151c58a882f141e20b46c74a0f8a8e1bc4a358511141e35fa58ac54710ae21a4b5f85110de2371a512c6f10a4d174e2668c1b099a15242a385610fb21e54b518d888ac326546ef447b99fe15242a385d307d615846b28c031aae014c1e8882f10d211ec41cc5470a2515862e983eb19fe00ec2218e77104621d42b08d8509a214ec6c44561807639dc40e87950886159c12e85490a8e0f3c2b0918c8ba733fc2b3825d0a92151c2e98d6f00761a8c73b8d8f103a20843ca8895079e15848848dde8ba733fc666803b0d4639dc2e996d71039159e2b3819b19fe20e46ec8d7107ce0fb46c88de9184a51ac2c786f10f2a221c50dc223298120e62b38cff0a92151c50d8a25199a0fb46c78dd71842014c1e8882f10ae599c1f696bf1b8e20e42228dde944b0f9c1f58d6e9437159c50d83e71999286e67f8ce90de2151c50d8a250a22218c42896bf1afe20e42228d88944b33fc2668d88943733a437885472d6d265613687fa8acf33fcb6486a30ace00ec0cd8cff1ad620743ca883908863644424ccc3184920e62a3879708fe11f47578bab09362e8a3cbc5490a8a151c5cb8b9909362e52351ccff0076066c1f586bb1ad61a8c4118de910ea110c29d8dde8d775b2467f46a399fe00ec0cd8d6b0d76208c6ec8875088614ec6e8456799fe00ec4ca819b1b9239dc40e8795081635fc1f58dc70ba636f2205ccc3181d066e0cd8c3719fe04942058a1b0336159c35186130f1a3b3c321478d8a923b2423f84831736025c50646a399fe102c50d859b1092335a2b3cc4b0b3621244bc8613007626544b785671a2225a42e9c4d10d75159eb0785df0f02564c33986a28817337c2d48125033633fc2a4961d07ce0fb42058b150c2641bc33e847f0f1a33d4674802323961e5a205c3ed07ce15242a285470ba636146228d8f00ea1bc441c851110c6219441488ad0816159c5124839896a13546a38c6c8ba715242a385d328d620b61e880531841174e417882d0f2a21a441c8887179233a467a85b10b1e16a42a386f10a22174c25a84d50cca351ca6e8c60962b151c6d38d791b3e1bc4a35882f10d2144425a84d51a8e31ba50dc1250a92151c6af8ecf14360fac6018d5700a60f4441688391abe19eca6e91cd14ab32b45e48d5a943735940cd8c411abe049467f85491ade1bc450d847d2632009c38a8b1514aa02645ce4a1b824a009c38a8b211436025c5da4bdf8cea553235dc5470d752f062a2842f2d591ade11186b68d771aec6b54a178fc621e23a7ca831c91066e0928bc08327038c3aa85450326066c3a793192c362f7c91c8a1697832f0405493191d5e586c4059429239a33bc666802700862fe467a96072dee26ca5e0c12501524c6466f80a908fe15242a28d1d2c362f02764c549090611fc0928b129d5f1d542a2819303361d3c5d78b1d142e3b5c5ef4e9590ae5aaa73cc03b1cef165ca5d4cc38a92151cb514c8388525ac24fcc73b13f1309e26681a68aff31242bf97351f66387c870859907d246bc0298fa48aff0fb48704533a5c611aa258c2b129360aca1f2cf8119850de672481cf8fe22a42014c4b51d2a00a4023891480533ad425a81c507924e141f2856b0ade16a43a483e724d60de41b9891519060adc01481d91cee3452014ceb50ade1d241b982b724d6320c3e98379096a12c42b69319042258fc0e78eaf082a121433291a31eae09542bf8e7923ea309c01491110b62133425b85331f063b247bc90fc8aff13dc58d857e9d5f245475a81c500463aba75ac1c502123c421f2c4b5270a0f242d4926b0e9215bc2b581c5004612c491683f7122a05d404783e51d5f428468a8b3c9d2b1694b5c89149cef430c1434e4b9b6255a42284e15838a008c933934681fb00f407e81e29c27070cb1d4e078046251c1218e06894f4b2c2534249838a008c124809f0142023c0b993469c0f408c0dd4df7a53e4a72597c557165d37b631d86351995378e88783f48f9705143e54bd594ce32ca144c28923d62f526b9d4c700a6538224bc70b092e2d9251ec77b2cc228f2657c33d1b5929361608a4c96b71664a654a198e9235cc3a04629943218a47938ef486eb411c1618374838328b40e081bf13b128663148a191dea13047924b53959e00cc6574b479ba65a0a4f7cd631a7925de4f78b5b168e4c4c5a9474b8e9638ba0d2c1a512ed2f860d28be0920f06944834dd3834a41d26e7c1a5209536de0d28eca974f06945d34dad834a36da6d4c1a52e292ffe0d28bfe978f06945e34da1834a37da6cdc1a52b7534560d28d149b3306948e24d7b834a511a61ec1a51879338e0d28ce2868306941a044c5834a13126a4c1a52a1526de0d289b69a63069485c4d21834a42ba030c1a500c103160d280c49a3f06948124d13834a5392077c1a501dd23460d288d085f7069417d4671834a19c267ec1a5231133e60d2971e8d1306943444cf3834a5a02676c1a52e15185e0d286168c37069430d4ce7834a485a670c1a5267d33760d28da099a3069478c4ccb834a5472660c1a5223d32ce0d290669953069474a4c33834a4512545c1a519c10dfe0d2837e94e706946544a67834a2a2a047c1a5011d104e0d2841292a306944a8494b834a) (q (ReplayFast.packedGroup 6 0x110413494e288ab11042ab82690336151c271842b0a5214ac3b181a927722eaa220c5450aae09a45d7842b81c630dc21584411b4509a62ab826885a34c648de426984d2100c2a482d117350e9669484cb1a550b4666f845304d2100c07183b903360b446d2840d130a174c0cd87d31c8e168c3e142d199be114c1348403297a174a0e3c5490a8a0b442298b991bca1d6c0e342d18a0a0b44283426984d2337c61b819b0982138c3c6819b19be184c39c85a701c60ee42a285471cca007439f873316ee02ac22a845f19a20e942ab8bd2874b066c39f8547280a45b40cf9317074a2d745b88b831cbe2e3a260c19b0c261ce42d384c10d36491c6d2873f0a4a02ac72384c50fa513060cd8cdf16ee11fc1f1c1251cc909a60cd8cdf22621f44260842f00221a741f192470dca1504134819b19be44c43e884c1085e00441f185410bde5b6c2018549173515060cd91310d3a337c3e884c107c627d4923440381c630dc22184411bc10f8e2a28547280a0f8c229847d080513060cd85490a8a151c271940522fa2f4c23e8bba885f1f4434e860906e63172201d3e917a50f8e2a485450a8e45f45dd426988321e0c30b41c78eb224ca071c26901c610bc1ec8023080630dc26081c718d6066c6b48d0b1aca48741f18507099e1a5c2b38d5b112635c42228866885f100c61b842f04d215245cd84850f1a1502201cc37098209a40719319038f31ac2a48565080615840e38a488ac315240e38561137d15962b281c7149d15960e389c30ac3025c51681250a8335c42228d68838f05946b440e3885e30dc2a380e3038e296c5d580951429071e2a4854708fa29445cb80951415038e134842f098235a498c818906a630dc07187550a8a151c5e98bab0b820544222847f03062f6450a81c72c822e3a134c4c104d210ba29dd6bb1afd0f0e6618511105e3a546de42698a760fb41f3910704d22fbc63683c318fd09a61f683e7186e2fe42a085611b1e34e4111859304d20b4c81f8d748ac3330c41987ad00a616fc1118cf48a830f9c2a088331986334a2a0c3ed07ce15046c78dd70a22133c6ef45418fc61eb411189950a7e520c6c8453f8e7e066a29dc3ed07ce30dc883853b02ca374460d8d891bbe088c28880fb16a514ee2a48bef18da31fc2c982231ae6024c7c3442f8982357c6398915186e331cb478165033616ac2a48547149e294c4808a5b085e11144bc8c530c26391c9c644dda56a355a260cccd08f74ad40cd44058b220f021e1c2231c7651aa0cdc47b186e33fc0cd936b19d20f0c202819b19be33fc2b084c109ba145e1f38c6c89bb33fc61d8bdd10d9130667f84050ac2145c604440599be0f0c1f68dd707ce363c2888c208337337c1e183ed008a066c67f840509ba13046f48dd709765afc42d87e3095a48446968d5102fe02940978131125513061e18cdf07da101426e8cff0d2215142a385170a76361482084c11ba114ee24384bb1059145e1e183e719bd137667f86910336308460a8c2509761bc4b5f885111564692202ccdf07860fb426e879507ce145c2028c208a2f0f0c66f84dd0f2a14fc2708045079215bc9238ea107ce0fb40cd8cff198636446c780e70a8e51ac6c286f10a2e14ea29fccdf07860fb42a38c0f1b8e51141f38d7e89bb0f0c66f83ed19fe151c43184dd1b7a573c6e344dd910e218c3ec8cdf07860fb4022819b19fe138407383c907ce162c2b792471d42137429f853b1bd236443788a1a8a7f151cae78c208a7748446428d5116d2159468144dd99be0f0c02284e10792162c1f388870fb20fb40cd8cff182a37646eb8d8524222f0c3fd8d451a5209744d543c399fe0f0c59886bb0787225c0cd8cff0a8200d443984dd106a14ec29f8dab084e0f0a29fc043033633fc2a29429135e09740af817f1aa60b5429f8a172a8120d62a08897006a21cc26e8043033633fc6f088351b4650a44d7825d02fe352c16a9364878733fc2cd83c289bb150444b803519fe21c426e819b19fe25a46e84871833633fc63d853b1901150623d819b19fe15146208d711ad215046ad88770fb221c429f815f135e02a4635825d115d21de23d8c4119fe066c6b88d690a82356c2a288770a7e057c4d780a918d6283c12e88b30fc622ba43bccff033635c46b485411ab611ec620889710f221dc3f188b1141e26bc0bf8d32941f33fc3ca8cdf033635c46b485411ab6225c2a4854518d6283c6ab845309e22ee44af8bb6941f15242a3805307ae158c16c913c912f225c6014541885a150244bccff2d92225c60d49698a76376244bc19b184a33fc020853b8b3614ea439ccff0b3611ec0cd8c5b18ae14ee21f83c3878614ea3b8c07f00fa295201fc035007e2fba26ec4dd0a8e1dc241acc83106a5222432c54710e61e5a23dc47b19fe066c6298cc712d221944b784cd141e21e443a88770fc6225c458866d252a309c69f8c89159232c2432c96909765afc4298865107121ce5d18403173d219e3518ba2909315242e0849b17711a8e2a285471756126c5d745d38a8e2eaa2b3c0750a92151421796a9178115862a386f1187e51aa288c5490a8e5af223dc19b0ace097423d85111ae200ec3518d911bb2066c67f84d11ad620743ca88488a23066c67f83e707da36446f48dd9144a309223dccff0a8e11ec1f383ed19d2174c2b086f10a22) (ReplayFast.packedGroup 6 0xffc1b98403242a4c640be8177031a0fbc1bc88fd1a310fbe53395e705222eb21bcc3792632485420183ff06e610540e7817d031a05dc01183ef0e6e41746988cdd05f61dbc9308471090a39021f7d319082a0ffc0e78403242a0dcc0be818d053a1a9c04683530e821a0c39286d307de2c8c4bb43ef9d9a13c4177892b02050de620a81cf08064c6490a83ff06e605f40c68a91053b1fc417496f6831b0d4c7248379190e1d04341871b0e4a1b4c14a83ef0fe25b6414e818d13962a745568aa9050629e20c6cad12a2a203c4008aa3031a471c53f43ef950e2a14549818d14ed0de67248a910fe25bdc175820d9256040c01341cf87fe100c90a9319041a1dac3b28379039e05f40bb8bd51c922a44b7b832f007603b20e7c40307fe08343b2841506e6057c1f781cf19664834883801b2926587c88182b10b1e136c3f88d632ddd073e1ff93191c9207140c1957d039d0fbe6858e8d04c23dbc0e2890286f3321c106c3ff06e6100c01192152632252c220820d07de1c8c1bc841507fe0dcc20184551f020714390445588060ffc1b984150fe24c640be8177191630cc9309697090a575a1f7d31908060ffc1b98741041b252c39b8cdd0fe20fbc9f985c5041a497485344418d06337431a863b0fe2474c19788e1152110ae4dd890e882b102c3f883ff06e646fc31483ff06e646fc2148403242a10548308afc882b4c6420183ff06a60dcc8df89e10852102c0e1842b101e2004830841488570e441898a70885348546fb441586e62bdc1a9829d237e471c6c98b168817100c98c8ae8861b2b84531824f061a192c56e440386f604943a443d7994a366a1e1c1d90bf62cf21ddd2331f010e963dc84092d150b4633a875d0433184c011863b0e7e237c32a86530ce642b420a958516ee550c36e80190a9a0fda0edd2230a59071e09781311311066e01d87870d86008c78b403b994a00ea01fc635137100ee01d803f199d00ee01d81938f0e1c0c49e870b0b4e008c35e90ad1995038e25c8fbe807f00ec01f86c526fd00fe33a803b007e1ccc654403f80760dfc095403b8f0e008c31b802b0cf63b3c31a91ca8057329496340098b46249c2c4400599d200ac00284d30011001601580050076066c01f8d57008a4e1426f853a807f3334015803b033616ac02283e72d7659444b7402b800a00ac01f8c730a2e31aa01fc02b0076066c01f817901c601fc03e813108f61dc46018d251ab632b441d8033043e1fb43f180a904ba489c0ed833105761f4468440e3807605e497b403f805600fc01d802301c6064c0b9808f219d064e01d92f701c700ec0cd807900fe01ec5098c290a8a151c295931717a500fe00284dd033500ae01d819b007e1a6c63284e3248e038c0e681930076010c0cd84e30046039c168802a832701e403d8a1281c700ec0cd84e301ce064c07181792219064e01d819b0046039c6d28043000a01e4850802b109201642658d8881c700ec02180e300f605cc05240e38336138c34d8a13248d00fe020803f0012132c6e040098a8e002201fc5470972144c2a2854710c621a442888230856124a004d51f1b7500160028009182d00160028cfb000a00ec0468ca5007e04940c980a8807f0f8c0cd40058012038c25a80051aca14446014005896a071c0028597007e10fc1dd881d0f2a102c351847d0f2d00fe25a8005043200fc1e0881d0f2a330c60d42198336138c6e041c78012357c606859719861e5440e88c1087e331a071c0e3000a071c6078c151836132c21f8864838f071c2cb800519861e5440e88c1087e370410c8cc30f2a20746e88d6d078600ea10cc03519861e5440e83c110661eb40cd83a51ba235b410c43a5800a370210ccc7b193a4a2410c83a48787368c63d807f0086039c97b82d7014d09a6019821503bd071e2a485470b2e10a4641879910520f4440e89f281c73334004c19b0b56001401d910f096a137c0718dbc800b066c2438009000a374495a8c7709860f0c60a4005801200146b24009800a066c00484b5096e12f40e392b51ad100262a3800928a2214a004c5490a8a151c24a84930012158c1eb882f10d220e20e3c03b033616bc63540058a9215142a382690972100c24a8493000a071a201c5490a8e214c42b882b10460f3c1e8855b125109a613484bf1ba109a6201881d0f2a09a2201c5450a8e100c24a8493000a10ae2af83c08807214c4158269998630520e3c0090abe24341e840e38a22303a01dc0e30076115466f819b0a92151c23e848307c6100c5ca8797038e2e5a071c0e3085609a426c8dd084d310ac1348c76885709a421580e2807709a40718ce9007610ae26984cb18f500ee61b842b08825abc414881d01c600ec1de444199d210ac13480e3186e15146d18c6f0882059429e88751046206a220c26901c61104637445f87b252f222ac45519be30dc22f847f0a92294c5cd80951419117e22f825d098230dc22a91868983066c2158e650805117e2608455186e1184092840308be293a260c455186e038c2218a4f0982059467744c184d23192230d1ef1619117e1348c37190205946f0445584d2151422a840308c22eba22ac2690a7e0622220c4d31b3d09a6134842b0336117c34d8455248e11042ab826919be15245cd92bf0352130434d92470ed65552260c1ab0a922e6c1ec846c88bf))) (q (ReplayFast.packedGroup 6 0x8e60e2812d032e05dc00b822d0e76249c39a8777047206ec0bf92e284730cb4190812327be1b9c2e2822e845b04b48d88196838f010401e8ee2832f027c09681c5004637e49a783ff02e6065c0e388f3175a0a5c61e41c782e6043c08481c500f2251c18590ce832f005c096934f07fe37e40cb822d0b46043c0848111013e0714011921526320cb409781c725124f049b9892b02fa42846c993c7219e4b1420e805916ca0a9c57c8fc0845b05cc08781090222005c04f81c501da1dd411a8321038e08bc4a38922832f268c8ba412d922a071400b802302220424087812d06420cb49b98775032e37e468a8175128e428433189230f21065e04f8109021e04b4097801702220cb49b9817d1f020c8421781c52632057c82981970eb61cec0c381511b4a48b458d8fc11eda404c0018f96832f1dd468988d1232208ba0bec1c51ba6095a096c10f002e044421793c7013e05f439d8735025a3e0411a8115240a55b2096c17d002e1cd439d8111032e1dac096419782fa05d400b87350e76043c088842f038a027c011921525f61ddc1088235187a168c32d819718e215fa0bec10f038a008c11c8019228104b611a811591d2344a051c9250e3e18e2050c0a1200210cc80c40a181423f3c21c8fd4814310d49aa409f824a0dec13f80a106f6385409280a3038a01bc09d837b002e008c98c81110212043c9b98115299a027c16b81731bf2408c724822f22ea06ec850848517622ada08ac1c5145e44ac0dd9023013e5912051c0170d7a0494037877f00461b0c5d4837b0146036c04081c50212043c13f827902e633cc7038d8c81470494037837b269e5a9a00bc12d02fa005c0518138802f005c08a9161004604b40518441242a102c98c81e9890a11c48008fa91ffa3a1c634844520e5005e08a874902f605d409680a3002e07a405e8bad187907a609680a3002e04543a4926b0656008c86741dd99360bfa08ac0170816028c09681dd03d21cf40ba817b0e6e04541168cc105f23374767954c85f3299c01182f9037602f4867432b82f605d418541158b42102caa68114861732fc61e411583d205fc0ee840b0146008c8e684a3018202f408a8d47266a06da0f4c40b014604b41d8830a83bb102c0ee872706e60caa0eec0172642102c09682112632120424284712006100c25a8409074a3e4c2ce81a711661f8c0ee81e902fe30ba201d3190816121400b921508e23ff49908f69200612046a38fcf09ae0e9489a897704c22b9a00bc403002e102e09680a308160e266528234802f04b40518389002e1d2498c813902fe04441ea903d04690f5635783d487130714011814f26a60dcc1268455030a3b04867401788f6005c051812d0cb60e2200bc0a3025a008c738829703ee005a23dc0a3025a18541c444558e4e182a220c77f0be110564ad9260861705742fd871085e71e0431e417d814601bc11a410d8bf208d2051c10d01462452086c2f306e604341bd812d29420c84158410d82fa01e4179837b0206028c086812d0422057c185417d821a0bcc643817d06e60dec20a80a3025a084498c815f0642338c3f88b39061601140f880a700fe33647fe8fed2bae4004446947286172fcc18542f38e92043620a810d0146485426482f30e7a49440e2820c85e7043420a921509920bcc1d8893d03de009a179c10d082a4854264873702fa11043bb80270b52040c49582f3024626da220c10d082a48542648dff004d1056096840b018e2292205c12d00461784186c781190e1a0a051c0a31e5a028c3a480a3025a008c18685e10816169408896b8881705ec1b980a322c2008c98c815f0212043c0978d15128e4284129848508e21abc583430d8146321c8ba817502f60dcc8b0812d00464c641178a67061a10543ac8d15219e59c42054415a63204b4051916106e6321c8ba830d0e821c8c205c04702ea05ec1178a67004604240978d15125a28bca0b89b507ed0c362d6817502f608bc5338023064204240878111025e3454867892d275642843f28083282e121423893a70dd9028e0518026821b0cb409640a38b52011c09d812d00464c646a380a3096a031c0868dff090241bca6e89b520c64d4c238840920063fb47c98ffd1ff2069c4238be6849f093c186864b16f229a41838a6487df07149f2437982e6053c64a412d825a0de20c6c8f505f504b60c68111025a351c013412d880606348b083790e920dcc0bd812d1f023454084810f025e251c2fb412d831a044420193191632100c98c89e1031a0de43a484030e96102c0ba817b06e6458490a931907de0cbc5d68109021e251c0968b1b202a1ac459043ef990e49ac3bf87071a3e248447180c91292398a1bcc40303b1063609c818d0806008c90a837909e216946fb877f0bea21f48f188ef1bfe31f21bcc915038a06341ff8023242a05dc4528379175a32ec19743798806373a0c6d215031a1dfc6fb41cfa5f625620c6c18d039e0ffc20181c502422d1c1f7418d86f2063420a910329260b6452f4379831a073c16e841507fe0dcc201815f1c920a741bc920d2926440c883891109b629f447082e91a790de60e78e4906f20bc447043ef86e6374c2b4874086f3100c1ff8373082a073c0c68e4906f20a740af8cdd1c8a1c2489b82af09b6441c4f7437985ee24c43bb888500424db20c6c1cf082a) (q (ReplayFast.packedGroup 6 0x36c34e93cd0e761cd40ea801102660ba447882f70b1208e44738617191e022c0d1814f0f424e1436281e8826716ac39d87350d3a0754099890508261b8c2e490ad191e3f8c1fb41338d3a1cec2d5801106e20cf406d93cd000607547c08133029a4e14b4784df046245b40a8c9371ff905360ea869d0e6a1cec2d5833d026616241b880db279a0534310808b191e068c0a7d3170909053630b82ed02970fb459e4133a15a28cc5d4411fad2e2f8c18a9566821317eca2640db8006036c1b880a881df519c7ec803316b5036e34e80032b3902be478820a813f008c856407da70a004c6c14029811e593a012c281015e3afa00bc2c71f5d000e00b80030d8a044408f8428800700a404f8017000600949a994a12a5d00960148109038a027c00b807d004a4dcc645814f06e60612012c0170d3a1dfc361864b010216ec4a540038052027c00b8023278e00940018c8b0aea15b430c88eb26e5000e00180290212054c04f8017263216bc06d85192aed036e574851927fd00969e380290212054c04f801726321d6c3b1876b022a1a0c01280a301b64b1457440db9916036c9b94025802e4f1c014809f004a05f464540258ed61d8c0148153002e008c01280ef0b564a04310818a81df005c34b80030212071486680ef026500960148177002e1a5c0018109038a047c04f921502a21dbc19786cb209216ac8668eb51b05000e9e38029021207140a9811f013e005c90a931900061a6c0a5802502a20cbca26812102de1cec39a817702ea0bc40a64175831a0a1a0b7c0a3258a2b9a0a8c7030e16066c076414b802e1a6c04f80232466322cb0d85750ada18649b984ab0db223aa012c10902a6047c04f921502960c24b71802515cd052e08492e68007027c90a93c7021207140a9811f1b26000c0a592c90611052e7d596e315ce2d5c7d780250a3a48cc7d3400382a6027c00b802300061c0c3858150800705bc04f9215278e44d40148109038a054c08f801726320cbc9b981211916000c0d5814b0ede1d6c3b1876b022a05367248ac2829706ac3ba828721863524022829104722a9a001c15f19da028c0014029821207140a9809f002e4c64685814d127606ec0a581752a5e060c11c89031f0200a458c4151a71603b2014c0170212342c0e2814d0376052c04f81512d3600a4866418382a6027c98c818282eb005c0848d0b038a053449d8153013e4c6434b8cf902ea060e82680a315d105d600b81091a1607140a6893b02a6027c0ba8f810e4205f63e0937282eb005c0e286970212342c0a6893b19f2047c90a809f0eb61d8c3b581150376052c0a8969b2632093c57496e30e060cbc36582f10b5639248668ac2829b06ac0c14109813e047c0c8810f021207140a98017242a4c640af817d085e4f1c0cb81751bf2449c0c38151029a36940f393e51ace15d475b937283cf413412f8ae915f23f1c73f8f61088a255a0bad3c702a6047c04f8017242a4c641a9873b0e6a08e40ba818d0c8a240c14983031f02093c538820d15c22b6457981e715d508364f0850d196e2b6a0cbc10f002e05f421793c7013e047c0c88109038a054c98c875b0ec61dac9a7811502ea06ec4a382fb04a60f920bec09f023e06440a9817f269e05f20c8c12f03b105f60b9817f021e04240e28153023e027c00b8023242a24ac4c490cf128e299c0c8935301024dcc0be4191a89254bc181835504263924385828682a7027c00b92150e7e07140c88197041a054c021812f06d1054e9bf81c524a234bc0c2893b02a2052ca97969b28ea4334051913502a62d5a106c1970322071400b873f013e0444928820c832f047c04f81d88323071400b873f023e027c90a9319031244bc0c39235022205440a683790fa215a4127819703223e8457c8ade832f369439f8761032e2c6c381870b032603b216bc7330e7236dc69040fd91b6549a001d2c504be03f47df900b1f2a000c7b540fda58a03f47798fc71f3a3dcc261833315ed03f62cc80fd1dba3b840018eda81fb036407e425fa00e40647b78fc304be3e6208fc2d7002e047c39f85a7031244bc17f8697038a0444a2986ca85ff005c08f873f06164d4c17f809f242a4c64195869b0d7a1b049168b1b032d0cae00b811f0e661ce43bb893d0b4e008c2c48ceb2b0d0c2e00b811f0e7e027c30a83ee85ff005c08f873f013e0b5c0c4912f224e0de40e281ba85f31a7405142d7802e047c01182d7065a179411a42d7802e047c39f809f05ae494c1c481110a690b5e00b811f0e7e009c7c588a4854f04bc49642839f3a0b047794005800a0e1212bc00522b90676002819c84731cec39a8776845b3ecc21f8fa2832f3f0457c8ae8825b4f4c0bf93ea823f047c11c876b032e005c116812d02ee1cd439d81c526320a0c12b865f045e23d4a1c8be507ed0a0e19086610a45095e1908522823f08e4116832d025a065c0bf80170e76008c2d184a50bf2095c34d8b5f191e4a74840811f1cb9095e1168239002e17e4011812d032e05fc19684a50452168c04f83730642515c39d835304224c646c982572742323c32c955725c6474415383ed07d64334ade834b165e2e845d28283092d0a9e23383e9219a56f44c38b2f17422e9458d828394060a0c5be425784520c84a2b832d02fe16dc0e2813525c650e49788471090a2ffc7fd84b50745) (ReplayFast.packedGroup 6 0x8cc3608d7b027108ce0d481a1024230f40d8811d295a04941ba910d219623ec3a88a9b0466155c822817d17ca0fc200fc62f22ee06a40d08121187a0474108805b03620744b7c82b100060da400f825d048204941198e1f1f4a3914504401f8422211412682331c3e3ed47d2859d00a635d4054801e86d345dc3178121023a06c40d096f92376048c10885fb027244346cc81bd0aae3eb473e8f071f5a3e8c3348faa86ab0844092857e8697201468387b72e8204940728c852d190cfe3bd86ff117a393a19dc1c3016e1d3497a429983ea49349c4932324de1dac12082991a3e4bf2199c77f1b710cae13f844c856b00f46ca806a80ab01543b685be83df4f2c99080190e4e05960578e48829705941064103824a41bc6ff8464818310e42108ff4817b36a467c4077824a07bc30885ff109e256c1f3961d20de0fb42ab814b090a33642259117035602f406092bf0206057419580031c92269c7468df51ce63a147478e83159a01dc15a432bac3a213c0f7861107ce41bc88b80c1182605761918bc70e721cf40ae414b824a052a17ac2cf05e90c2e482841307e90c2600f8dfa8607011405480a5024a57c217fc279015106d69ec81b480171ecc3e28165088a002a17dc6070b3200e43188ca7269a2244031884c85ef374c82942e58f0204e41728ca5235217e40c28657004607642f585df07da11fc241812b05ee18cc1218245001206049119351233a2e9c00781c5014a25641cf87b716a10bde957827b04f2068c0d8890685cb195c47e85f9004607642f585df0b12091476192ae833b050c0ce8807067506161728657004633841728ca50f0e195c011842b05ca17a42ee85f90cae008c1f98689074e41a4122818485cb195c0118258856f068c99442b5906e531a154cca507c506be039859f04c206ba148c223071909ae306822304c6108c2c3425f8f764564a6041858f0e17a42ee83df07e631d430e818484b337b49c540418d2601041724255a7ea55f45ea42538e0608e435e86c31d7d093e09292e8841b155c52742079fb2454c7e641e9974625b45da41d383d2074c59e41e98c2a3aa20e9c1d30cfa256a0e9c6152a024f2c04281d311ca444c12a87270032422c6ae822e83a7185412a872727960214010801903a63b3c4de81e912ca1cfc39e80af196a35748e541e98e4e0d3449c802703de587438c41e781ca53ba0cbc58f0d6d06462d8838681ff087407f418d8b461e046db8ed28317081c72441878eba1dac49e960e82f32bfc7078ada807747b44b3402980761e1c2fa86830ca2503c700802900461c3c1f083f50b56378a0b9c6db27e5054e3bd8e12811f18fc0a980a880bb146477184cf1fa500a602e804308fe00a4a3880a52c9e01e403d88e52cc500a623f83eb0f0e017401d817902e600a40479663025e4a844a0405d87d611fc02e964f033623b202ec05d253a51c20c2d3dd04b1060e6ea853282fb13943a0412d825a4faa0bbd02104c63dd20bac003015105be800825d04d631a44d58fbc82a331246fd414f9846544a096c25d025a4e4c7a0414da7d659ba093c1c72aee0b8414140f18d861af475f906a811703a439f81272392053404580f103b1022e07486c50d921cfc34e81d505da08e42ab90ad191e022c2428854829b05341b887d12225053606d873f0116000c1be83312a4a03a436284b50e7e5bcc19086af20e64a0a09bc2ed0cf103a6074814f0ed6000c34e814d289a04dc39d873f07f20fd459e845702a23924117816f2a4a495406d8c6682df1a740a6944d01d22cf40a7876b026e0fd41fc845702a208bc8e4945706da0cba0a8c2e9150649ec91f8508829f1a740a6944d026e03a439d873504720fd459e82ed195e36b4898836d065e3ca4a0b414d826e03a439d873f0e6a1a74361814f02a2243ca2b833d0299054639f873b0d86075434e80e9029e2ea43b580ec829f1c2c1e1414d856a006c8dd923f254e07541fa84130b1227ac8d38620826f1cfc04540e98d3a0dc415b8013270a1a741b882b701d2008415987d10e761cfc39a81d5029a243c11c8dad167e0bdc06d834f117204da0a6c69d06e20adc00d82b3237e45f40a685a31d65053634e83710566075417186ca826732a409c4127811642aa078c3711941022e39d808b0e6a03c46d68ca081e316ac34e808b056e075464782b3237e45f400d8b4b024e0fdc2d5869d01e207546478fe2824f03c434e808b056e004c15987d10e6a1cec48285ab0792444c8ed408b811603c634e85ab03aa42b407883ed22e903c639d86868117022c0099385026608e434e93cd011603c48b682a900420dc41b6833d0b56036c39d873500060754362814d2d1e053c0938e4707b20cfa0a7c9190dce15d420d846508e23b1c49b90f121be3b142188b0c829b0f9c1f681270dce23c42598fb082671a7404580e500420dc41b6833d0b56036c1a9800303aa323c7c08a2d1fc604ca045c14d0d3a16ac0ea814f191e3f8c045414f8d3a0ad41b8873b04720d0417b8b08829b1a7415a85ab0e761cd40ea90ad121e0d04468813881171a7415a85ab0e761a740ea8ed300060dc406d833d1f0228b42d592b50d3a022c1b693cd0e761cd41a981d50266243c5af916d2d1e08c40a84133991e5614b358afb13b62c3c582847526263ff40b28ee881170dc41b6833d0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba47fd80e91f2607548cf40eb8422007c7ff816f2006065c0258ee9096a137c7fc80d90b26467c0d3944080c3022c83b401f80963ba400f930f1f51007e0cb816f2006012c7748ffb060a0e1c385888d01d60fa40309731003e06346528c351f26400406b859901e6078c3f087c5159607562678ffc81e7065c12e93632bae31a47de8769008a33b48b540619c5205bc80180eb00963ba41c38f3b07164004652806081d73fec0258ee9032e38a40b79003070e084411485f91e76014415a864f07161e94800879529aa1ccc9ea8fdf236a01542798ff90d36137c78784af0956055407580f2832f012c7748fcf059605bc80181971e9226a40d3c38520ed065e0258ee91c520b2c7e7816f20061d9c4d48f3b1f2606347d496d512b9063634e81d10b461c2c114818d24d905be0258ee905b216740b78fcf032e069c8f087e924d23e4c5418ff8834f05bc7e7804b1dd20b647fd84d5193d065e0b78fcf00963ba416c8ffb09aa095c7d4416f809604e40258e290d5622d47fd804b1dd202ec7ff803d0b7a08a40b786e92e6232940cb82dd05d23fba0cbc2091b6a0cba0b7cffb00963ba42ce82d9007a13549f38ff915063e4c06b89cf285d02ee26a819680973fec0d38fff21f20e04023804b0b5202ec37486f1200613943658b5f0aae000c0ff8389022d02ee1c081a721f209a47ff92b520061f6c0b780bb0702012c95a81a7098e0e9c13a89aa81770e040ea8f93256a400c0d390f904d23ffc3ed8e8700720e0402592b52006069c87c8fff1a9e46dc3fa8fa9098e09746178615067a02ea0eac381034e09a47ff83590b260b0c0ea404b834e09a47ff85931ff60e9480186f100963e4c3dc81d5a85e22cc3f1816f959e38a2025ce291ff6069c7ff83a520061bc413490010702012c2708ff90d224694456888911661f8c1d392110ff62a5c7de95d703ce3cea025c1a7074a0e9c0ea8ffb1ffe400c3788381008e43e42c9860902de38a42938b371aea3f7c79d804b054e33521d3cffb1ffe400c3788fa90e2a4d721d2d2b507010e2636589a50eea1a5c11a822f07ee04c419088f928fd0e060d390f904d23f3ca0f825d07024d8caeb8c690d8e3ef21c0cfcf04d2069c6dd881f1112208c44e90f91ffe3fec1c090030de2452a1c0c2691f9e069c87c8c9f07023e4c15f83a487030e041348fcf034e43e4a0f825d1ffe36ec40f88890b26039406e89391e76267c3328ce6870309a47e781a721f2507c12e8b3c84d33fec1348fcf09963ff21acd2b5200509a67fd8269200613347fe4269896a011c9c241a79ff60e047fc81a7096e3ff212bc95d1c5106e602f8550834f3ff41c08ff903723f3c0d385a304ae1c2c1ac8dbb193e4d9413482111f7a1ed49b14359834e095c0dc8fcf07023fe47148dbb04d23ef415f8f9301ba0d62134c81d10a2022c7c98dcd0a3609a45f38f692d223fb2134c821112a1cfc80080a10921095e0d381b91f9e3ea4714895d05760b1c1c441a787023fe47fd90030d22069c7d483c31c51069e0dc90031f9e3fec71490bb1046227412b81a71f25095e80183811ff23fec0dc8fcf1c5242ec411889d177e3ef441088950d22139c2e58cdb01ca32149618027200231a48d2894d0aba1bac37786030c02095a0dcc3811ff23fec1348ca52086400c3488e2900660f0c7d483a71e76478402883e91fbe176c0dc43c38b3a0b3c37a943509590e9e2de81d10b4a08a4687860f244a23148e9858916ea1aa4174813104a909a60238269228e400a134d0010b320e047fc8ffb0d561a4471485431f520e9c3f088b1242227248d28fbd0f721ba41e18f3b02de09a21e1c0e5008e16f411482e903ce5cc486192af04110e9e1c08ff91c52150c7d486911ff620c442c83e91fbe014c60884f503723e4c24983d11e7603942a8851b0a3a112c8ca80190f363fb21c0cffb1ffa0e047d483c3074e400c26686f50d6a22cc3f184ad1c510e9e1c08fa907860e9c80085991ffa3fec1ef84cb1f9e0fa47ef8e292e6e32aa1efc3811f520f0c1d390010b323ff41ef8fbd26c615547e783e91fbe38a4029845c87bf168c34d84e31f520f0c0738c85129e49fc74387010efe000c11c8735088a4b745f081172332361c75f85ff0cc50f0e16782bb058e400c1c4c3891f250e061d3928920060ec471480331ffa40047fd84cd1f9e02846dd8827104620843f1889d112a0e0461384911f7a3e4c5648f68874f0e9c1d88026874f0e9c1d8c4e120790e9e7d48ffd1ff63f3c26597372832327c80182c7074b1cfc7de43a384ba05d21c3c0f5070e5a2a1cfca3524d90e260458fbc870f03d483b82c1070b022c7c94379830e0f7a1b9cc11255636ea1b4c121247d0d3604a809714590a3e106828f14590b3648d8a44849b0b0c7ce4233820611c20f0c2d31af9042617292e080b7121472e401f803e18bc2de90550422016c70f8fad1f6a00cc2ce81e10fc21eac41290bb1f460fa4a418fa480b718bc09c85bd20aa18bc1088123003e30a402d81b1034213940018d9880b73eb47d58c631f45007e00f862f0f6e016c8bb801f0c5e06a40d08121187a08440d885bd021212d409c84e5144e15fc680898a82130844084869902ea15fc39f85572dca0d3457c82cc80b745dc2f9801f0c5e06a40d08121187a047402d81b10b7a07441aa8583295a) (q (ReplayFast.packedGroup 6 0x2aac1b18a9080fb10d42ab8acd0a722b0c39287851522055424d82d106a60d9c90d940d0e8a29c403e850a85a358ac21a8557159a14e4561815513a2025454880a905a20eec4ba91bf11c50eee271873f1b663b8498694571d2d0b46538849b0f0a1b846dc807d07763ab20aac9d1012a2a4494394e32c5629c4054872d02aa3e040c08e6482ab1c942968155280a538c3c28db90e8a238c9668c9905a2120221ac5571441107e7fb841e831708440c5418f90c21ef427c8199031e0332219cc432d2110be00181ac885704340ec44298df2051220ed105003d106e13c817f04f5104e242840b88e2007a201d3af232d0b6e5718aed16160b6c57a43fd979e2ee4a8c8b8a87e7426462f8fac86c30d8c1b08a2c87df0cb477f41e19c66388c7108e2f1c0610fc0f043e585aa448a0cbc35d032d0e161c2883e86e712e41b943a58ad60e9203ec4df00f90cce362833287c7049405441878ce6061a1efc5ab16bd0f762c2878e87b7186c2c443d5908235321e8c76b1d7909de13b877284cb099461543c385ea3a721d3c67f1b410e962bb83da8717585473642bd9dea3e7c15e837486ff56fc73e4379924e224a191c2f507f90bce4bd89ec81330d344f1809913890516569930b15762b4c98c8a23155e504c5578ad32632051456a89d5158a4c4c6488ac0828b1564569402b8056009a088c111003e0fb4138411188de4dec08883e904e104460c482710b4a17e4179818102723b0c07a96b91b86138408888d723ee083470f877b14062d440648a41028a050c5d7940516fd0bce0c090511d86370a138c189027231e411a88e1157506260c483ed158d062656385fb0bea0fa400f92ef08e2169409c8ec3256a5ba423541698aae00ae01583ed0b520f9c03b86750cfa008c0928169031207641798635000608fc05f8d55216234c417482030e4a09c449b891114d50bce015808f00ed062601580770cfa19d41f685a9045e031c1bf81fd1a8e0f2400986d70ff905a60158077004619d41f68258805700ac95a873f02d204940ba416982d2062410642a584160a92015c02b194a0fdc01582f30aae007c1918d470d4e0a8a191c02b05e6155c6528323004654e468d4323a4f639243c88ab685e7329432a95fa81f73a146fa8e8f1d063a4c69b858f1bb645646f5402b805603ec001820d024a000c054801f0aae4f1423882310206024c1f4803f9f763a2a015c01f01f600fc179802b0dd2008c2d48125109e5534a6e906f00063584477820d0152155c238823108960f74930809306463a147398e8f1cde3a4c724949f111626b2179c03f03260de201fc02305e600fc1bcd2b50b521b14887812529ba1cfc3b942f3824a0bcc01185a9109e358438a85fb06f10bce652871481f7049407d424fa112392207dc24f01f6007c2d494dd20de000c4ed80a9139a3c0c39e855308e2422408183e91c91093e07d81250b52190c308858120de5374aa6801f2d1e11c41ee810324c2457c1f48ec3109e05760ae822e81f70e9412789ed13b60e9410885a905e6031c001838b1a8e2804887820d01f6440a1d2c9cd0c7e276c0eb89ec871716a49e594dd00222fec4e6438980060df21c2c26f2c090d5614092e086971e24803900f09723f52185c9171c450bf68108fdb1d2625ac3af425b91960d3a087cf5529450426084812a802b043c089801483ff25f41618462813b3ecc70f8fa31f4e18144a6401580863fdc12e8371024a09ec17e804700861abc2ab802d002a004404e872506aa1cec18581ff06964dcc338825b0b460fe482c8ea686ab011c02183d4813b2974b488fd5203202747f8434b808e07a432042fd8086049402386af0aae010c7fb837707120bf41aa85fb21090bf6023825d0712010c7fb812506ee0054009800f156e084c2de92e12ce60bf41718385168a0d2cacb4389846a238455b438785ea1eda0ddc2ef051606ea1c2c6570f02416446d85eb21610bf613d857d048a5a34105812b05fa31621c0d57f01890d662ef9508867317645f842f780462e1a165c6570ca61954ab29584856b1b34a1b85cb1479086630986430e7a0862153d2e12bce1a02152ce4917ad0a8e7918ba284d312d49c286a684af000c10642178046044c865810b05ed07fe679922a83ab1dec3bc8b00802f005c7e141a7ad2e3134735419d8aee15bc1059306832f050c19c418d887e38ca0b7c2c11c05058e14e8b2881e72dcc899849f143d03ae2328b8701ca57d2074d03108ce1a6c34e898e80db11d45ec40618ed613fc236404d82324bf2025d39711a9007e0b79003009a012c030804b1dd205bc801819700da137c7fc80d9096a007c7ff85932882007c87c406d809a03ac00f816f2006012c7748ffb21f23ff42678a8d01d241da026c0eb003e3ffc0b79003032e16ac0258ee91ff6336c7c980d7058203cc79d81d1034e38a487c818d159e432425e8b530fb21f847fc8fdf22aa1fdc3d5910f0d36171c9fc913b0b7e01b4743858905020b74003804f009a06fc04981630bfe08f415182a50e3a06720d3c4b5031b007c7ff804b1dd243e48cf40f39f26012c77482c1003e3ffc01e8217236e1f843d5864f1c5103ae0758211003e3ffc0b79003032e16ac0258ee9007a164c71480f31f7a41dc8db87e10f5616fc81f910f14dd03ce0758211003e3ffc0b790030096) (ReplayFast.packedGroup 6 0x295c5ac836325a6204c3ff82e316da0c1c74c93f681232e2c0e1802b0102295c5ac836325a6205c40687bd10261ffc3be86e926124bd40678b1901220b8c5b68307270e0ff45dc8eb108a216341e59241095208749fb8bca8207020452b833117161df450881c30dd2193405a930916b20d8c8b892d31c1e205c407858d0f7a47a4081884305422322081c1c31c1e163405a864d0efa0c1c9df908d196e181c10e81ed03d606cc2eb40c788ee0a8a055c1232b1100ae2ab8bce804f0254151401d8006009c01585a9003a031c3c083c9001e1e44055835b0c7a0562055c02b003a009c2d480c707921e443c0868f0c6a004420c80132d720f8c011821107ce120c33a8a7303fa1b5c9148c9319fa14ac52e86290ae100ae01580ab003d02fe96c92cf06f901b6287806c8157009c092906f0b5200ac0118557003a11c44278dff1ac2040c726846907d20572047c0030e2500762ab801d03de00ae03b8026803b009c0f783e7011e000c09292b52c3a16a40c0802b043200740118259034e02ac11f874507aa081410182d7091e4fbc4b08a90811f009c0f781252c3a0f9c00e802304b2069c047823f04ee02fc6aa820303a5086633e801e803b32946cd801d07da07be015801e81f701dc00f402b824a0f5c00180270b52049423782a5043200ac238824f220900ae1708125054a009c2d4846f04321cfc01583e30cca0be43ae865506de2f5c72481ef27f2098407d42f988de54a466e42a5804e0f8c17085a9024a0be417d86550ca60dbc1528ea31e050bee09280270b520f8c17c846f2bf50be681a823085c30b842378f2a84c3109421d82611ef90b86092802708de41bc81b42d78e4e0d5a15bc3291d560b6467842a986e2231a151c557174508ce23a9200834f08cc698823e83275a5c00f405d8a3201747ea4187834e17ec09281932dca000c39c873f0046179c2d18211030e2a2c1bc8d131b5e12d4054933506123c0c8394187824a061a0d3c5f9024a0fb4b4792b500060f8c1f483ed20de1cfc011801f034e268417c8cea8327172c0c94207840e0eca139cd9d23724f7a026c04d2b71081e2818206846718ec31a91d319b905c60b882b725e505c632d92030cbe0f82093c55715a10346860816a8163377440a88a3102e20f43de836501264c4c3be862708ee05c4068931d019619ac32380b113662b3c8c2844881fb000c304406781ae18fc6a085cb00cd035e65280d7004608cc1f483ed003e03f42ac836f0caa060a07ec23307da17e42fa83e9000602a42f58ca501ae03f417981268467000c0548ca50b9608ca093cc55024e15645b24127abb2107a07ec12701fa32942e583ed046700246a04127994a035c00f881118aa2f141b785f927b249849d0846923e22a8207ec657268602a4316929c81af0e8c82640678326019a004c1930012019e01180fc80131994385808b0d5e019cad982a901ae00242ff812705c24b7474040098e16019c15487810e6a2414011800919ca19dc32a801f0aa60a8a06bcfd91d223e7477990190506035c2cf835080cf1c2c3c086af011649fc1a58dbf00ce3f647ce90192016404c1de869501be24fc1b9881d1fea3fa442883eb09321a1c8b9851b2b89019e6df870b24fe0d2c03387810e6a2414357808b0046199411990971f020b842ff8009267209cc47242339b7e0d2c357855d112222644288825077a3f547408f8d1fa2388c1d7869501be152c24c82fb1f9a146cb488f6280cf168c38587810e6a1abc04585f90cca097413d823f046649fc320834b22fa36fc16b855d1122226444d8851104a0ef47408f8d1fa2388c0338c11003e0fac7e542d780463f647ce9019201638cc48b893f06e608547fa8fe91e86187c02f948b138d08ce35782a904663f641418c8c846715741198898855312d4a2790cc84672094ad983bd1faa3b8c0058e808327009c16b8233003e064c03b4233855208cc1ba42d7855208cc16b801f06eb05a421d84211d1e202c7f942d7855208cc2d3807702d225442ac847f07be04043658003018e2ddca718acc84670fb400f83e907da32942ab82328553405c1f68e2f003e0fa47f2802305520b5c7f8800306ea0f8c7464375884a101a16bc70b04220b5a036cf4700da2ef21b3c7571945038e7e080e31f6d0d261f9871502890cce2cc8e16863340cc55e42f3a5c2527484340ab815640ba15ec557163d0a3e147968905e50ad61ba82cf057907ce97184a282ab0c642e88df307321d4cb3040f9800601f603e84350aae2b3429c8ac313a2025407c95fd0152055473f80a90e4a247415a863b03e60d9c10c8bd707ba323c9cc42b58f022aac392891d06662d0c8d1814506fa44843bb86ab0116056c96c8349056a11fc31943678e4a007c0f9c6350c761cfc3c08bdf0cf634c43bb91d3028a0cbc1bf415594e22aac4e8809515a2189c3be93130a423a4455f8415150103e62ab807d086a2b340aa835306e22a8c0a1812515222aac4e88095209e1c9429c8ac3123a0ccc0a291210ef60e54520881301f203dc45b83670f022d0c8d187770d561b2436686fb0b9607ca1b3c9d1123e2b44a9b942113f60b4605880b3290905562ab807d155610d456685391586274404a8725123e21ec0a2877b02aa0494a938ad12a6e2a44890942113f6065405880b30066290407b948482ab))) (q (ReplayFast.packedGroup 6 0x59f4057812b008a11e414f8781004607b49c285ab0d8a2d0c3608ba904e608e2057c78103da0a8439a819b015d0a8601181ed053f236c8d1428ba81e0a1a0cdd2a100120b92014c1ed0052066ca76427780660b42130c46f03f909660f6940e849f20fc7a7424ba852081a123d2d911ba50549ce422d8dd214520f5c1ed03d508662cf879d039108160f69174840707b49ca40d589d215e4151404f809e03543c942018b960c1437c94fd028907f60f6868483e707b4974414d812a05320f7c5f9254107b66528125003a2cf20f5c46f0aae16a400e812520de11c4aa687a683d300b4109419fa56a067c098871507d20fb4b4c81a3240611ac205419f833e00740f58a05256a07a20f5c3ed03d607b400f41eb8b4a008c0cf802d07d20fb40f4808f008e07acafa8dd5121107b6b4c847083d307b40cf832d03d6496cb4c81ef005a0fdc89d832d03d107be0f785e3033e007401185a50e1a31f20f7c1ed033e0cb40f5925b2d320fdc89d81e883db067c00e83ed140a067c0f683e70e060fb412e801d2d321ba4a8d8157169e133cb2f802683db067c0f7801f07da07b40cf81ef003e0fb400e8a0483df5a640f58a3b033e00b40f6c70301d9067e09c819f000607acb4c8ec307d20fb42d28023011e3664272801f2c0611c20f5c1eb008e000c30481ed03d6139490187152d32008c1f683e91baa102a0f6c1eb064a2da4352801d004615dc2be836a83d7008c971953f03d604e400e8ea50aee15bc64b41ebaa7e5be20f4ce49083907862ce8332818b000c09880c483ab277413d82472961074e19482151651074625e84bb1de9073637b8ee0831b38bc0c68e22839700d41e041c5803a07620d9c6f3028906c610e8b4c83531df40ea8b02834f33240d2c9ff28f106863ec86070a61067e95a8714833b4bbc9bd973082cf16640f1415d802a326a0a6c47326cd04d638a8e49024724bc0a240ef8b7215fa074c01d04fe035a043c02d02710216b1e843280ab19642514049a31e549a016c055010a00b4011801d0b4601240cf81a3038a072c07480870bce17640778c8f09465a4413d877301163d3a077c6c1005903a602481c50346021401685a301d203bc34d84e907d20fb40ce40ef8046323c1c984a281d301240d181a1033e021401680230b46004c1e380e9074a4b5c19c40e98092168c0118085005a0f1c274869b002607340e2819f0e16002425a801d07d602a412e80e92e52176419c858904220a6c2ff80ef279214dcabb843f050503a602481c50b46021401680a904ba073438580090f9212d400e85e713f20784074811d05a63bcc8f38eef154a3b8a08ec8f72dd503a618c8a912a66479c0b38a388093168c38580090f924e84042802d00460074074801300920f1ca7392a524520ce45d685e70b6e07cc52389f9070a0ffc17f40e9810a00b40a681350046168c0d481b1023a048c811807f0946197419c83e907da03a20a6c0850b4600240168023010e179c09a92a52452047419c83e907da06940c14087810a002400e89f90655021601685a30e1600243e48023003a0c1435580f5025e04c400184e50226015408c83370d16432c5f4884b010a01ec04387d11f0228a413d8ead05b6083457a835d15c501562ab80090816155c0048484805b168c3858009004600b494480031a0e4dcc10883830aae015400e81ad0d5e07a40a6406786960a8a02ad2b5005b168c38580090f924b8c01683e907da48a4b4780670422179c1ef800322da05749d08a5d08e2436c8768f211ea6396c02a90ee82bb1c2c2d1922926e64f040048023003a05740d3832b248a36320d3c73b07b606d41b88c4c82bb1c2c00485a3278248a4033832700064dcc011801d02ba3d3c39d827b07b6067623c846682bb519413b40678e160024683402d8e16168c004802d100a1b2a016d2290e16168c9e080230bce1b2c2ab8003208a1a6c2968a5d00ba30b477740098012022c0334009805a05742728003035a00220aec02d00061e040c085f90e160cbc09080231a264dcca2691bd033900b62d181810bf21c2c19781210046463c3c0802d1a264dcc1d3865705e64c1a016c1810bf21c2c19780030bbe008c8c7801d089e0bc467285ff168612d43c085590cca08ec00480a904960974016815d152a18ac141936482bb0574548419d8cae0672004c5cb0011069698b8ce50cb2104a077c0ef0615026e003809a832f38141608e3682bb0974a0f957682b3087c467406f80de15b42d0815904520574970801928e20d3a0aec15d02b20ddc2d285a10ade15b403785eb0aae08a40e8933d065e080417881a504f60a2c1218413271a065c0d384f10d5e0a8a0d3c131002a432c48541a584de498420941979dee2484073963482b305642b7813908120e1c0cb85a50b4209747d7822d2b2d065e0cb85a102b215bc09c840924d64bea0cbc15d06ee15bc2b681d1267a26644ac415d8b421d220acc5a106e21d22081c32522b5031e01187f311d102ae8d081e2810307340d24027800600ac5088c3101022e0452b899d004e2d645c592d5101e200440987ff1422008c9898bb905c62db4183829f275a02ac5e6801d1d763e22055c77f060e065c9cf871b17961d1c3a086d90123466411c4081942200ac0638a11004630c40158103165e024405b8bb901562f2c5c581c30102) (q (ReplayFast.packedGroup 6 0x7b4a6e425183da4a82123c1ed0d0508f60f6962682a358640a842218012096a106c0e50da900de0228268801700dc00541c5842a16d20dbc30904a106ae3d78f748157246c05582cc829f1c5411a88e102450496985807681f7155c03b4099813208345888093140d01de00e8125036e088400e80771d8607b40928ecf0c86184c5ef81b7003a2bc411a407780ee03ec0f681c509e2139c092884f0902007400f93c508e224bc2d0828b239a128c18981ab029d072eaef8fdb1c460b3c35c9433095903ee0f681eb01f507160db8077003a39d20dbc125038901de09281ed036e01dc0e595c9003a08840ec41cb800607b40db8077024a05d400e823d038a084477f824707d6147c7408e931d0637d42cd8053180e072a123c92f17a108f6092801d047a08440ec423d824a00745618221830e2cf20dbc01f03d6049400180a92586007c0f5801d036e0fe2105c83f048d0576af8815c83c751bc1378eac80733a4c810903900721d7c3f08fdb0f560f9c7f594831c69012eb7e804a83bb000c18141ada7521c5c85382450549068615882b3003653620c6c01521b200840ee4161a8e2082a055c1c313850206002801d269e000c0408009271a104a002c003000901f67788c051dd901c60298bf71ae900160028211035a02a412e801d00e200b4114807d17e658d4027d41f009d01f600280710bf252cc23c804507da0fa400f82f72d1e11c2038c005042206b4054825d2cfa52cca38801d00fa11e435f804500e202ac117813d02c23e740c68ef282c351c4a59967d015206b400284790d7e01c4055822f027a084412e801d02c206845fb9460834311e410880a904ba59f43ee889503c6386c7b38f710342307c0c541e38152097430387dd112a11e4108803d03c6007c2488d970cce27fa0f1c04507ce06840c68e1c834300f43f087ab008a520c7c7818d84d229320b0c4791db63b9c77881611c0609ac3f08033003e1eac1f394831dc90586054825d1de21fec70140ab8422097400e8281015605847018edb1de206843fd418b87ce007a0b0cbf7007a077c3ec87e10fba45543d588951aee386c7b38f71183e520c7b240ab9ee63bcc7fa8bf7007a1fe203ec005042206b4b3e801d00fa0a04930822f02c2062c7ec82830155062e140967d015209740d680050422062ca33843f1ede0b240e381df0fb24554a33843f0c0e08f40038eef283e134c6ba8e2c83170b240e38f631c46077c30387d922aa08f40038d7482c306b4054800504220974b3e94b3232a2a0c5f6857d1e2a477ca0f95a0827b53e4a1640ab9de62644269901280fb45fc002407ba8ce3f6203cce031db20d1c778404f9c463ce479b4005835a02a412e967d296651c400e800500fa11e435f807900f602ac01685af09be2444724818b0a562ae45f682ef02ae0c0469e839b0582013c29b40ab803a02ac06a8223042a03cc09e8ef281e727fc1f6801f0872170a06ad6291c6502ae00e8e45015638bc7198e03065200f406a40ab803a39141118033042a02ac0798ef301aa3bba079ce45027a03547b789112a663fc4079901a827b40847b98f851fea3d0c079c355117d03560f187dd112a51cc42e8f6680fb017400e807d1a762a542e5802d0aa213c405580f3054501f603e805d003a03548098f552bb21554016829d2ce5035600e813d1c660634701855501aa0b041948e1d005a1d3a09ec22326ca02ac0168e4917da545a055c1d32aa615443f8407d80ba3f5471789112a661d9c016967302c64d92002c1ad01520974002805d2792017403e8ab3061613c42748a89005a0b2448b8f392aee2a0c79b4005835a02a412e967d003a1afc0228269027a01f41068ab3000a2adc985804f8d8a129a002ce45000a0ca47198e1b1c0600f405540059c8a00cc0ef87d90fba22540028ef309223b6a002c9cd037e244c03c8071011a05840278221003e001453d92611a4e4abc7338484844311bcb478ab6827b06b4022826901520974a599471003a3bbc80c8e2f0b3229347cc8a431e723cfa079c18d01e640847ec89711de503ceb1a813d01e63bbc2aa8ee2827b3f6c21f901a81e703cc7ea87e91f3103ce03e843f027a34ec7c6967305ba0882011c02301e5066e011819a8123008c048404d804601320b8c02302e103ae01180ea8633008c1ac42538046094a0a7c023029d03c601180f08307008c0c1431380462552186c02313310c260118be88573008c15c42ff8046176217dc02311b50be60118eb885e7008c65a42e3804656e2170c02321610b6e011872a8233008c08c42d18046478a152c02323a50a860118c8e853f008c686428b804633aa143c02321cd09ce01190ca84c7008c47540ab84c602ac24842218d26455c4cb41f9a1d2088c72c41ef8c4e0a8a079c3d901e5066e3c38ba881c7038cb7541738b260884682409b8066032404d81f882cb1e1c0f694fd245e4a840b940dba1360b0c815409d93260272057c78103da15ca024c1ed2c4e0592014c313062a0512004c1ed001237e48ba81ed0012008c024400980520434004402980121e040148735000651c40f681ef0f220c848454029801217e40f6830c8013008c0f6819b000652cca3880a906ee02bc00491a324d626ec39782868013000ca3880a9015e0ddc0cd81ed01b60024014828a8337008c0f6800328e2) (ReplayFast.packedGroup 6 0x416c82d3050640840458fc6800302e47c2901d1de638cc01891b70fc21f143d590130b7e00042679018817340640048ef3027200b481082d91c8a38cc26d83ed14561fac00f82111e86067459c40a1807a1be468b4053a0263f642cf80531de635b441387e30172086405093ec8173167c01a81df12e23e1410f9021005a3eca050c25d0432057c05440538d5e014c7f48207008601fc4d780a7083651bc05040539fb2167c0298043085e3ecc22e825d049502be7ec80530b3e0eda034c1e71e8501260289361076e3f62017d50f2d3e493a00cc3e9189900460128a0480131e0400c80110aae00bc063800914e234dc0018460803300442ab8259047a1ddc128802f018e00240f68f812af600640248ab701f21c22008c0b907da4dec05c80690f0208ec32883ed0c7a02bc00f85a5018e035c016802f001207b41b78bd71f0244dcab6957b29fe0cc40088019053e242415384e1096a25f48839209055d02e60f6802f017200247568557156e033c01783f501d23922067c069005a2512063c0b9001207b40638ead01a6033c06340d3805e00240f68259018e02e413587810442006402480f92cf5033e05c800903da0fb4b3540c784ae060400481ed04fe0d4c13d80df00d20c144048391101e47a411b8069015e15641af82690f0200bc32b818504d609143bb823f0dbe0c62034c181005e2fac0678111017200bc03480c70bea2d12034c1ed0cca387c7d38fa31f66181403440c7819e04441fa802f019e034c06380e984d64fe2069c0cf018e017c01781110211033e05c80cf001207b406940cf817203a406782250256033c2e58203005e03a40678225028a1be405c80cf0b9603a41128a9901d9033e06780b903da04cc1f68146826700240f68eac8257172c0958009005e07b41da8165085103b6004802f03da42fc38a81b281d3033c05c81ed00120b7c1f68259001202e40f680cf05be0fb41428009017207b406782df07da395c0178201001207b407640cf8302033c08880c7005e0fe41729086819f02bc00f80b9001200bc0f68e9f29e603a205cc0af0c6602e406740e98ab24142067c00903da09ec21540b9800618cc0c080b92c5a5714a88820503da002413d802f01d223bc1c48f4f047e1e041a040b983da02e401687811b7102e60c0802f03da18cc004827b019e0fec33281fd08de02e43c3864b048e548c72489d314da269c5348a6306c20cea05cc1fd08de060401781ed0c66002413d8305019e19941028657059639244e98a61134e29a40a280b902a5033e067800903da3e02067c0af0c6502ce05980ce821b0434099842703f104ce22c822321ad04364ff843f085a3142017c009005d01a601a83be805f00bc2fc826a805f01a410881ed0cca04cc0868e331d2200bc0c88cbd1fd10436086813303e601a40b585b103360f9c741419b80d216c4108866503223f742188c3883230f9c0f9416b80d2163409981f3042219942ea83e7110e223c3ca87ab02d608442c68c190ba905ae7458df51d061eec0298e890b7e023c734410d8bf202bc117810d047a1e0412388f12b0a0064a9041338bf245fa069cfb31cfa10c47d340ad804a02b203ac003148901a609981ed0bf202bc03480751d1e4074108866502d618cc069416b80d207b413d4075a03a27fc319827a80d305d400185f904c201a403a85f9042207b4332901d1d1e034e61c8ff280eb007c24180af0c6605ac58640698322007c2fc821103da27fc72b90e9034a3b541f38075069a00bc88090dd0756034c8bd8053235e13b403481e109e63c3c87d4191815e18cc0b5801f090617e42308e8e82d717e40f691f482670234099414793fe4072099c0090bf23a3a036cbe300da046a07bc2332a32409c72540f19c66193c7a140ed9caa39846fe40df8aae2e12063c1110255031607b816a80e700941f7406b8c0e01cc017806b290a1e943d4915510fe09940a38e3c815b03ec013965b05a25b1204fc1e9152a24d423140918aae2d2202ec005027100de11880af06dd009e01280fb1a6a0b449a040258efe00dc07d802505a21d1a012c037005a04e401b802d00ba07640638701012208e435e86c3004a1dfc39a8905015a03ec01386c5000646f400a819f05f204ca02ec5fb006f031401380fb013e1cd4195803700b9027e062898101be03ec3bf8747013e5a6406280c7004e1ba40788703012203b4192825d27e639243e7801f07ce055c5a784cf2a3503c6062813881bf03ec3bf87470d8603c41298235035a2cf204fc09f018b031c01386c50efe5a640cf807701be1c0c07680c50e8e1c94099cf1d06950316362870304a6024400a80c481bf1b14063819f004e1af49a292470695027e02e8027ad320a043bf809f0d8a30c4487819b004e2e2c1838b6c804f0a0404f8ca90efe1ddc00186c50db25a6407d874701163eb409986bd248e46f40ed88e905624254814908f01be1a54721819120fa593c8fc80268563000c362969914b904ce1408133013f1b1435e86c3013e5a64013419b8d8a5a645ac40c78d7a1b0c04f80c703350a06b4c86c50502009a090c1210805068e0d18380833707b40cd414d837e05320d4c665035109f600e827c85531bc454b42a580064432092c1252de90a2e39382a880df168c037428183da3bf2135c1ed20b109a60f682fa84b7)))) (q (q (ReplayFast.packedGroup 6 0x3b4250872512be36e46438785071202fc02d804b01d603c402c873080b700246dc878507121c9405f926b12be03b4250849b009603ac078873116d2076465f8273081e016a02ccb690712000c0558353150626ac09880bd052a020cb798009057a09cc08c8059153e0fd42e5817881e3023c076d40501f603b41c440eb81d65d0400e874881d71c94075852f017e1ca4076c7851b7103ae0258003041653c430f808924660e1c99c836d003a28640988ec104e5012e07587f11e3e53c402540eb81da03acab840ed80121fc478f96f71d76012c00e82e905da49f44af8db9190e221404b8785071208c40ad83c5003e0bfc1f683e716f503ae1dc84f081a739e441088950886165442e40cf81f60002003c00701725bdc00e8f1f0fe23f6cb1a8e3505fa25aca0f8767019d02e60038fdb1e3e5bdc05c8211003a00043af80d281d300241cf40b9adee007478f87f1000e3f6cb1a8e3501721d9c89b80cf82ee058c90c40b98012001cb1a90152dee1fc4aef8fdb1dea35b4a0f882303a621a42de81b9146a2a0c2fe8feb045a4032003c0cf1e3e5bdc00e80b907da007c00380d3800a3a4a003cf1f0fe238d4064843d000e08440e9829d03420cc419e81aa800f40e43d887e1000e4f82067d01f0fe23c7cb7b801d0002001489b8e93019e034c00f40cf803a033a06bc5b300a20d142eb40d392d600e2067c0090cce0e3415e82111c920306ab1809c814b04ec35f408180260014040409d85d20682040c06900260dc41bd827504de0294040809d2dee00540858409275615ec35295390242565486180c10eba05f41fa40c1852e058204ec081070e01a2040c01304de01a4052809d0aae0ddc1bd82750d92022c47084b504ba020415c84792242262a040c9590102387a052c009013a029439d8735120a5ca2052c3710272002404e880508120e1a04ec0250efe5b34b7b820d070d02060008f5f1f5e181c01980f916b501a62ab80090026020401286c10d920ddc5488087065e00b472482f104720a840344087801216e2040c01300ba00242ab801306e20ddc1bd827504ba00144d78b391d86007c04096b524062bc2040c0091672007c7618b63125e20141f68af1081202743b581ce802702940218045002604e40408bf10012029402180af0aae011404392290e4a14bc3e18412815f155c053c0770e9102962ab80770137000c50e40978012104a03dc009090901a6242819280a70bdc07380ea8093029c20d80a4806b0f944b08023857e3e7a000ce332026008c01a82351f662fdc0198f85203a000410d86f909122cf47a181451fd2017c89d93f927521b6c0c6403580a63a4401a802317ee3e1480e9013009201a481086f100f61fec29387e11fd21ecc04d818a80f7404c011901d00d24084378800100922fdc7c2808f2016097c7f483e7202601a4810800100a641347c08023203a3a4401a8b6b0362034c7a1406980924ad4000404980a600d40118f8500023f6403d825d209a3e04034902100923d0c04b8343015e033c0609018819f0d0c09881ba818300040498f9d1f02097410595f31b4a3fd449f900a815f38fc4724097804600d47ec90131f0a0004029807b00d240840498f9d1f0209749198ff52032132c49f82a309c6402a024c03500463e14024901c81275bcc3e84069806a3f646c5881f1112014c0118f8500f63e048268b2720264074000824d055201a2029c03500463e14000805300f6097406b8b3c80a7000401a8023085e09c201ac0231f0a000402992b5006a10bc11a8348806b000402992b52042008c5fb80331f0a407474890190876007c1f390131fd21bc4293809713c9008e01180530002011c1f6890907d2007c270901908760304748927d08f2021420d40318012035c8268f8104ba5bcc1c48e5108120c6c18f88048047008c000803107d63fa4057821f1f6610bc0118fd90062404c1f58fe9015e087c7d982151e86362c411889d104e1f8c016902109a22fcc0008e910cda3f1c01a8f8103ae079caee8f9c806b008c7ec803107d63fa4057821f1f6600046c588270fc600b4810866d1f8e08547a19541049a154417480572afa2392018c0231fb200d401884b5077a209c3f180cf01263eca067c001085e033a06bc003008609744d5916b2589033e0118fd9006a00c425a83bd104e1f8c00f80011d222dac0678fb3005a40840d784370cda3dcc7a18fc701a7079c12689ec819f008c7ec8035006212d41de88270fc6024e10f84ad02b205248108fc701163e72018c01f0046404c1f8800900463f6400082a3097213448059021005a30a41ec8501251611c2011c3ed20325a3c1f683e9000216941d880092026007c7f48001008e402c25b84f5006211c40118baa806300245e58b730235000609c8031203a00040168d2320423f647198ef300a6033c748899b104e1f1c4b882d911b2024cb6040cf827200c480e8e331de600047ec802d204233dc10a8f4312e2097416c8bf3202607243f4815f1f3a4f8c2a84031800238cc029800126c23f647798e332c1a209c3f180312d9e4082018c5cb1f0a00049b08fd91de6583441387e3027238cc0189467236e0974141869d019e034c5f68f4d02be086480940d39de600049b08fd92c1a209c3d680f0819f000409c8e332de6012460e8f42818f5bcc60e40019de6) (q (ReplayFast.packedGroup 6 0x266034821113e2020c05080911b62205c3de87cd015a2d8c3bc8003147203d4038895301322d645a880cb0a7205040b6409993e2020c6d888170f7a000c51c84b50226042c04c8b55029a2d4204cc08313e219843598b5101622ba2034c9f1010602840488db1102a228c40b880d015a2d8c3bc8003147206fc70f8071152237cc2e8806302aa3cbc8ea92b9255219243238595164a076404c8b51012a01a473e409996aa2d8c5ac888109a21ab404c8de70faa41fc1f6906c814300449488ae88133020c4f883cb07b211445aa409780222ba2038c55701a901063ea84fa807f0374008c25d02ea004200cc0fb000630c43bf8a188023004403880fb226e3e040008041055e58840798019212e13a43f48ac901f1006607d80110aae44dc7c093eb04ba025c01f86f122f60fb400c403f815a03ec02082af0aae000c12e80990142007c1f6803e8083004407d913727d6000400180a70dd230c4004854f212e03e42688040814f004407d913727d6000c12e80ff020200c414780a68203000407984d1207a425a053c0ff198a01c407d972d0aae000400891370b2a3e049f5825d096a00c406a87eb16c6007c73786f5014e0fb40f39097146e03e207fc01101f644dc9f5800104ba4fc437880ff01e600c45b140ff802244dc9f584cd0e1101c607d904c80230974008904d1e06169c12d401181fe03ec0808011055e00040018025011603bc38480f9099e01c44d4909680e30f7c0a580711d11040607d83a1004a155c0779085189103feab9873f27d503e61368e7a81e707bc01540cb812a032c13b8e1281e300f410340ef807a1aba017c0ef079a00741d68f81038203742e5830501e200bc57f836101e629644d88b1281e7498401b817901b900be1d6805f003a5a3c4af878307da56a41f5802f082e52f4756969909ed03c606e8ae113ae570ca8c881515ca228c9308ad710de11bcb478ae881df00741d68f8100be00c42ab8ae881db00dc00f40098012067a075c0090f9100ae004802a81cf0024093406d801201b206ec00905790366004811e81af00245c640d580122ce2067c00908e1031e004880481770024ac840a180124f12049c00924d9020e0048b6080ff00245c8406780122cca02fc42f00234ad4008802d07e9004601683f9001201fc00e86af0c82019c00a805f005a00442ab8dcb1635019e001805f003a045c07386af00cd017e272802d07f213940498dbf0106171c02f80dd005a0074af484e3096a01fc00080bb04222f6c9fc936f08ae028205dd32d283e077c3ec88511fa23e3424e943d1f9a13cc55a40a18262085a049c02d09ca12d403f804f803a57a4724804e810700b400e84e52bd212d403f8dbf00021abc04188c3104e1f8c0498e831c4a26547f3409389ca1904016801d2bd2138c25a80a11f0e25fc04990088143139432084e3096a00b4715830b01270dcc72480dd1a79020e7eb8e231f0e3f2a03fc01d2e5a00749f5807f0eb61dac38188d10d5e425c38484cb05460074016917b27d601fc3b5875b0e0623440978f8102621abc6e990971b02207442887090996024c271808280ff04bc098807e81070974396800104da39ec7448be729a23a1203fc01d04ba3e048268903047100fe7458e8f1bea02840418e491cde01fc07f87ad1d26209c1d48e81007a01c40b48e890002163401f86e907bd02862678e8c81073a3c6fa80831d1234dc200919f1cfa2a0c73d408381b23a2c7478df51a6e05cc05d919f1cfa3a4c07d8e7b00e21a74063932c80ff392473780510b7d01c67458df500e23a3c1f4807e80e337d47458071003e0f9c03fc13f1d0501c6004803d08de020cb478bb2807f37d406b8e6e807b033c01dc03b0b960fb4079801f087a10e401e8e8c807700fc01d801f0872108c7f8803d800611e201dc03f008a188c1f3803d007638c408080711fcd00ee01f80bf008a0f9c9c284df096a4ad42c6803b1c4a3b947f08223080203645b78fa5000a3ee201dc03f008a188c01d803d84ba2cf40f88005258900ee311803f017e011495a9385096a137c01d902701a900ee2d8807f24fa11e401d825d02be112c3cf8e2d1c0638ac050803d01b213d470f83cf000a20cc71087c705a6041201fc62301d63a3c746842d08723a1400f83e71d0600fc95a8e69065637d469b8e8b099e409c8cf825d1f0253c473d403f81d63a3421c801f085a3a141f38e830c463a3c6fa803f0b62149c401825d1f024134a7888e281d7188c21e8445003e1c2480b83e71fca409c71740bf829e02f600281dc81530b64003408383d6199c000405b84fe000c99382d70e86277a025c005085e3c7a018c0ad0012020c00180a9017a016c03b80af06a6012c01880bf007e03b40759137203e0af411885d1007300e400f40ed80ee04b449b900e81d701dc000800301521bc49f88460817f02a404c8a4b1d1900c605f8077000202a47c080312d22238c7c88431230d02fe0048a2d126e08c400f848507d6484c23089e1163a2b6c05a87ca817b020c03b80030152012c05e82cf226e24dc80d40bd80ee02a473e8099014f002449780ef0be6076202dc08300ee000400180a900b613aa041c0030f0603ec9858a1880b7012c001805b12e60b142229187126d016ea86829b07b2025a02cce9305aa39fa025c7250096116c053404b81f6) (ReplayFast.packedGroup 6 0x172c18681e500ca19bc237836f00660fc2032c64d113e22a48f48819119227644f183152b8500ee02880310022155c03b8001027200b401d917e80ab155c03b80010022015425a80510062019409c802d021e00ee01d8b0c80cb12d427294a280ab013401f80110aae000c51680ab00960154008855706423eb457f8065164101564f08055060a014457f8b2115de1bf458c4055816a2bfc59090a915de0a243689383067d01362ab962b2dda0044538404b8aae012c0338b2a8097155c0258b3500a2000c18a838f0156015402689e7128628c45968db1102e1ef43be8477019605046d888170f7a1f341b1877d08ee025406280ca80970134039804a80cf00442ab804d00960c9c9488ada80cb0c54028404d8aae0844026962b00222b6a02ac55700cd014e53a8050809b155c0338b2d015a000c5188041009a070c3be804b0022536c1cc88170f7a1f3423b8077012a033456d8b35032a055479780a7165e1354266816c809b155c4f3404b8aae2a02019c57d00560f6402a8411081a26bc0328a8f2a260a8c9b98920805700ac03f9291006617ec01583e907da000c7618139008e007c04794bd2d1e012c7d6804d00da03f403a846b07a208aa026c3ed00565a3c00f80fb07d2169406781832aae0132025c3ed005600cc09c968f003e011c76180030bf601fc07d83e90b4a036418782e30252119c156808908f209ea019c02b00fe097407d83e907da16940198093003e0004025804100a200a470f8fa51e66021c2cc81c501cd012e015929100fd00ce0c4802b87da007c05e802b008e00ac04783ed07d201fc01685a501f609ec04280532d1e033a015c3ed07d201fc01685a5005603ac0198051005a01fc12e80fb000202e41948b290b2a1232019c05104ba03ec13d82b7011e00f40008d430b2a012c0648e831cde00cc0e28215188d012e0428098805700b4015901500a20024466402b805a01fc07d83e907da169401583c700a2012c13d8091011e02149778053019d024607d80970aae033a015c02d012200ac1f485a500a25ae40e880b90fe213542f78eea81231694b5c83e901f617ec000802d00fe1694048805101725bec2ca910f00a20ca412e9563013a07145944091805a024204ccdf51c4a38344698e26812f09ec0da956301231fc4028407f8aae0fb400880ec80eb0fb49ec406b83c2077a032d5eb04e50106056804080c70b0471c40418aae27f402081bf00e901062ab80750aae2e4c05d807f012217440588b8b13fa0264020927300c62e2495c88a1114e22dc4068451079635643e98f590d9a0192031c0b10aae2e2c5c9804124e602ec03f80910ba227f404c938d07b227d406f86cd16ce3d643f78b2b222e0fec03188bb00cb02cc37d4063812a14e43e687bd107a0334223819509a605b2020c55700fe02445c980b1171627f404c8065171e1b3c035844b016e220c95486470c92025c45d88610f7a018c06f8625012a063c066848b0332010204bc557012201fc5c980b1171601945c780bb0ba2025a05bc0bb0ba2228445b809680d727f45c4806b01bd01962ab8b9313fa01fc04880b71142229c45b880d00ca2d9c4fa8d591eb62e2205bc5571726024403f809925722e244fa8f59065e3eb2059c6b100a1025e04b94b88163155c03b801101be2bfc053c08101dd0286037809280ff155c03f40998aae01fc2ab89fd08ee037a04bc31700a102462ab8aaa811b0bd406d4083856a0142038cbf5039901ae0a687bf257101462ab805080d301ec00f406380c602ca032c6d10622174494b4051812e01441829291012227c40e180830efa01941cb88170f9a2d44028830500d20dec1b88a39168202540a180d080d3020c048877d16a20144182807113e2009c18794db15220a640018b2504ce28e2032c09100a20c141a98027061e536c5489223000604e451f80150456260c91b81fb227101460348065064e00445748065010601c44f880910efa36c40288b2500d6384c0ca8199016e2d549d09261270e13bc0f2823716822cec1738003147d01ae4f88b51012a000c51c4051813227c404180911b622054451880f100247a440b87bd00222ba4032821100d201c44a9864d10864efc43788c91bde08dc2c685b300a2023413e806b13e202541bd8a38813301dc000406580e2007c0088ae92c562ba404189f1152201a40388077012236c440b880f102a1ef440691e911460284592806507960fac1f3845116aa114c5a8810d034e092451c93a123ae44ec174828b147d01964f8808300e22a440488db1102e1ef440791e9102a228c0508b2510261ffc3f3877d00ca3be45aa93a103ca02641138b6280cb27c40418071152202446d888170f7a203c8f488151146028459288130ffe070c0328063014e26c45aa8b511d32020c038809113e2070c54887a30c4a23fc3248753136236c440987ff10be1df44a981670fb21f843ef879517fa21ac44e83d301322d8c0aa8f2f13921ab40018513147213f404a81991c25026604c8068814f01a404185d1043a2d8c04cc3250952026459d40a18c9a210c437821d119101a6034813881334fdc5ae40699c3e020c038895313e2000c0568a3916c61de405080911b62205c40788150f7a47a440088a300d2084404c8b250c9a02d443793bf119237bca1193090b9e1734028809500d5))) (q (ReplayFast.packedGroup 6 0xca4aa987fb0fc20c743d582550c9e2ca2009c00f000e00ac74d400f800e003c0228017002602f409c401b800e16ac022801302720014040805c802f001c00b800f800e003c05792b501f60caa007c08b000e00ac0a78051000e003c00cc04701fa00c4072801d04f6558cb4693ab0afa0bac098800300aa041a007c051001e0044003802b0652554c0548347044601f45948145006e0062007c007005608d4117800f00362fb4a508bed00420294003401b800e005e01580be801f003c003802b046a007400b92b50655005e003802b046a0074007827f00a23c7c023803101f9003e003802b046a005c0458005001d005e003802b046a08bc174957d008e03940308056801f001c015823500a208bc174801d04220044883806b0fb2455400d8389001e0cc400b401b800e00ac11a822f15060ba400e956309d612c200bc00101523b6ca628e688027139407e400f867a3942003c0070022014400d801d0026017c016800f042239249f791f105a6055a007c01b003a004c01695e900be0144003800f009e47c41fa400f8036004c016805f00a2003c00393252376004407182d31dda3b8c88597048027006c00e80510022003c00380130066005c78f8027075a0004014805b1cfe03a404e8fc91f6e034c16d88ef051a3d82014c051013e00a2013c01d04f209049d58409064a031a00bc0330026006c0038017004e03a200bc017003600745f98051000e014c1d6802e80a710bc06b40178036007400380168067004c00d801d00a2003c00382110452005c01983ad00b6014c8dd83670051014e190801a8067007413c824106424eaa00bcbf300a200440e38bf51382077c7108ee10fc220946b68f0c80270144003801327de0b544b54013800e014400d80171e3e000c00983ad134e0162009c00700a2006c78f800301ca035c009910c802f006c00e80510022003c0038211264a08bc8dd81f7002e05741d6805b01c5006e028800f000e03ec00d81d904f2090465097408037001c028800f045607d4ba091310271005e02880530065003e0038017003a014400d84b5001e00042cc8067005a019478f406780a2005c00e80010b32001c00d800f096a013c02f806581fa010c017c05b005d013e008802f05a601e2017c0111c423ce479a401b805e014400b8007003600b44fb8029802200a416a8fdb08c6507a014c0110239006e028802f002e007400085990022001c00d80e500be313c0328028803700440178051002e001c78f804f091e006c5f6406585aa3864a0f806680533884708941f005100be0288017003a001c108802f096a003c117802d00ca0394152800100b639fc3af8fb680cb08bc016832100a5003e25a805115060ba434f805d00e2039407e800f0279017601393c0805f00441088051002e0074003802f00be2fcc02e8229283e019416a80679ca63ce47a840658022507c00e805f17e600a4710405d802e00bc02f801104220144003822f15063c6c0714033a83e2702017c01104220144003941f005e0b4c771402f80225baa00bc007002e0144ba0869d06d24cc200bc00700a2005cba081390fa2076407d802f2ac5005e003823501f608ac2de821100a200cc34e85a31b8a562c09b8cbf02721f440db80010086005c325944c802f004425a8151002e0b1c5528fb68067001cba08050805f57c497b40299e723d2a003c00300ba00cc003802927560cf45b486a12afa46ec89880e500c2003c00a806514860a544de802f2a8d01962bb8327245a00bc19a83f480c3251c472405d800e00a49d5833d00662da42b7913101ca01740ec801501fa0a4c0b88093010e048a02ec033000e00a49d5833d237644c4008805101f6084402e8ec3052e1d7490192ed25f206f44c5405d800e00a41b893aa8067000c00380290066015c9d5833d16d21a84abe913100c20174472806503464aec063878b005d0196018805080af2da42bb957d041e015c47240618066001c02e802927560cf41178327005d0176019802901f600140ea4033800e00a4abe8b692262017461e817b006501762bb8209026a02b40634033800e00a45b485772262014407d822b041e46f4a3881d5006100a6001803300520ba4003805f01f601548e483892a4a0aac01785ad1da1015617480e500be03ec00a93bd0526251c098875d1b7227a2019c0030052001c02f80510262472401983892a4a00c46d4802f2576068a019c0070052017c00a80fd06e20152014c033000e076400a80fd096a004402891c9008201740148fa3283e084c05088e080bb001c01981d9002a5b3407e4033864208ac0fa8211000e017407e8015006501761088033000e12d41088011283e022c1b884090d1a072c7d14055a37e139a003c08b000d00fe2d180ad0125001e02e8139003a0154008803f04220044028801d000202a400383291cd2034c8f38edb067a027201fc03f283d0156ab88050809b3bec80f403f87161d7c691403b8ebe39a201bc01d018100ce008855714e201cc02680550022155c0198b1b0006014401d911324524b8c01b83d908be4e3414d8061049e028a01bc0110aae00dc034403b8022155c0198b1b006e007c03d855700ee0f6422f938d011e1d6c3b1876b07ea04543a04033807e00440d480030aae02ac025864d00a200c4360803b00be13947618b3d0456) (q (ReplayFast.packedGroup 5 0x5413f4017800a04e200ac00d0016001447081d9027209ec95a801307ea078c1fc4013802201440028024801b00140288007070d00260288005000e387c15d800c800b001c002801100020024028801f00be10bc00988e30056521c22185571619004e0118004801300140038051003e017c2f680210446009c217800b00121c1408185bd04f60a3403782628013002c050400580a2004400580050aae29c2002c00504fe10bc0094005800a04940028009002a017c00b4015800a0072004c00b01ce0c141a980412a2a205c3de800504f608dc008803d139a070c9df80f700962ac433080c3003204c400a800901c24ef419740198016039c1828041000a09ec11b803d139a4efc02580070fe216ac00c402980220096a33801a8047017c0038d3d12d60b0c0284021800e07fa00fc021005a001c0148d3d044605ba00ec01f0051006613d8245048609040058007004a1cd439d832f05e6258c170400b8422001c028800b046a006409c902d030e0074021809a803300641088051001608d4115802b001e061c00e804302fe302c2d185bd000e1f5c02494b3135e51c415c83cd1e0a0a1c107401d805615fc15d801b0022001c9ac94668037001c7c682bb1f4500660058138801f0044028800705ea020c1e1941f01f612d40de95790035002e028800700160064007802d0069003e0038f011f8a017c0074019800a0074011802f00be0062017c051001600a600387f1005a545a011c051001600ac011805f004f001c026402380a2002c01580072a2d007e00881c70fea1f844128593000e55dc000875f003e37d2005c00b00a2001c011805f0069008e00580510027001c051400b800a004c02f800b003a00660288211002f001c00088e30ebe521a009c0050022084400581c70fea1f84412801d00a2008c00c8017002610143af84d31be1008e00882110016071c3fa87e1104a01442c9801d003f001cabb8001180235b401d400b800a002c02f8051003e0b0c71a800b00a2007c161805f003a0844003800111c60a4401c401f8016023c02f801d00a2007c00385ec803f00443fd87df113a001c7cf85cb000232e47cb8f95131a12ec8d2400b800a014400e800b0582380c2e5801d002200040ab8e6907ce0a4400f400b8022084488387f50fc2001c0088f97000239ec76e8f99099e002a010c0070fe1006e0038323011a1d7c1e14019800e065a00bc0071c15004e00380631c11003e00382d50045001e00780070056004ca06808b029d004e00980070056005c05f801b02e9005e00e8007002e4ad4195808b002f01440038019001e004c057839b073a014400880070056) (ReplayFast.packedGroup 2 0x3ec0028051001a00ac0038139000600044d780f100510006002800d0016001c0ec802b0022014413f800f007e000400d80290b32110c0048f391cdd001e0068051000a002c0038213007e0e1a006c00511c2003400b8003256a00544d780f100250056005800503b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38534 : (runProg 6 (evenMask 217) (s38534,get4 s38534 0) p38534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h100 h102 h108 h110 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R Z7550 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z960,(R (R Z4869 u72 72) u102 102),Z960,Z960⟩,⟨Z1885,(R Z5988 u68 68),Z1885,Z1885⟩,⟨(R u49 Z2701 49),(R Z6729 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7665,(R u65 Z232 65)⟩,⟨Z1129,(R Z5218 u48 48),Z1129,Z1129⟩,⟨Z2064,Z6163,Z2064,Z2064⟩,⟨Z2906,(R (R Z6949 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z482 u12 12),(R Z4174 u48 48),(R Z7846 u108 108),(R Z482 u12 12)⟩,⟨Z1392,Z5370,Z1392,Z1392⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨Z3099,Z7104,Z3099,Z3099⟩⟩,⟨⟨Z718,(R Z4600 u102 102),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5689 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6580,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7472,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R (R Z7566 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u18 Z985 18),(R Z5069 u48 48),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1926,(R Z6019 u68 68),Z1926,Z1926⟩,⟨Z2750,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z290,Z3828,(R Z7693 u110 110),Z290⟩,⟨Z1254,Z5251,Z1254,Z1254⟩,⟨Z2115,Z6287,Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z6975,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4240 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5413 u48 48),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2317,Z6444,Z2317,Z2317⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7154 u110 110),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4660 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),(R Z5797 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2568 113),(R Z6612 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R (R Z7501 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3682,(R Z7600 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1051,Z5135,Z1051,Z1051⟩,⟨Z1942,Z6063,Z1942,Z1942⟩,⟨(R u126 Z2797 126),(R Z6822 u68 68),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,Z7746,(R u79 Z344 79)⟩,⟨(R u18 Z1296 18),Z5290,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2142,(R (R Z6350 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u126 Z2997 126),Z7014,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4354 u48 48),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1480,(R (R Z5528 u48 48) u90 90),Z1480,Z1480⟩,⟨(R (R Z2372 u48 48) u62 62),Z6512,(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,⟨(R u126 (R Z3224 u110 110) 126),(R (R Z7317 u24 24) u88 88),(R u126 (R Z3224 u110 110) 126),(R u126 (R Z3224 u110 110) 126)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4761 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),(R Z5828 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6659 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3722,(R Z7629 u110 110),(R Z139 u68 68)⟩,⟨(R u18 Z1082 18),Z5193,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2019,Z6111,Z2019,Z2019⟩,⟨(R u127 Z2852 127),(R (R Z6876 u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4014 u72 72) u102 102),(R (R Z7808 u108 108) u110 110),(R u65 Z434 65)⟩,⟨Z1355,(R Z5329 u90 90),Z1355,Z1355⟩,⟨Z2171,(R (R Z6376 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u127 Z3061 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z678,(R Z4456 u48 48),Z678,Z678⟩,⟨Z1511,(R (R Z5581 u48 48) u90 90),Z1511,Z1511⟩,⟨(R u49 Z2514 49),Z6544,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4795 u48 48) u72 72),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u100 Z1800 100),(R Z5864 u48 48),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2680,(R Z6695 u110 110),Z2680,Z2680⟩,⟨Z3495,(R (R Z7533 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R (R Z7554 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z965,(R Z4876 u72 72),Z965,Z965⟩,⟨Z1896,(R Z5995 u68 68),Z1896,Z1896⟩,⟨(R u49 Z2712 49),(R (R Z6743 u68 68) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z7671,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z5226 u90 90) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,(R (R Z6238 u24 24) u88 88),Z2084,Z2084⟩,⟨(R Z2910 u88 88),(R (R Z6953 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4200 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1396,(R Z5384 u102 102),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6411,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,(R Z7123 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z722 u110 110),(R Z4610 u102 102),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5728 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6587 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7574 u110 110),(R u65 Z32 65)⟩,⟨Z1005,Z5077,Z1005,Z1005⟩,⟨Z1930,(R Z6026 u68 68),Z1930,Z1930⟩,⟨(R Z2774 u62 62),(R (R (R Z6799 u24 24) u68 68) u88 88),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3832,(R Z7718 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1273,Z5263,Z1273,Z1273⟩,⟨Z2128,(R (R Z6296 u24 24) u88 88),Z2128,Z2128⟩,⟨Z2961,Z6982,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),Z4247,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,Z5457,Z1438,Z1438⟩,⟨(R Z2342 u110 110),(R Z6475 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3162 127),(R (R Z7163 u108 108) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4680 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6622,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,(R (R Z7505 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3690,(R Z7608 u110 110),(R (R Z87 u68 68) u82 82)⟩,⟨Z1058,(R Z5157 u102 102),Z1058,Z1058⟩,⟨Z1947,Z6072,Z1947,Z1947⟩,⟨(R u63 Z2811 63),(R Z6836 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z366,Z3882,(R Z7755 u110 110),Z366⟩,⟨Z1300,(R Z5299 u48 48),Z1300,Z1300⟩,⟨Z2146,(R (R Z6360 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u126 Z3008 126),Z7026,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4378 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R (R Z5538 u48 48) u90 90),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6518 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u126 (R Z3228 u110 110) 126),Z7340,(R u126 (R Z3228 u110 110) 126),(R u126 (R Z3228 u110 110) 126)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4770 u72 72) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1763 u102 102),Z5835,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,Z6667,Z2645,Z2645⟩,⟨Z3452,(R (R Z7521 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3729,Z7640,(R Z164 u36 36)⟩,⟨(R u18 Z1093 18),Z5197,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2027,Z6128,Z2027,Z2027⟩,⟨(R Z2881 u24 24),(R (R Z6887 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4030 u72 72),Z7815,(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5336 u48 48) u90 90),Z1369,Z1369⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R (R Z6383 u24 24) u88 88) u108 108),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3071,(R (R Z7088 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z691,(R Z4478 u102 102),Z691,Z691⟩,⟨(R Z1525 u62 62),Z5606,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6555 u110 110),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3256 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z926,(R (R Z4813 u72 72) u90 90),Z926,Z926⟩,⟨(R u100 Z1847 100),Z5950,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2684,Z6703,Z2684,Z2684⟩,⟨Z3517,(R (R Z7537 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4885 u48 48) u72 72),Z970,Z970⟩,⟨Z1913,(R Z6008 u68 68),Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R Z6768 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z258,Z3810,Z7677,Z258⟩,⟨Z1174,(R (R Z5231 u48 48) u90 90),Z1174,Z1174⟩,⟨Z2099,Z6255,Z2099,Z2099⟩,⟨(R u49 Z2920 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4218 u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1403,(R Z5388 u102 102),Z1403,Z1403⟩,⟨(R (R Z2263 u36 36) u48 48),Z6423,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3119,Z7129,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),Z4626,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1627 u24 24),(R Z5747 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),Z6595,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7581,(R u1 Z37 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z5098 u48 48),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1934,Z6040,Z1934,Z1934⟩,⟨(R Z2778 u62 62),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R Z7724 u108 108),(R u15 Z302 15)⟩,⟨(R Z1282 u90 90),(R Z5277 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,Z6323,Z2134,Z2134⟩,⟨Z2981,(R Z6996 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z603 76),Z4270,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,(R Z5499 u48 48),Z1447,Z1447⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5809 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6631,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z7509 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7614 u110 110),(R u1 Z91 1)⟩,⟨Z1069,Z5166,Z1069,Z1069⟩,⟨Z2002,Z6080,Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6846 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z3978 u72 72),(R Z7762 u108 108),(R Z379 u24 24)⟩,⟨Z1304,(R Z5307 u48 48),Z1304,Z1304⟩,⟨Z2150,(R (R Z6366 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u63 Z3025 63),(R Z7032 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4406 u48 48) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R (R (R Z5555 u48 48) u90 90) u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6523,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7361,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4780 u48 48) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5848 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,(R (R Z6675 u108 108) u110 110),Z2665,Z2665⟩,⟨Z3462,(R (R Z7525 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z194,Z3742,Z7645,Z194⟩,⟨Z1111,(R Z5204 u48 48),Z1111,Z1111⟩,⟨Z2033,Z6140,Z2033,Z2033⟩,⟨(R Z2885 u24 24),Z6929,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4042 u72 72),(R Z7828 u110 110),(R u65 Z452 65)⟩,⟨Z1376,Z5350,Z1376,Z1376⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R (R Z6388 u24 24) u88 88) u110 110),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3085,(R (R Z7092 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z695,Z4522,Z695,Z695⟩,⟨(R u126 Z1535 126),(R Z5639 u48 48),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2528 113),Z6563,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z940 u17 17),(R (R (R Z4822 u48 48) u72 72) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),(R Z5968 u68 68),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨Z2688,(R Z6713 u68 68),Z2688,Z2688⟩,⟨Z3538,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u65 Z24 65)⟩,⟨Z978,(R (R Z4898 u48 48) u72 72),Z978,Z978⟩,⟨(R Z1920 u102 102),(R (R Z6014 u68 68) u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6778 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z267,Z3816,Z7685,Z267⟩,⟨(R Z1180 u88 88),(R Z5243 u48 48),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,Z6272,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R Z6966 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z4226,Z512,Z512⟩,⟨Z1412,(R Z5399 u48 48),Z1412,Z1412⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6434 u110 110),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R Z3123 u108 108),Z7135,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4636 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R Z5791 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6603,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3320,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3665,Z7588,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1025,(R (R Z5111 u48 48) u90 90),Z1025,Z1025⟩,⟨Z1938,(R (R Z6048 u24 24) u88 88),Z1938,Z1938⟩,⟨(R u126 Z2788 126),(R (R Z6813 u68 68) u108 108),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3861,Z7731,(R u15 Z320 15)⟩,⟨Z1287,(R Z5282 u102 102),Z1287,Z1287⟩,⟨Z2138,Z6342,Z2138,Z2138⟩,⟨(R Z2990 u62 62),Z7007,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4294,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1470,(R Z5514 u90 90),Z1470,Z1470⟩,⟨Z2366,Z6499,Z2366,Z2366⟩,⟨(R u126 Z3214 126),(R (R Z7311 u24 24) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4751 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,(R Z5819 u48 48),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6647,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R (R Z7513 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R Z7624 u108 108),(R u65 Z127 65)⟩,⟨Z1074,Z5175,Z1074,Z1074⟩,⟨Z2010,Z6091,Z2010,Z2010⟩,⟨(R u127 Z2846 127),(R Z6861 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3994 u72 72) u90 90),Z7768,(R u1 Z415 1)⟩,⟨(R u18 Z1308 18),Z5316,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2154,(R (R Z6372 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5568 u48 48) u90 90),Z1503,Z1503⟩,⟨(R Z2505 u108 108),Z6536,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7392 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u18 Z876 18),(R Z4788 u72 72),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u100 Z1796 100),(R Z5857 u48 48),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2672 u36 36),(R Z6683 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3488,(R (R Z7529 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3749,Z7650,(R u65 Z221 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5211,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z6152 u108 108),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2896,(R Z6941 u108 108),Z2896,Z2896⟩⟩,⟨⟨Z476,Z4146,(R Z7839 u110 110),Z476⟩,⟨Z1387,(R Z5359 u48 48),Z1387,Z1387⟩,⟨Z2212,(R (R Z6394 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3091,Z7096,Z3091,Z3091⟩⟩,⟨⟨Z708,Z4542,Z708,Z708⟩,⟨(R u126 Z1542 126),(R Z5659 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2532 113),Z6571,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7437,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z950,(R (R Z4850 u72 72) u102 102),Z950,Z950⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u108 108),(R (R (R Z5975 u24 24) u68 68) u88 88),(R (R u100 (R Z1870 u68 68) 100) u108 108),(R (R u100 (R Z1870 u68 68) 100) u108 108)⟩,⟨(R u100 Z2692 100),(R Z6721 u68 68),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3557,(R (R Z7546 u24 24) u88 88),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R Z7551 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z961,(R (R (R Z4872 u48 48) u72 72) u102 102),Z961,Z961⟩,⟨Z1892,(R Z5991 u68 68),Z1892,Z1892⟩,⟨(R u49 Z2705 49),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7667,(R u65 Z233 65)⟩,⟨Z1141,(R Z5222 u90 90),Z1141,Z1141⟩,⟨(R u100 Z2073 100),Z6164,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2907 u88 88),(R (R Z6950 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4176 u48 48),(R Z7848 u108 108),(R Z483 u12 12)⟩,⟨Z1393,Z5371,Z1393,Z1393⟩,⟨Z2231,Z6407,Z2231,Z2231⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨(R Z719 u110 110),(R Z4604 u102 102),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5694 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6582 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7478,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7567,(R u65 Z29 65)⟩,⟨(R u18 Z986 18),Z5071,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1927,(R Z6022 u68 68),Z1927,Z1927⟩,⟨Z2753,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u72 72),Z3829,Z7696,(R Z294 u72 72)⟩,⟨(R Z1256 u17 17),(R Z5254 u48 48),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2116,Z6288,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z6978 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4242,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1429,(R Z5424 u90 90),Z1429,Z1429⟩,⟨Z2318,Z6446,Z2318,Z2318⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7157,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4664,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),(R (R Z5798 u48 48) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2569 113),(R Z6615 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R (R Z7502 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7601 u110 110),(R u65 Z66 65)⟩,⟨Z1052,Z5141,Z1052,Z1052⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨(R Z2802 u102 102),(R (R Z6825 u68 68) u110 110),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,Z7747,(R u79 Z346 79)⟩,⟨(R u18 Z1297 18),(R Z5294 u48 48),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2143,(R (R Z6354 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u126 Z3002 126),Z7015,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4355 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,(R Z5529 u90 90),Z1481,Z1481⟩,⟨Z2401,(R Z6514 u108 108),Z2401,Z2401⟩,⟨(R u126 Z3225 126),(R (R Z7318 u24 24) u88 88),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4764 u48 48) u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1737,Z5830,Z1737,Z1737⟩,⟨(R u113 Z2634 113),(R Z6660 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R (R Z7518 u24 24) u88 88) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z147,Z3725,Z7631,Z147⟩,⟨(R u18 Z1083 18),(R Z5194 u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2022,(R (R Z6114 u24 24) u88 88),Z2022,Z2022⟩,⟨Z2855,(R (R Z6878 u68 68) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4016 u72 72) u102 102),(R Z7810 u108 108),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z5331 u90 90) u102 102),Z1356,Z1356⟩,⟨Z2172,(R (R Z6378 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u127 Z3062 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4458,Z688,Z688⟩,⟨Z1512,(R (R Z5582 u48 48) u90 90),Z1512,Z1512⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4797 u72 72),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1808,(R Z5869 u48 48),Z1808,Z1808⟩,⟨(R u100 Z2681 100),(R Z6696 u110 110),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3496,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R (R Z7555 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z966,(R Z4877 u72 72),Z966,Z966⟩,⟨Z1897,(R Z5996 u68 68),Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R Z6746 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z244,Z3795,Z7672,Z244⟩,⟨Z1167,(R Z5227 u90 90),Z1167,Z1167⟩,⟨Z2086,(R (R Z6240 u24 24) u88 88),Z2086,Z2086⟩,⟨(R Z2911 u88 88),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u76 Z489 76),Z4202,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1398,(R Z5385 u102 102),Z1398,Z1398⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3112,(R Z7124 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R Z723 u110 110),(R Z4612 u102 102),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5734 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6588 u110 110),Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7576,(R u65 Z34 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5079 u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1931,(R Z6028 u68 68),Z1931,Z1931⟩,⟨(R Z2775 u62 62),(R (R (R Z6800 u24 24) u68 68) u88 88),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R Z298 u102 102),Z3842,(R Z7719 u110 110),(R Z298 u102 102)⟩,⟨Z1274,(R Z5264 u48 48),Z1274,Z1274⟩,⟨Z2130,Z6298,Z2130,Z2130⟩,⟨Z2965,Z6985,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),(R Z4258 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1439 76),(R Z5460 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2343 u110 110),(R Z6479 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3163 127),(R Z7166 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4686,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5803 u48 48) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R (R Z7506 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7610,Z88⟩,⟨Z1059,(R Z5158 u102 102),Z1059,Z1059⟩,⟨Z1977,Z6075,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6840 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3885,Z7758,(R Z376 u24 24)⟩,⟨Z1301,Z5301,Z1301,Z1301⟩,⟨Z2147,(R (R Z6362 u24 24) u88 88),Z2147,Z2147⟩,⟨(R Z3015 u90 90),(R (R Z7027 u108 108) u110 110),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4386 u90 90) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z5539 u90 90),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6519 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u126 (R Z3229 u110 110) 126),Z7343,(R u126 (R Z3229 u110 110) 126),(R u126 (R Z3229 u110 110) 126)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4773 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1765,(R Z5839 u48 48),Z1765,Z1765⟩,⟨Z2647,Z6668,Z2647,Z2647⟩,⟨Z3455,(R (R Z7522 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3730,Z7642,(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1094 18),(R Z5199 u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2028,Z6131,Z2028,Z2028⟩,⟨(R Z2882 u24 24),Z6894,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4034 u48 48) u72 72),Z7817,(R u65 Z447 65)⟩,⟨Z1370,Z5341,Z1370,Z1370⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R (R Z6384 u24 24) u88 88) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3074,(R (R Z7089 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z692,(R Z4498 u48 48),Z692,Z692⟩,⟨Z1528,(R (R Z5621 u48 48) u102 102),Z1528,Z1528⟩,⟨(R u113 Z2525 113),(R Z6556 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z934,(R (R Z4815 u72 72) u90 90),Z934,Z934⟩,⟨(R u100 Z1850 100),(R Z5955 u68 68),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2685 100),Z6706,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3521,(R (R Z7538 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z21 65)⟩,⟨(R u18 Z972 18),(R Z4889 u72 72),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1917,(R (R Z6010 u68 68) u108 108),Z1917,Z1917⟩,⟨(R u113 Z2732 113),(R Z6772 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z261,Z3811,(R Z7681 u108 108),Z261⟩,⟨(R Z1176 u88 88),(R Z5232 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2104,Z6256,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4219 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1405,(R Z5393 u48 48),Z1405,Z1405⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6426,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R Z3120 u108 108),Z7131,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4628,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1628 u24 24),(R Z5748 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6596,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3317,(R (R Z7494 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3651,(R Z7584 u110 110),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5103 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1935,Z6044,Z1935,Z1935⟩,⟨(R Z2779 u62 62),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R Z7726 u108 108),(R u15 Z305 15)⟩,⟨(R Z1283 u90 90),(R Z5278 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,Z6328,Z2135,Z2135⟩,⟨(R Z2986 u62 62),(R Z6997 u110 110),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4278 u102 102),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1452,(R Z5503 u48 48),Z1452,Z1452⟩,⟨Z2353,Z6495,Z2353,Z2353⟩,⟨(R u126 Z3208 126),(R (R Z7308 u24 24) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4710 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5811 u48 48) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6635 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R (R Z7510 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,Z7617,(R u1 Z92 1)⟩,⟨Z1070,(R Z5168 u48 48),Z1070,Z1070⟩,⟨Z2004,(R Z6083 u108 108),Z2004,Z2004⟩,⟨(R u127 Z2837 127),(R Z6847 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,(R Z3982 u72 72),(R Z7764 u110 110),Z406⟩,⟨(R u18 Z1305 18),(R Z5308 u48 48),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2151,(R (R Z6367 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u63 Z3037 63),(R Z7033 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4407 u48 48) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z5559 u90 90),Z1500,Z1500⟩,⟨(R (R Z2501 u108 108) u110 110),Z6527,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3241 63),(R Z7379 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4781 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5853 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z6676 u108 108) u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,Z7646,(R u1 Z200 1)⟩,⟨Z1112,Z5205,Z1112,Z1112⟩,⟨Z2034,Z6143,Z2034,Z2034⟩,⟨Z2886,(R (R Z6932 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z455,Z4126,(R Z7829 u110 110),Z455⟩,⟨Z1377,Z5352,Z1377,Z1377⟩,⟨Z2189,(R (R Z6390 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3086,(R (R Z7093 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z702,Z4534,Z702,Z702⟩,⟨(R u126 Z1536 126),(R Z5643 u48 48),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2529 113),Z6564,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z941 u17 17),(R Z4827 u72 72),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5970 u68 68),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u100 Z2689 100),(R Z6715 u68 68),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3542,(R (R Z7543 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z979,(R (R Z4899 u48 48) u72 72),Z979,Z979⟩,⟨(R Z1922 u102 102),(R (R Z6015 u68 68) u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z270,Z3817,Z7687,Z270⟩,⟨Z1181,Z5245,Z1181,Z1181⟩,⟨Z2110,(R Z6276 u108 108),Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z6967 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4228,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,(R Z5404 u48 48),Z1425,Z1425⟩,⟨Z2295,(R Z6436 u110 110),Z2295,Z2295⟩,⟨Z3124,Z7136,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z739 15),Z4638,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1644,(R (R Z5792 u48 48) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2549 49),Z6604,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R (R Z7498 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7595,(R u1 Z42 1)⟩,⟨Z1027,(R Z5112 u90 90),Z1027,Z1027⟩,⟨Z1939,Z6051,Z1939,Z1939⟩,⟨(R u126 Z2790 126),(R (R Z6814 u68 68) u110 110),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,Z7740,(R u79 Z340 79)⟩,⟨(R u18 Z1290 18),(R Z5283 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2139,Z6344,Z2139,Z2139⟩,⟨(R Z2991 u62 62),Z7009,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4298 u48 48),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1471,(R (R Z5517 u48 48) u90 90),Z1471,Z1471⟩,⟨(R (R Z2369 u48 48) u62 62),Z6500,(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u126 Z3216 126),(R (R Z7313 u24 24) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4754 u72 72) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1733 u36 36),Z5823,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2623 113),Z6648,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R (R Z7514 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z7626 u108 108),(R u65 Z128 65)⟩,⟨Z1075,(R Z5179 u48 48),Z1075,Z1075⟩,⟨Z2013,Z6095,Z2013,Z2013⟩,⟨(R u127 Z2847 127),(R (R Z6865 u68 68) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3998 u72 72),(R Z7778 u110 110),(R u1 Z421 1)⟩,⟨Z1311,(R Z5323 u48 48),Z1311,Z1311⟩,⟨Z2155,(R (R Z6373 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4436 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1505,(R Z5569 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2509 49),Z6539,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z7396,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R (R Z4790 u72 72) u102 102),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u100 Z1797 100),(R Z5858 u48 48),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2673 u36 36),(R Z6686 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3489,(R (R Z7530 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,Z7651,(R u65 Z225 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5213 u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6155 u110 110),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2897,(R (R Z6946 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z478,(R Z4154 u102 102),Z7840,Z478⟩,⟨Z1388,(R Z5364 u102 102),Z1388,Z1388⟩,⟨Z2214,(R (R Z6395 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3093,Z7100,Z3093,Z3093⟩⟩,⟨⟨Z709,(R Z4590 u102 102),Z709,Z709⟩,⟨(R u126 Z1546 126),Z5660,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7459,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z951,(R Z4852 u72 72),Z951,Z951⟩,⟨Z1871,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1871,Z1871⟩,⟨(R u100 Z2693 100),(R Z6723 u68 68),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3564,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u1 Z5 1)⟩,⟨Z963,(R (R Z4873 u72 72) u102 102),Z963,Z963⟩,⟨Z1893,(R Z5992 u68 68),Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R Z6738 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R Z7669 u110 110),(R u65 Z237 65)⟩,⟨Z1142,(R Z5223 u90 90),Z1142,Z1142⟩,⟨(R (R Z2080 u72 72) u102 102),Z6168,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z2908 u88 88),(R (R Z6951 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z484,Z4178,Z7852,Z484⟩,⟨Z1394,(R Z5382 u102 102),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6408,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,Z7118,Z3106,Z3106⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4606 u48 48) u102 102),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5721 u48 48) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6583 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7481 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7568,(R u65 Z30 65)⟩,⟨Z990,(R Z5074 u90 90),Z990,Z990⟩,⟨Z1928,(R Z6023 u68 68),Z1928,Z1928⟩,⟨Z2765,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2765,Z2765⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3830,(R Z7714 u110 110),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1259 u17 17),(R Z5259 u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2121,Z6292,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4244,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R (R Z5427 u48 48) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2338,Z6455,Z2338,Z2338⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7158 u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4668,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),(R Z5799 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2570 113),(R Z6616 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R (R Z7503 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7606,(R u65 Z68 65)⟩,⟨Z1053,(R Z5144 u48 48),Z1053,Z1053⟩,⟨Z1944,Z6067,Z1944,Z1944⟩,⟨Z2806,(R Z6826 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z349 u72 72),Z3880,Z7753,(R Z349 u72 72)⟩,⟨Z1298,Z5295,Z1298,Z1298⟩,⟨Z2144,(R (R Z6358 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u126 Z3003 126),(R Z7018 u110 110),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4356 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,(R (R Z5533 u90 90) u102 102),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6515 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u126 (R Z3226 u110 110) 126),(R (R Z7319 u24 24) u88 88),(R u126 (R Z3226 u110 110) 126),(R u126 (R Z3226 u110 110) 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4766 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1752 100),(R Z5832 u48 48),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2635 113),Z6662,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R Z7519 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z153,Z3726,Z7636,Z153⟩,⟨Z1085,Z5195,Z1085,Z1085⟩,⟨Z2024,(R (R Z6115 u24 24) u88 88),Z2024,Z2024⟩,⟨Z2859,(R Z6881 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),(R Z4018 u72 72),(R Z7811 u108 108),(R u65 Z440 65)⟩,⟨Z1364,(R Z5332 u90 90),Z1364,Z1364⟩,⟨Z2182,(R (R Z6380 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4462,Z689,Z689⟩,⟨Z1514,Z5601,Z1514,Z1514⟩,⟨(R u49 Z2516 49),(R Z6551 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z917,(R (R Z4804 u72 72) u102 102),Z917,Z917⟩,⟨Z1817,Z5883,Z1817,Z1817⟩,⟨Z2682,(R Z6698 u110 110),Z2682,Z2682⟩,⟨Z3498,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3613,(R (R Z7556 u24 24) u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨Z967,(R (R Z4879 u48 48) u72 72),Z967,Z967⟩,⟨Z1911,(R Z6003 u68 68),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3797,(R Z7673 u108 108),Z247⟩,⟨Z1168,(R Z5228 u90 90),Z1168,Z1168⟩,⟨Z2095,Z6244,Z2095,Z2095⟩,⟨Z2912,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2912,Z2912⟩⟩,⟨⟨Z492,Z4204,Z492,Z492⟩,⟨Z1399,(R (R Z5386 u48 48) u102 102),Z1399,Z1399⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨Z3115,Z7125,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z726 15),(R Z4616 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5736,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z6590,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z7577,Z35⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5084 u48 48),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1932,Z6031,Z1932,Z1932⟩,⟨Z2776,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3843,Z7722,(R (R Z299 u72 72) u102 102)⟩,⟨Z1277,Z5265,Z1277,Z1277⟩,⟨Z2131,Z6311,Z2131,Z2131⟩,⟨Z2968,Z6993,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z557 79),Z4262,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),(R (R Z5477 u48 48) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2344 u110 110),Z6483,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3164 127),(R Z7168 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4694 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5805 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),Z6624,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,Z7611,(R u1 Z89 1)⟩,⟨Z1063,(R Z5159 u102 102),Z1063,Z1063⟩,⟨Z1978,Z6076,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6842 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3886,(R (R Z7759 u108 108) u110 110),(R Z377 u24 24)⟩,⟨(R u18 Z1302 18),(R Z5303 u48 48),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2148,(R (R Z6363 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3018,(R Z7029 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4388 u90 90) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R (R Z5552 u90 90) u102 102),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6520 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z7350,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4775 u72 72) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1783,(R Z5843 u48 48),Z1783,Z1783⟩,⟨Z2652,Z6670,Z2652,Z2652⟩,⟨Z3456,(R (R Z7523 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3732,Z7643,(R (R Z166 u12 12) u36 36)⟩,⟨(R u18 Z1095 18),Z5200,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2029,Z6135,Z2029,Z2029⟩,⟨(R Z2883 u24 24),(R Z6896 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4036 u48 48) u72 72),(R Z7819 u110 110),(R u65 Z449 65)⟩,⟨Z1371,(R Z5343 u102 102),Z1371,Z1371⟩,⟨(R Z2186 u108 108),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3079,(R (R (R Z7090 u24 24) u88 88) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z693,(R Z4500 u48 48),Z693,Z693⟩,⟨(R u126 Z1530 126),(R Z5634 u48 48),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2526 113),Z6558,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z935,(R (R (R Z4817 u72 72) u90 90) u102 102),Z935,Z935⟩,⟨(R u100 Z1856 100),(R Z5956 u68 68),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2686,Z6710,Z2686,Z2686⟩,⟨Z3525,(R (R Z7539 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u18 Z973 18),(R (R Z4890 u48 48) u72 72),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1918 u102 102),(R (R Z6011 u68 68) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6775 u68 68) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z262,Z3813,(R Z7682 u110 110),Z262⟩,⟨(R Z1177 u88 88),Z5236,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2105,Z6260,Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6959,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z503,(R Z4220 u102 102),Z503,Z503⟩,⟨Z1407,Z5395,Z1407,Z1407⟩,⟨(R (R Z2266 u12 12) u36 36),Z6428,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3121 u108 108),(R Z7132 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z5789 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6598,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R (R Z7495 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7585,(R u1 Z39 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5104 u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1936,(R (R Z6046 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u126 Z2781 126),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7727 u110 110),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z5280 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,(R Z6331 u108 108),Z2136,Z2136⟩,⟨(R Z2988 u62 62),Z6999,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4280 u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1464,(R Z5504 u48 48),Z1464,Z1464⟩,⟨Z2355,Z6496,Z2355,Z2355⟩,⟨(R u126 Z3210 126),(R (R Z7309 u24 24) u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4712 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5812 u48 48) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6639 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R (R Z7511 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7619 u110 110),(R u1 Z104 1)⟩,⟨Z1071,Z5170,Z1071,Z1071⟩,⟨Z2006,(R Z6084 u108 108),Z2006,Z2006⟩,⟨(R u127 Z2840 127),(R (R Z6858 u68 68) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3984 u72 72),(R Z7765 u110 110),(R u1 Z408 1)⟩,⟨(R u18 Z1306 18),Z5310,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2152,(R (R Z6368 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u127 Z3045 127),Z7034,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4408 u48 48) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,(R (R Z5562 u48 48) u90 90),Z1501,Z1501⟩,⟨(R (R Z2502 u108 108) u110 110),Z6530,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3244 63),Z7380,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4782 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),Z5854,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6678 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,(R (R (R Z7527 u24 24) u88 88) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,(R Z7647 u108 108),(R u1 Z201 1)⟩,⟨Z1122,Z5206,Z1122,Z1122⟩,⟨Z2040,Z6148,Z2040,Z2040⟩,⟨Z2888,Z6937,Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4134 u90 90),(R (R Z7833 u108 108) u110 110),Z459⟩,⟨Z1381,(R Z5354 u102 102),Z1381,Z1381⟩,⟨Z2191,(R (R Z6391 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3087,(R (R Z7094 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z703,(R Z4538 u48 48),Z703,Z703⟩,⟨Z1540,(R Z5648 u48 48),Z1540,Z1540⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z948,(R Z4836 u72 72),Z948,Z948⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5972 u68 68),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u100 Z2690 100),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3543,(R (R Z7544 u24 24) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7564 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z980,(R Z5059 u90 90),Z980,Z980⟩,⟨Z1923,(R (R Z6016 u68 68) u110 110),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z272,Z3823,Z7691,Z272⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2112,(R Z6279 u110 110),Z2112,Z2112⟩,⟨(R u113 Z2947 113),Z6972,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4238 u48 48),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),(R Z5408 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2300,Z6438,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z7148 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1645,(R Z5794 u102 102),Z1645,Z1645⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6608,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3324,(R (R Z7499 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3677,Z7596,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1046 u17 17),Z5127,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1940,Z6052,Z1940,Z1940⟩,⟨Z2792,(R Z6816 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R Z7743 u108 108),(R u79 Z341 79)⟩,⟨Z1291,Z5285,Z1291,Z1291⟩,⟨Z2140,Z6346,Z2140,Z2140⟩,⟨(R u126 Z2992 126),(R Z7011 u108 108),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4302,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1478,(R Z5521 u90 90),Z1478,Z1478⟩,⟨(R Z2370 u48 48),Z6504,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u126 Z3218 126),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z758,(R (R Z4759 u72 72) u102 102),Z758,Z758⟩,⟨(R Z1734 u36 36),(R Z5824 u48 48),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6655 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R (R Z7515 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R Z7627 u110 110),(R u65 Z129 65)⟩,⟨Z1076,(R Z5183 u48 48),Z1076,Z1076⟩,⟨Z2015,Z6096,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R Z6866 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4002 u72 72),Z7794,(R u1 Z424 1)⟩,⟨Z1341,(R Z5327 u90 90),Z1341,Z1341⟩,⟨Z2156,(R (R Z6374 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,Z4440,Z669,Z669⟩,⟨Z1506,(R (R Z5573 u48 48) u90 90),Z1506,Z1506⟩,⟨(R u49 Z2510 49),Z6540,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z4791 u72 72),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u100 Z1798 100),Z5860,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2678,(R Z6688 u108 108),Z2678,Z2678⟩,⟨Z3491,(R (R Z7531 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,(R Z7656 u110 110),(R u65 Z226 65)⟩,⟨(R Z1126 u88 88),Z5215,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u100 Z2061 100),(R Z6156 u110 110),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2899,(R (R Z6947 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R Z480 u12 12),Z4158,Z7842,(R Z480 u12 12)⟩,⟨Z1389,Z5366,Z1389,Z1389⟩,⟨Z2215,(R (R Z6398 u24 24) u88 88),Z2215,Z2215⟩,⟨Z3094,(R Z7102 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z711,(R Z4592 u102 102),Z711,Z711⟩,⟨(R Z1547 u90 90),(R Z5673 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2534 113),Z6578,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7464 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z952,(R (R Z4855 u48 48) u72 72),Z952,Z952⟩,⟨Z1873,(R Z5978 u68 68),Z1873,Z1873⟩,⟨Z2695,(R (R Z6726 u68 68) u108 108),Z2695,Z2695⟩,⟨Z3566,(R (R (R Z7548 u24 24) u88 88) u110 110),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u1 Z8 1)⟩,⟨Z964,(R (R Z4874 u72 72) u102 102),Z964,Z964⟩,⟨Z1894,(R Z5994 u68 68),Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R Z6741 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3793,Z7670,(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z5224 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R Z2909 u88 88),(R (R Z6952 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z485 u12 12),Z4190,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1395,(R Z5383 u102 102),Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z6410,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,Z7121,Z3108,Z3108⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4608 u48 48) u102 102),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5723 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2539 113),(R Z6584 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3295 127),(R Z7485 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7571,(R u65 Z31 65)⟩,⟨(R Z995 u24 24),Z5076,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1929,(R Z6024 u68 68),Z1929,Z1929⟩,⟨Z2769,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3831,Z7717,(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1260 u17 17),Z5261,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2122,(R (R Z6294 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4246,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1437 76),Z5447,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2339,Z6464,Z2339,Z2339⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7159 u110 110),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4678 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R Z5800 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z6619,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R Z7504 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R Z7607 u108 108),(R u65 Z70 65)⟩,⟨Z1057,Z5145,Z1057,Z1057⟩,⟨Z1946,Z6068,Z1946,Z1946⟩,⟨(R u63 Z2808 63),(R (R Z6835 u68 68) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z364,Z3881,(R Z7754 u108 108),Z364⟩,⟨(R u18 Z1299 18),Z5296,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2145,(R (R Z6359 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3005,Z7020,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z630 15),(R Z4374 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R Z5535 u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u126 (R Z3227 u110 110) 126),Z7333,(R u126 (R Z3227 u110 110) 126),(R u126 (R Z3227 u110 110) 126)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4768 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1753 100),(R Z5833 u48 48),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7520 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3727,(R Z7638 u108 108),(R (R Z163 u12 12) u36 36)⟩,⟨Z1086,Z5196,Z1086,Z1086⟩,⟨Z2025,(R (R Z6116 u24 24) u88 88),Z2025,Z2025⟩,⟨Z2871,(R Z6882 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),(R Z4024 u72 72),(R Z7813 u110 110),(R u65 Z441 65)⟩,⟨Z1366,(R Z5333 u90 90),Z1366,Z1366⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3068,(R (R Z7087 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z690,Z4470,Z690,Z690⟩,⟨Z1517,(R Z5604 u48 48),Z1517,Z1517⟩,⟨(R u49 Z2518 49),(R Z6552 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z922,(R (R Z4809 u48 48) u72 72),Z922,Z922⟩,⟨(R u100 Z1845 100),Z5910,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2683 100),(R Z6700 u110 110),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3510,(R (R Z7536 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R (R (R Z7557 u24 24) u88 88) u108 108) u110 110),(R u65 Z19 65)⟩,⟨Z969,(R Z4883 u72 72),Z969,Z969⟩,⟨Z1912,(R Z6007 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z6767 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3799,(R Z7674 u110 110),Z249⟩,⟨Z1171,(R Z5230 u90 90),Z1171,Z1171⟩,⟨Z2096,Z6252,Z2096,Z2096⟩,⟨(R u49 Z2917 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4210,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1401,(R Z5387 u102 102),Z1401,Z1401⟩,⟨Z2245,Z6420,Z2245,Z2245⟩,⟨(R Z3118 u108 108),Z7127,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4624,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1606,(R Z5739 u48 48),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6591,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7578,(R u1 Z36 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5095,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1933,Z6032,Z1933,Z1933⟩,⟨(R Z2777 u62 62),(R (R (R (R Z6802 u24 24) u68 68) u88 88) u110 110),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨Z300,Z3847,(R (R Z7723 u108 108) u110 110),Z300⟩,⟨Z1280,Z5266,Z1280,Z1280⟩,⟨Z2133,Z6318,Z2133,Z2133⟩,⟨Z2980,Z6994,Z2980,Z2980⟩⟩,⟨⟨(R u76 Z594 76),Z4266,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1442 u90 90),(R Z5490 u48 48),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2345 u110 110),Z6490,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3165 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4696 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5807 u48 48) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6628,Z2594,Z2594⟩,⟨Z3372,(R (R (R Z7508 u24 24) u88 88) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R Z7613 u108 108),(R u1 Z90 1)⟩,⟨Z1064,(R (R Z5161 u48 48) u102 102),Z1064,Z1064⟩,⟨Z2001,Z6079,Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R (R Z6844 u68 68) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z3895 u72 72),(R Z7761 u108 108),(R Z378 u24 24)⟩,⟨(R u18 Z1303 18),Z5305,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2149,(R (R Z6364 u24 24) u88 88),Z2149,Z2149⟩,⟨(R u63 Z3024 63),(R Z7030 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4394 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R (R Z5554 u90 90) u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6522,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z7356,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4777 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),(R Z5847 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,⟨Z3460,(R (R Z7524 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3735,Z7644,(R (R Z167 u12 12) u36 36)⟩,⟨Z1110,Z5201,Z1110,Z1110⟩,⟨Z2030,Z6139,Z2030,Z2030⟩,⟨(R Z2884 u24 24),(R (R Z6918 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4038 u72 72),(R (R Z7823 u108 108) u110 110),(R u65 Z450 65)⟩,⟨Z1375,(R Z5348 u48 48),Z1375,Z1375⟩,⟨(R Z2187 u110 110),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3083,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3083,Z3083⟩⟩,⟨⟨Z694,Z4502,Z694,Z694⟩,⟨Z1534,Z5636,Z1534,Z1534⟩,⟨(R u113 Z2527 113),Z6559,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z4819 u72 72) u90 90),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5959 u68 68),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u100 Z2687 100),Z6712,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3536,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z23 65)⟩,⟨(R u18 Z974 18),(R (R Z4894 u48 48) u72 72),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1919 u102 102),(R (R Z6012 u68 68) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6776 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z263,Z3814,(R Z7683 u110 110),Z263⟩,⟨(R Z1179 u88 88),Z5240,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,Z6264,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6960,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4224,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1409,Z5398,Z1409,Z1409⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z6430 u108 108),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R Z3122 u108 108),(R Z7133 u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4634 u48 48),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R Z5790 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),Z6600,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7587,(R u1 Z40 1)⟩,⟨Z1023,(R Z5108 u90 90),Z1023,Z1023⟩,⟨Z1937,(R (R Z6047 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2783,(R Z6808 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7729 u110 110),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R (R Z5281 u48 48) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2137,(R Z6332 u108 108),Z2137,Z2137⟩,⟨Z2989,Z7000,Z2989,Z2989⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4282,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1465,(R Z5510 u90 90),Z1465,Z1465⟩,⟨Z2357,Z6498,Z2357,Z2357⟩,⟨(R u126 Z3212 126),(R (R Z7310 u24 24) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4716 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5818,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6643,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R (R Z7512 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R (R Z7623 u108 108) u110 110),(R u65 Z126 65)⟩,⟨Z1072,(R Z5174 u48 48),Z1072,Z1072⟩,⟨Z2009,(R Z6087 u110 110),Z2009,Z2009⟩,⟨(R u127 Z2841 127),(R Z6860 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3986 u72 72),Z7766,(R u1 Z414 1)⟩,⟨Z1307,(R Z5313 u90 90),Z1307,Z1307⟩,⟨Z2153,(R (R Z6371 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z7036,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4410 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,(R Z5567 u90 90),Z1502,Z1502⟩,⟨(R (R Z2503 u108 108) u110 110),Z6535,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3247 63),(R Z7384 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u18 Z875 18),(R (R Z4785 u72 72) u90 90),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨(R Z2671 u36 36),(R Z6679 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,(R (R Z7528 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3747,(R Z7648 u110 110),(R u1 Z213 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5208 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2046,(R Z6151 u108 108),Z2046,Z2046⟩,⟨Z2891,Z6939,Z2891,Z2891⟩⟩,⟨⟨Z465,Z4142,(R Z7836 u108 108),Z465⟩,⟨Z1382,Z5356,Z1382,Z1382⟩,⟨Z2193,(R (R Z6392 u24 24) u88 88),Z2193,Z2193⟩,⟨Z3088,Z7095,Z3088,Z3088⟩⟩,⟨⟨Z705,(R Z4540 u48 48),Z705,Z705⟩,⟨(R u126 Z1541 126),Z5656,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z7419 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z949,(R Z4842 u72 72),Z949,Z949⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R (R Z5974 u24 24) u68 68) u88 88),(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,⟨Z2691,(R Z6718 u68 68),Z2691,Z2691⟩,⟨Z3553,(R (R Z7545 u24 24) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7565 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u18 Z984 18),(R Z5064 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1925,(R Z6018 u68 68),Z1925,Z1925⟩,⟨(R u113 Z2745 113),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z281,Z3826,(R Z7692 u108 108),Z281⟩,⟨Z1236,(R Z5249 u102 102),Z1236,Z1236⟩,⟨Z2113,(R Z6280 u110 110),Z2113,Z2113⟩,⟨(R u113 Z2952 113),Z6974,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4239 u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1427,(R Z5412 u48 48),Z1427,Z1427⟩,⟨Z2312,Z6442,Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z7150,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4658 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),(R Z5796 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6611 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3325,(R (R Z7500 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7599,(R u1 Z44 1)⟩,⟨(R Z1048 u17 17),(R Z5134 u48 48),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1941,Z6060,Z1941,Z1941⟩,⟨(R u126 Z2794 126),(R Z6817 u68 68),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7744 u110 110),(R u79 Z343 79)⟩,⟨(R u18 Z1293 18),(R Z5288 u48 48),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2141,Z6348,Z2141,Z2141⟩,⟨Z2994,(R Z7012 u110 110),Z2994,Z2994⟩⟩,⟨⟨Z618,(R Z4336 u102 102),Z618,Z618⟩,⟨Z1479,(R Z5525 u90 90),Z1479,Z1479⟩,⟨(R (R Z2371 u48 48) u62 62),Z6507,(R (R Z2371 u48 48) u62 62),(R (R Z2371 u48 48) u62 62)⟩,⟨(R u126 Z3221 126),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4760 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1735 u36 36),Z5826,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6656 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R (R Z7516 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7628 u110 110),(R u65 Z130 65)⟩,⟨(R u18 Z1081 18),(R Z5188 u48 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2016,Z6100,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R (R Z6870 u68 68) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4006 u72 72),(R Z7799 u110 110),(R u1 Z426 1)⟩,⟨Z1343,(R Z5328 u90 90),Z1343,Z1343⟩,⟨Z2170,(R (R Z6375 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u127 Z3057 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4454 u48 48),Z671,Z671⟩,⟨Z1508,(R (R Z5577 u48 48) u90 90),Z1508,Z1508⟩,⟨(R u49 Z2511 49),Z6543,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R Z4792 u72 72),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u100 Z1799 100),(R Z5863 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2679 100),(R Z6691 u110 110),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3493,(R (R Z7532 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,Z7657,(R u65 Z227 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5217,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u100 Z2062 100),Z6159,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2902,(R (R Z6948 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R Z481 u12 12),Z4164,(R (R Z7845 u108 108) u110 110),(R Z481 u12 12)⟩,⟨Z1390,(R Z5369 u48 48),Z1390,Z1390⟩,⟨Z2229,(R (R Z6399 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3096,(R Z7103 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z714,(R Z4598 u102 102),Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5676 u48 48) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6579,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7470 u110 110),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z953,(R Z4857 u72 72),Z953,Z953⟩,⟨Z1874,(R Z5986 u68 68),Z1874,Z1874⟩,⟨Z2700,(R Z6728 u68 68),Z2700,Z2700⟩,⟨Z3575,(R (R Z7549 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38534 ok38534)
