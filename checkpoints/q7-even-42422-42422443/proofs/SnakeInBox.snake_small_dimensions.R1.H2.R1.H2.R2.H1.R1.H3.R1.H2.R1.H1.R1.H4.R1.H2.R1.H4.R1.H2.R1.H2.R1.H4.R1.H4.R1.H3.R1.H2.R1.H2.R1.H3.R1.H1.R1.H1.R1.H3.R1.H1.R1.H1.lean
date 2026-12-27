import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564659515436) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 14764703756) (lf 57727112241161) (lf 57727112241161)) (lf 51133398278219) (lf 139104664527069)) (node (node (lf 11476885643) (lf 105014769303564) (lf 11476885643) (lf 11476885643)) (node (lf 133053122240658) (lf 655396) (lf 133053122240658) (lf 133053122240658)) (lf 16040927463) (lf 3473693)) (node (node (lf 12282175639) (lf 1564742) (lf 12282175639) (lf 12282175639)) (node (lf 35738221912093) (lf 103366441533496) (lf 35738221912093) (lf 35738221912093)) (lf 15906676909) (lf 3178857)) (node (node (lf 121508719730837) (lf 1044950569250971730) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698504331) (lf 8707854098070271393852) (lf 14698504331) (lf 14698504331)) (lf 16577880279) (lf 100065759117336))) (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (node (lf 58827026554891) (lf 129749620490252) (lf 58827026554891) (lf 58827026554891)) (lf 1810525) (lf 2105567)) (node (node (lf 11745239183) (lf 12819005460) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 107757508788260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132506789404841) (lf 3522857)) (node (node (lf 84122774184073) (lf 15571083368) (lf 84122774184073) (lf 84122774184073)) (node (lf 1135012671898730652) (lf 127555966140476) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16040714415) (lf 3187075)) (node (node (lf 1826977) (lf 7231790284410349322248) (lf 1826977) (lf 1826977)) (lf 130856783569098) (lf 136905775554745) (lf 94568469331996))) (node (node (node (lf 10134560903) (lf 119860592590926) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898317) (lf 9932767252) (lf 33538124898317) (lf 33538124898317)) (lf 1827023) (lf 8657969217)) (node (node (lf 10738606222) (lf 1564708) (lf 10738606222) (lf 10738606222)) (node (lf 136902151184567) (lf 103365233573926) (lf 136902151184567) (lf 136902151184567)) (lf 7315742763) (lf 3178821)) (node (node (lf 1946378259) (lf 1004413780731969604) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 13556645962) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7852679251) (lf 8855139796094808195088)) (node (node (lf 10805813401) (lf 111059801817096) (lf 10805813401) (lf 10805813401)) (lf 133605092909203) (lf 8389615707) (lf 131951865233436))) (node (node (node (lf 11342520455) (lf 860280996443275272) (lf 11342520455) (lf 11342520455)) (node (lf 96218744414351) (lf 8117513229723985657876) (lf 96218744414351) (lf 96218744414351)) (lf 7047258149) (lf 3211529)) (node (node (lf 1677893651) (lf 1099000915765919782) (lf 1677893651) (lf 1677893651)) (node (lf 103916399648939) (lf 11409080362) (lf 103916399648939) (lf 103916399648939)) (lf 13429734148749317144620) (lf 3211601)) (node (node (lf 8043618171440365453450) (lf 129757338239046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387742214) (lf 129757942218856) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 139104933028083) (lf 8855364976076177129488)) (node (node (lf 96218610196615) (lf 1098959680723648524) (lf 96218610196615) (lf 96218610196615)) (lf 7852302357) (lf 68727329235005) (lf 105564391079976)))) (node (node (node (node (lf 1161938600137375748) (lf 131952938975276) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728185999369) (lf 882806686598234124) (lf 57728185999369) (lf 57728185999369)) (lf 104576584825608357357895706) (lf 9445872513900345131228)) (node (node (lf 24740957921293) (lf 122608700391436) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796967) (lf 15838576676) (lf 31339772796967) (lf 31339772796967)) (lf 16577781927) (lf 3473695)) (node (node (lf 12282159239) (lf 13556768842) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187757) (lf 12348686392) (lf 106115557187757) (lf 106115557187757)) (lf 7584211051) (lf 3178861)) (node (node (lf 990895282853224602) (lf 1044956066809110620) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15906611403) (lf 1098986069003206724) (lf 15906611403) (lf 15906611403)) (lf 16577650871) (lf 136349643374616))) (node (node (node (lf 2483200005) (lf 1785946) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 81369229459476) (lf 102815948431499) (lf 102815948431499)) (lf 8389369885) (lf 2056415)) (node (node (lf 11745222791) (lf 1004410478975811604) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 1062957271447273508) (lf 35737953558569) (lf 35737953558569)) (lf 136905372803301) (lf 3440943)) (node (node (lf 10268893321) (lf 16376127604) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 111063828348996) (lf 532543) (lf 532543)) (lf 62129856913489) (lf 3441021)) (node (node (lf 1826971) (lf 9127100424) (lf 1826971) (lf 1826971)) (lf 1071978770998050958) (lf 141303956283625) (lf 105563585773596))) (node (node (node (lf 747680011046158471) (lf 131956025983066) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59927477723173) (lf 129752305074196) (lf 59927477723173) (lf 59927477723173)) (lf 1594336947366314084) (lf 17249018097)) (node (node (lf 3422724115) (lf 122609103093796) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184553) (lf 11140726822) (lf 136902151184553) (lf 136902151184553)) (lf 15906726091) (lf 3342661)) (node (node (lf 6107127827) (lf 1062972120760156228) (lf 6107127827) (lf 6107127827)) (node (lf 869299194305118368) (lf 134153975529546) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846332147) (lf 92368640737296)) (node (node (lf 12953329809) (lf 127552476479496) (lf 12953329809) (lf 12953329809)) (lf 133055269986450) (lf 16980599019) (lf 8855211866882985787432))) (node (node (node (lf 11342520453) (lf 909801897895477256) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 9003056024455457079316) (lf 855780147877691534) (lf 855780147877691534)) (lf 7852564549) (lf 3178765)) (node (node (lf 86321931657363) (lf 105014769532970) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010609527555859234970) (lf 127554758180906) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 139104396091627) (lf 3473751)) (node (node (lf 51131384569877) (lf 1004418179181199434) (lf 51131384569877) (lf 51131384569877)) (node (lf 1908873) (lf 7231970454783723536440) (lf 1908873) (lf 1908873)) (lf 138555110105330) (lf 138548129792016)) (node (node (lf 127005875364007) (lf 5369004044) (lf 127005875364007) (lf 127005875364007)) (lf 12617996332616565440534) (lf 139105067245805) (lf 131952670539816)))) (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 107756837699596) (lf 128104447402121) (lf 128104447402121)) (lf 121510733373595) (lf 9335178535360133824700)) (node (node (lf 9887652997286160605194) (lf 14965932044) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135802102669491) (lf 882806686598234148) (lf 135802102669491) (lf 135802102669491)) (lf 13282196226605860044900) (lf 3195173)) (node (node (lf 1253401) (lf 778320) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 129754720993336) (lf 139100906021037) (lf 139100906021037)) (lf 16175194347) (lf 3375473)) (node (node (lf 270359) (lf 1099008066416705644) (lf 270359) (lf 270359)) (node (lf 15839346884) (lf 9003002007648207601732) (lf 15839346884) (lf 15839346884)) (lf 66528306077753) (lf 9150449835259330035736))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064430763) (lf 91269397528596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16980353181) (lf 1958111)) (node (node (lf 1187857) (lf 105013293219860) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 129749620490276) (lf 66524279136297) (lf 66524279136297)) (lf 15638241449) (lf 3522871)) (node (node (lf 101715094446217) (lf 1099000916571226162) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 127556503011396) (lf 1581247) (lf 1581247)) (lf 141303419347177) (lf 3408255)) (node (node (lf 1826959) (lf 91268592222216) (lf 1826959) (lf 1826959)) (lf 1513271052884099088) (lf 136905641238713) (lf 7084387479601361141788))) (node (node (node (lf 22541666230281) (lf 129755190755423) (lf 22541666230281) (lf 22541666230281)) (node (lf 12617883818) (lf 7748461254658811691028) (lf 12617883818) (lf 12617883818)) (lf 1925351) (lf 3162371)) (node (node (lf 10403094675) (lf 122610311200804) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780456) (lf 7231952430489609371686) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16846250187) (lf 3293511)) (node (node (lf 10537361547) (lf 12818448454) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 15838576720) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577880243) (lf 105562780467216)) (node (node (lf 10773348923201055662084) (lf 7748515291257270468616) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 7852499027) (lf 16846315707) (lf 102265856147496))) (node (node (node (lf 6198790635083801870468) (lf 1004418174752014344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1378164161762451474) (lf 11408850980) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 16443580645) (lf 3457297)) (node (node (lf 83572884127876) (lf 12819251250) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 846770193803214890) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15906726061) (lf 3473755)) (node (node (lf 85837127663780156267462668) (lf 1099000918181838922) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1486246157188972619) (lf 7748515317645549535288) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8121147479) (lf 6715371531134182948888)) (node (node (lf 1035927981128999046) (lf 11408850956) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14430134423) (lf 139105067180221) (lf 102266124582956)))) (node (node (node (node (lf 1089541) (lf 105565599039546) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 127550328717324) (lf 127554691580040) (lf 127554691580040)) (lf 8191345281055680184474) (lf 115457138689183988937637950)) (node (node (lf 3154255887) (lf 127550328922124) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 945857082320945188) (lf 135801968418983) (lf 135801968418983)) (lf 13282196226605860044840) (lf 3326245)) (node (node (lf 10330428900450345598996) (lf 14765514844) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 111063291478076) (lf 139101174472861) (lf 139101174472861)) (lf 16040943823) (lf 3424633)) (node (node (lf 1319067) (lf 828737101985054728) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 8707908153360427843666) (lf 1695823) (lf 1695823)) (lf 13872528070710259417144) (lf 9297915703657241051164))) (node (node (node (lf 2617319431) (lf 9298023806540972556346) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 103364025614356) (lf 1417261) (lf 1417261)) (lf 778327) (lf 8658067569)) (node (node (lf 10035389081661512728588) (lf 1044916484390510612) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023577) (lf 1098999263142838308) (lf 66524816023577) (lf 66524816023577)) (lf 16712016041) (lf 3440961)) (node (node (lf 10805780617) (lf 1062972119954849848) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 14764703814) (lf 1581121) (lf 1581121)) (lf 140753663541484) (lf 83572547584016)) (node (node (lf 4362346525) (lf 101164197019656) (lf 4362346525) (lf 4362346525)) (lf 7718232147) (lf 17249018041) (lf 105563585773596))) (node (node (node (lf 9740061028098481635332) (lf 1004384089891045384) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839232173) (lf 8117450179329202356244) (lf 15839232173) (lf 15839232173)) (lf 1876069) (lf 3293443)) (node (node (lf 14161240211) (lf 134155384815652) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120665752) (lf 1098969576328790054) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1941613) (lf 3244363)) (node (node (lf 14698111123) (lf 120952655151174) (lf 14698111123) (lf 14698111123)) (node (lf 1613957) (lf 134154512400466) (lf 1613957) (lf 1613957)) (lf 9224480056519836713138) (lf 105562780467216)) (node (node (lf 30239724216359) (lf 9932275724) (lf 30239724216359) (lf 30239724216359)) (lf 7852417045) (lf 9298289549712696230074) (lf 138549740404776))) (node (node (node (lf 5033385995) (lf 1062972116733624328) (lf 5033385995) (lf 5033385995)) (node (lf 133602945163411) (lf 12616957988) (lf 133602945163411) (lf 133602945163411)) (lf 1099008067021611204) (lf 3473689)) (node (node (lf 5838675991) (lf 14966816828) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 1062942977796210730) (lf 68723839311931) (lf 68723839311931)) (lf 16980517101) (lf 3514795)) (node (node (lf 121508719730843) (lf 122610311200848) (lf 121508719730843) (lf 121508719730843)) (node (lf 14698537163) (lf 9002956965054864048184) (lf 14698537163) (lf 14698537163)) (lf 16712130803) (lf 94568200896536)) (node (node (lf 22542605918217) (lf 573452) (lf 22542605918217) (lf 22542605918217)) (lf 1761433) (lf 141304224719037) (lf 138550008840236))))) (node (node (node (node (node (lf 90117) (lf 9150449846254446313516) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 15570108428) (lf 31338833158153) (lf 31338833158153)) (lf 104576584825608357357961290) (lf 139104664527037)) (node (node (lf 13624369291) (lf 1564684) (lf 13624369291) (lf 13624369291)) (node (lf 133053390676114) (lf 14093533220) (lf 133053390676114) (lf 133053390676114)) (lf 16577798375) (lf 3490077)) (node (node (lf 14429659287) (lf 778310) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 107764488110136) (lf 68723839311917) (lf 68723839311917)) (lf 16980484269) (lf 3211625)) (node (node (lf 846764701413228692) (lf 1062964968028889170) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1053962173398212746) (lf 1062957271447289924) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577880247) (lf 105563317338136))) (node (node (node (lf 1409392645) (lf 138551351017536) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380184383498) (lf 1098993765584617484) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 8389369947) (lf 2105535)) (node (node (lf 13892722831) (lf 9932890132) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 945863679390810148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16712016103) (lf 3162411)) (node (node (lf 101715094462613) (lf 15839256684) (lf 101715094462613) (lf 101715094462613)) (node (lf 9298023808194401632412) (lf 129754989428796) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8855513644349823500462) (lf 3219847)) (node (node (lf 1269911) (lf 7748299118475156291592) (lf 1269911) (lf 1269911)) (lf 122059683872910) (lf 16712130793) (lf 9150359765465805717532))) (node (node (node (lf 11208302727) (lf 136353267253326) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 115458653700116) (lf 59927477723179) (lf 59927477723179)) (lf 843877) (lf 17249050873)) (node (node (lf 87970662170760) (lf 1826852) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107875993) (lf 107763280150566) (lf 101717107875993) (lf 101717107875993)) (lf 7181262891) (lf 3195205)) (node (node (lf 1946378251) (lf 122608700489796) (lf 1946378251) (lf 1946378251)) (node (lf 106115557171361) (lf 120959835799626) (lf 106115557171361) (lf 106115557171361)) (lf 7852679219) (lf 92368640737296)) (node (node (lf 10805813393) (lf 9127460872) (lf 10805813393) (lf 10805813393)) (lf 133605361344659) (lf 8389615675) (lf 94569274638376))) (node (node (node (lf 9731907717) (lf 12818907144) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 8560235087493820203028) (lf 131403384971431) (lf 131403384971431)) (lf 7852630117) (lf 3227913)) (node (node (lf 1946329107) (lf 12819185706) (lf 1946329107) (lf 1946329107)) (node (lf 103916399583387) (lf 111062083518506) (lf 103916399583387) (lf 103916399583387)) (lf 13429788193594314407980) (lf 3244369)) (node (node (lf 1286173) (lf 134155384815686) (lf 1286173) (lf 1286173)) (node (lf 1908933) (lf 134155988795496) (lf 1908933) (lf 1908933)) (lf 139104933028069) (lf 117657408552976)) (node (node (lf 127005338443943) (lf 294924) (lf 127005338443943) (lf 127005338443943)) (lf 1531287651155066900) (lf 114852675792889672658419804) (lf 9150449844055423057960)))) (node (node (node (node (lf 1106053) (lf 136350985551916) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440712) (lf 1044936275599491084) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 121510733439179) (lf 9445872513900345131196)) (node (node (lf 80999653353768227677749252) (lf 6375915532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424767508519) (lf 16375513124) (lf 65424767508519) (lf 65424767508519)) (lf 1108016365787996326) (lf 3490079)) (node (node (lf 14429642887) (lf 14966931530) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 115461069619256) (lf 106115557187741) (lf 106115557187741)) (lf 7584211047) (lf 3244397)) (node (node (lf 990895282651873428) (lf 1062972122370768988) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15906611397) (lf 8117513256112264724548) (lf 15906611397) (lf 15906611397)) (lf 9150697582724241866934) (lf 7084369463003828371480))) (node (node (node (lf 4630683653) (lf 1966192) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 945837291111481364) (lf 129205167038635) (lf 129205167038635)) (lf 16980353243) (lf 2023663)) (node (node (lf 13892706439) (lf 81370236370964) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 1098986069003108388) (lf 35737953558553) (lf 35737953558553)) (lf 16175145189) (lf 3457327)) (node (node (lf 12416393367) (lf 16375513183) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 13153992772) (lf 516155) (lf 516155)) (lf 62129722695761) (lf 3506557)) (node (node (lf 1237135) (lf 828737101985251336) (lf 1237135) (lf 1237135)) (lf 62127843434513) (lf 17249018101) (lf 119857237147676))) (node (node (node (lf 13745036271623) (lf 138553095848026) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 134150351650836) (lf 59926403915789) (lf 59926403915789)) (lf 1892581) (lf 17249018049)) (node (node (lf 5570207763) (lf 14965932068) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184537) (lf 120957419880486) (lf 136902151184537) (lf 136902151184537)) (lf 15906726059) (lf 3162439)) (node (node (lf 6107127819) (lf 1099000917779185732) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231151800) (lf 14093533264) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443662547) (lf 9150341744470226436112)) (node (node (lf 864779649611399312) (lf 129751499767816) (lf 864779649611399312) (lf 864779649611399312)) (lf 133055538421906) (lf 16980599003) (lf 9150359772062875484200))) (node (node (node (lf 10268844169) (lf 1004413776705437704) (lf 10268844169) (lf 10268844169)) (node (lf 1071961176664260774) (lf 11140382756) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7852564517) (lf 3244301)) (node (node (lf 86321931657349) (lf 105014769614890) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 129753781469226) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16175177963) (lf 3490135)) (node (node (lf 51131384569869) (lf 1004423676739420234) (lf 51131384569869) (lf 51131384569869)) (node (lf 15570862216) (lf 882806686732550200) (lf 15570862216) (lf 15570862216)) (lf 136355885498596) (lf 9298239956233342550032)) (node (node (lf 819750800968704134) (lf 11140382732) (lf 819750800968704134) (lf 819750800968704134)) (lf 12618104422856248672278) (lf 139105067245789) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 945863679390810124) (lf 128105521160329) (lf 128105521160329)) (lf 138003407855819) (lf 9445872510601273245884)) (node (node (lf 9887652997285959254020) (lf 115455096930316) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 101159767834660) (lf 101717107859607) (lf 101717107859607)) (lf 108807751488355205487820840) (lf 3227941)) (node (node (lf 13745439023113) (lf 1826896) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021021) (lf 134152767569976) (lf 139100906021021) (lf 139100906021021)) (lf 16175194343) (lf 3482023)) (node (node (lf 221207) (lf 666607512983797768) (lf 221207) (lf 221207)) (node (lf 15839494346) (lf 8707908145663846449220) (lf 15839494346) (lf 15839494346)) (lf 13872528070710259515496) (lf 92369446043676))) (node (node (node (lf 13221666949) (lf 9150449851752004452406) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 747678907372978196) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 138553297944732) (lf 1958079)) (node (node (lf 44531361898505) (lf 122605479264276) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279136281) (lf 134148203872292) (lf 66524279136281) (lf 66524279136281)) (lf 16712081641) (lf 3350935)) (node (node (lf 10268876937) (lf 1004410481391730744) (lf 10268876937) (lf 10268876937)) (node (lf 1564859) (lf 129755526299716) (lf 1564859) (lf 1564859)) (lf 1153054011731837160) (lf 3441023)) (node (node (lf 8191210140627507527822) (lf 6789149491433807593480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 184725470322704) (lf 16712114361) (lf 102265050841116))) (node (node (node (lf 79790579942186610048679940) (lf 74773166129160) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15839109290) (lf 9002839851673342902292) (lf 15839109290) (lf 15839109290)) (lf 1990887) (lf 3187075)) (node (node (lf 12013707411) (lf 127550328922148) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780440) (lf 8560118003799113007142) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16846250155) (lf 3342663)) (node (node (lf 12550643867) (lf 14965932102) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 16375513168) (lf 1613893) (lf 1613893)) (lf 16846315731) (lf 1179664)) (node (node (lf 1315106069458231300) (lf 9002893888271801679880) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 6241804309) (lf 16846250203) (lf 105564391079976))) (node (node (node (lf 1138699) (lf 990866691188293640) (lf 1138699) (lf 1138699)) (node (lf 1378164162030886930) (lf 828755793682972708) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 16443613413) (lf 3277077)) (node (node (lf 85771907383428) (lf 12819300408) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 8707746001783609655338) (lf 1548349) (lf 1548349)) (lf 139104396091621) (lf 3490139)) (node (node (lf 85837127663781805736230924) (lf 115461539381328) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486237360290619402) (lf 9002893914660080746552) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 8121147447) (lf 7084306412609045069848)) (node (node (lf 1035927981531652230) (lf 12348489740) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16577650839) (lf 139105067049149) (lf 105564659515436)))) (node (node (node (node (lf 872488965) (lf 1523770) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 1044946171204288524) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9224371956933029675162) (lf 2105595)) (node (node (lf 5301739535) (lf 129749620613132) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 1044936275599491108) (lf 135801968320663) (lf 135801968320663)) (lf 13282196226605860028456) (lf 3162407)) (node (node (lf 10330428896601853558792) (lf 14967079004) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905906333) (lf 12617121852) (lf 139100905906333) (lf 139100905906333)) (lf 16040943791) (lf 3449251)) (node (node (lf 1319063) (lf 882780298318807048) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 9003056058540317540434) (lf 44535523139655) (lf 44535523139655)) (lf 13872528070710125199416) (lf 94568469331996))) (node (node (node (lf 4764803079) (lf 113262583201856) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 107762072190996) (lf 33538124898341) (lf 33538124898341)) (lf 778319) (lf 8658067521)) (node (node (lf 87970662170760) (lf 1062930883168428052) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279021593) (lf 1062977062656868388) (lf 66524279021593) (lf 66524279021593)) (lf 9150666052579048063144) (lf 3506497)) (node (node (lf 12416458905) (lf 1004410481660166204) (lf 12416458905) (lf 12416458905)) (node (lf 11806208975238779568160) (lf 15570108486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 140753663541480) (lf 83572547584016)) (node (node (lf 2214797329) (lf 103363220307976) (lf 2214797329) (lf 2214797329)) (lf 63228026216531) (lf 16712016057) (lf 9150449837458353291292))) (node (node (node (lf 9731907719) (lf 105012487553032) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 8560172037099036901396) (lf 1433647) (lf 1433647)) (lf 7315726437) (lf 3318163)) (node (node (lf 14161436819) (lf 12819152934) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 101166478721066) (lf 1531963) (lf 1531963)) (lf 68727060930667) (lf 3293515)) (node (node (lf 12550627467) (lf 122610311200838) (lf 12550627467) (lf 12550627467)) (node (lf 1468229559387799623) (lf 127558113624156) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 2007157) (lf 7896134284241535614992)) (node (node (lf 10847144907794660253702) (lf 882786895388639244) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 7852499013) (lf 2072701) (lf 7084369471799921393704))) (node (node (node (lf 5033517067) (lf 1099000913752653832) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 13153894436) (lf 133603213598867) (lf 133603213598867)) (lf 7047274567) (lf 3490073)) (node (node (lf 5838921751) (lf 13154902084) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 101167015591986) (lf 33539064438813) (lf 33539064438813)) (lf 139104396091565) (lf 3162467)) (node (node (lf 103914654638229) (lf 129757338239056) (lf 103914654638229) (lf 103914654638229)) (node (lf 15772278987) (lf 9003056044246666379320) (lf 15772278987) (lf 15772278987)) (lf 16712130791) (lf 7084324427007554584600)) (node (node (lf 57727112241189) (lf 13556596748) (lf 57727112241189) (lf 57727112241189)) (lf 2039961) (lf 141304224653533) (lf 100067101294636))))) (node (node (node (node (node (lf 90119) (lf 8855401020266358947884) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 15838576652) (lf 57728185999397) (lf 57728185999397)) (lf 104575551798932480008470554) (lf 139104664395965)) (node (node (lf 13624500363) (lf 778252) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322962) (lf 14764703780) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15638257831) (lf 3408159)) (node (node (lf 12282159251) (lf 1826886) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 12348604472) (lf 68723839311901) (lf 68723839311901)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 990879889489084564) (lf 1062972121699680338) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14832722117) (lf 990899676335702084) (lf 14832722117) (lf 14832722117)) (lf 16577781975) (lf 1245208))) (node (node (node (lf 2483134469) (lf 1687630) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 9932406804) (lf 102816082665643) (lf 102816082665643)) (lf 6241869853) (lf 2056439)) (node (node (lf 11745222795) (lf 14966489108) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 990899676335603748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136904835915945) (lf 3309867)) (node (node (lf 10268893333) (lf 15838576735) (lf 10268893333) (lf 10268893333)) (node (lf 1135011022429847708) (lf 134153036005436) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 1974385) (lf 3391869)) (node (node (lf 1269903) (lf 9002677715489687502856) (lf 1269903) (lf 1269903)) (lf 1071978770998050958) (lf 136905775456441) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 138552290541646) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 120956211920916) (lf 59926403964941) (lf 59926403964941)) (lf 876645) (lf 17249050865)) (node (node (lf 10738606216) (lf 122608700391460) (lf 10738606216) (lf 10738606216)) (node (lf 136901614297257) (lf 11140644902) (lf 136901614297257) (lf 136901614297257)) (lf 16040960235) (lf 3227973)) (node (node (lf 3959660571) (lf 1004418178778546244) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728441) (lf 127556905664586) (lf 141300197728441) (lf 141300197728441)) (lf 7718199347) (lf 6715371526736136437776)) (node (node (lf 12953329821) (lf 115457848393736) (lf 12953329821) (lf 12953329821)) (lf 133055538446547) (lf 8255135803) (lf 7084324435803647606824))) (node (node (node (lf 92919001325701) (lf 14966390792) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971407) (lf 9002956945263654748180) (lf 131403384971407) (lf 131403384971407)) (lf 7315693637) (lf 3293449)) (node (node (lf 1946361877) (lf 14966669354) (lf 1946361877) (lf 1946361877)) (node (lf 138001394393259) (lf 11409162282) (lf 138001394393259) (lf 138001394393259)) (lf 13429788191944845590572) (lf 3424597)) (node (node (lf 33537050976269) (lf 111063492853834) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613961) (lf 134156257230956) (lf 1613961) (lf 1613961)) (lf 1135043461982863588) (lf 119856431841296)) (node (node (lf 100616656707719) (lf 101158828146700) (lf 100616656707719) (lf 100616656707719)) (lf 1761367) (lf 114852675792889672658288700) (lf 9298023796645367906344)))) (node (node (node (node (lf 1138821) (lf 138550008840236) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 103359462211596) (lf 101716168335497) (lf 101716168335497)) (lf 138003542139091) (lf 9445872513900345000124)) (node (node (lf 9887580933094851559428) (lf 14965850124) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407757334) (lf 828760191729549348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1908841) (lf 3522847)) (node (node (lf 14429905047) (lf 655423) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 120958627840056) (lf 139101174472891) (lf 139101174472891)) (lf 7584211023) (lf 3342701)) (node (node (lf 990895282853224596) (lf 1098999263142838335) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 129757137682628) (lf 8560235113882099269700) (lf 129757137682628) (lf 129757137682628)) (lf 2039929) (lf 9150404799263056248856))) (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 990873288056274964) (lf 102816082649227) (lf 102816082649227)) (lf 14832853149) (lf 2023647)) (node (node (lf 13892968591) (lf 122605479182356) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 129749620408356) (lf 66524816023607) (lf 66524816023607)) (lf 132506789388457) (lf 3162419)) (node (node (lf 88520954912905) (lf 1004410480989077554) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 115461874925636) (lf 516151) (lf 516151)) (lf 13577380161132323242064) (lf 3359103)) (node (node (lf 1826967) (lf 882780298319003656) (lf 1826967) (lf 1826967)) (lf 184725470322766) (lf 141303956283577) (lf 1277980))) (node (node (node (lf 22541129293831) (lf 136355548954736) (lf 22541129293831) (lf 22541129293831)) (node (lf 59927477723149) (lf 6936804515414115024916) (lf 59927477723149) (lf 59927477723149)) (lf 1925349) (lf 17248952513)) (node (node (lf 5570453523) (lf 122609640030244) (lf 5570453523) (lf 5570453523)) (node (lf 136901614182553) (lf 127554489745446) (lf 136901614182553) (lf 136901614182553)) (lf 16040943819) (lf 3211591)) (node (node (lf 6107389979) (lf 111057050353734) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 14764703824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16443662515) (lf 94567664025616)) (node (node (lf 1315075283132653572) (lf 134149546344456) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 1089990970954113170) (lf 16980598971) (lf 95668786282536))) (node (node (node (lf 11342585993) (lf 122604673957896) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664260750) (lf 828753594659684388) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 6778560549) (lf 3293453)) (node (node (lf 702645114753925252) (lf 1062942977796333610) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 134151828045866) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132507057873069) (lf 3391835)) (node (node (lf 85837127663781805736280084) (lf 1044946171204460618) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 7453367412465659838520) (lf 1663051) (lf 1663051)) (lf 138554908754148) (lf 6346436649659320827928)) (node (node (lf 1035927981531660455) (lf 828753594659684364) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 12618104422856248573974) (lf 139105067245757) (lf 95669054717996)))) (node (node (node (node (lf 1204363) (lf 1490998) (lf 1204363) (lf 1204363)) (node (lf 101166412513416) (lf 1062957271447273484) (lf 101166412513416) (lf 101166412513416)) (lf 120410684874907) (lf 1056887)) (node (node (lf 9887652997286160605188) (lf 122609640030220) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802102669479) (lf 909828284765110308) (lf 135802102669479) (lf 135802102669479)) (lf 13282160193960349040680) (lf 3260709)) (node (node (lf 31337759285257) (lf 14094426194) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557073053) (lf 107764756545596) (lf 106115557073053) (lf 106115557073053)) (lf 16175194319) (lf 3277173)) (node (node (lf 188431) (lf 74769206706184) (lf 188431) (lf 188431)) (node (lf 129757137682628) (lf 9003056050843736145988) (lf 129757137682628) (lf 129757137682628)) (lf 13872528070710259515448) (lf 7084306414808068325404))) (node (node (node (lf 107762072748165) (lf 105565599039546) (lf 107762072748165) (lf 107762072748165)) (node (lf 1053944578930204810) (lf 93468420816916) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1826911) (lf 9445859000902036996286)) (node (node (lf 44531361882121) (lf 1004418175557320724) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953443865) (lf 990907372917112868) (lf 35737953443865) (lf 35737953443865)) (lf 136905372803241) (lf 3375425)) (node (node (lf 12416393365) (lf 1004418177973239864) (lf 12416393365) (lf 12416393365)) (node (lf 1564855) (lf 134153572876356) (lf 1564855) (lf 1564855)) (lf 1153054011731837160) (lf 3506559)) (node (node (lf 2214830105) (lf 8560036922513145774088) (lf 2214830105) (lf 2214830105)) (lf 1728595) (lf 17249018089) (lf 9150422815860589019164))) (node (node (node (lf 9739988966106397196292) (lf 122604673400840) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129754989961386) (lf 846758099175309332) (lf 129754989961386) (lf 129754989961386)) (lf 1990891) (lf 3195139)) (node (node (lf 14161191059) (lf 129749620613156) (lf 14161191059) (lf 14161191059)) (node (lf 1116994424628641944) (lf 9002839861568947552294) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 15772246187) (lf 3162443)) (node (node (lf 14698127515) (lf 115455096930374) (lf 14698127515) (lf 14698127515)) (node (lf 178127595151364) (lf 120960372670546) (lf 178127595151364) (lf 178127595151364)) (lf 16846315699) (lf 138548129792016)) (node (node (lf 1315106069726666756) (lf 9002956938666584981512) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 7852417093) (lf 16846250171) (lf 1376296))) (node (node (node (lf 2885787659) (lf 1004423672310235144) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 93463857414180) (lf 102816619585683) (lf 102816619585683)) (lf 15906676933) (lf 3293461)) (node (node (lf 85772108734596) (lf 14966784056) (lf 85772108734596) (lf 85772108734596)) (node (lf 35738222026797) (lf 1044928579018211370) (lf 35738222026797) (lf 35738222026797)) (lf 16175177957) (lf 3539291)) (node (node (lf 103914386186389) (lf 122609640030288) (lf 103914386186389) (lf 103914386186389)) (node (lf 1486246156383641610) (lf 990893079265935416) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 7986798679) (lf 92369177608216)) (node (node (lf 1384489) (lf 12616957964) (lf 1384489) (lf 1384489)) (lf 1108007568553951382) (lf 141304224719085) (lf 1409068)))) (node (node (node (node (lf 1409359877) (lf 138550948364346) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237576) (lf 120952453726220) (lf 127555698237576) (lf 127555698237576)) (lf 9224371956933029609626) (lf 2105591)) (node (node (lf 9731956875) (lf 129757338238988) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 103359462211620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136905372803303) (lf 3309863)) (node (node (lf 10330428900450345598984) (lf 15570821224) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864795044787617948) (lf 115461338054716) (lf 864795044787617948) (lf 864795044787617948)) (lf 16040911055) (lf 3506553)) (node (node (lf 1319055) (lf 666607514057605128) (lf 1319055) (lf 1319055)) (lf 100949364644900102929465358) (lf 136905775554793) (lf 6862963500321660567580))) (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 9932685332) (lf 24741897609229) (lf 24741897609229)) (lf 1827035) (lf 8658034801)) (node (node (lf 87970662170760) (lf 1062972117538930708) (lf 87970662170760) (lf 87970662170760)) (node (lf 106115288719529) (lf 93469628776486) (lf 106115288719529) (lf 106115288719529)) (lf 1925227) (lf 3522881)) (node (node (lf 12416393353) (lf 1004418178241675324) (lf 12416393353) (lf 12416393353)) (node (lf 96718788228421268288241696) (lf 15838576710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140753663525096) (lf 85771570872336)) (node (node (lf 4362346521) (lf 107761266884616) (lf 4362346521) (lf 4362346521)) (lf 133605361377491) (lf 9445854497302812360888) (lf 9298023790048298139676))) (node (node (node (lf 92919001325703) (lf 74773166325768) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567594852366) (lf 9002893894868871446548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7852597349) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 1004410480183771174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 103365502009386) (lf 33539064487979) (lf 33539064487979)) (lf 68727060930605) (lf 3457359)) (node (node (lf 14698111115) (lf 127550328922182) (lf 14698111115) (lf 14698111115)) (node (lf 1468220762757849094) (lf 129757136912476) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 8389599349) (lf 8043708236831480463376)) (node (node (lf 10847144912192706764806) (lf 81369229328396) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 6241689621) (lf 68727329366109) (lf 100066832859176))) (node (node (node (lf 11476787339) (lf 6375637004) (lf 11476787339) (lf 11476787339)) (node (lf 102266796662930) (lf 573476) (lf 102266796662930) (lf 102266796662930)) (lf 7047274535) (lf 3391773)) (node (node (lf 10268893331) (lf 13154115652) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 107764085456946) (lf 68723570860077) (lf 68723570860077)) (lf 16175177901) (lf 3309923)) (node (node (lf 121506840682645) (lf 134155384815696) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893197963) (lf 882808886426894396) (lf 13893197963) (lf 13893197963)) (lf 16712130775) (lf 94568200896536)) (node (node (lf 31338833174537) (lf 655372) (lf 31338833174537) (lf 31338833174537)) (lf 16644751512) (lf 141304224653501) (lf 7084387488397454164012))))) (node (node (node (node (node (lf 155659) (lf 8855419034664868462636) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 16375513100) (lf 57727112224777) (lf 57727112224777)) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 909820593553129611) (lf 1826828) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 15570108452) (lf 1499191) (lf 1499191)) (lf 16040911015) (lf 3440927)) (node (node (lf 14429642899) (lf 13557555274) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 111063023042616) (lf 68723570745373) (lf 68723570745373)) (lf 1957999) (lf 3342697)) (node (node (lf 8117414157133615939732) (lf 1099000918718709842) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906463941) (lf 1044942872669454404) (lf 15906463941) (lf 15906463941)) (lf 16577781943) (lf 131951596797976))) (node (node (node (lf 4630618117) (lf 1753174) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664843) (lf 882786895388770324) (lf 96218878664843) (lf 96218878664843)) (lf 68725718605853) (lf 2056431)) (node (node (lf 13892706443) (lf 1004403881905946644) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1044942872669356068) (lf 1515577) (lf 1515577)) (lf 15638257833) (lf 3359023)) (node (node (lf 101715094462601) (lf 15839518828) (lf 101715094462601) (lf 101715094462601)) (node (lf 1135012671898615964) (lf 13153910852) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 62129856946257) (lf 3416479)) (node (node (lf 1564827) (lf 747672307484622856) (lf 1564827) (lf 1564827)) (lf 130856783569038) (lf 16712130745) (lf 102265050841116))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 127553281785876) (lf 33538124849165) (lf 33538124849165)) (lf 876647) (lf 17249050817)) (node (node (lf 1204243) (lf 6375915556) (lf 1204243) (lf 1204243)) (node (lf 106115288604825) (lf 111061815083046) (lf 106115288604825) (lf 106115288604825)) (lf 16846266603) (lf 3293509)) (node (node (lf 6107144219) (lf 1004423676336767044) (lf 6107144219) (lf 6107144219)) (node (lf 141300197695649) (lf 129755928952906) (lf 141300197695649) (lf 141300197695649)) (lf 16577896691) (lf 7084306408210998558736)) (node (node (lf 12953329817) (lf 120955406614536) (lf 12953329817) (lf 12953329817)) (lf 119861130453138) (lf 16980599027) (lf 94569274638376))) (node (node (node (lf 10268778629) (lf 1004410478170505224) (lf 10268778629) (lf 10268778629)) (node (lf 131403384938639) (lf 9003001981259928535060) (lf 131403384938639) (lf 131403384938639)) (lf 7315693605) (lf 3326217)) (node (node (lf 10182728842672787832836) (lf 1004410480452206634) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393243) (lf 120957688315946) (lf 138001394393243) (lf 138001394393243)) (lf 13429788193594314358828) (lf 3424599)) (node (node (lf 51129237020685) (lf 122609103142986) (lf 51129237020685) (lf 51129237020685)) (node (lf 15637979273) (lf 7231952437086679138354) (lf 15637979273) (lf 15637979273)) (lf 1135043461982863588) (lf 136349106503696)) (node (node (lf 127005875314855) (lf 107756703219724) (lf 127005875314855) (lf 127005875314855)) (lf 12618104422856248672326) (lf 114852675792889672121417788) (lf 113260972589096)))) (node (node (node (node (lf 1204357) (lf 1425454) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 990895278289027084) (lf 128105521160359) (lf 128105521160359)) (lf 121510733439131) (lf 9445872513899808129212)) (node (node (lf 9887652990688889487364) (lf 111057050353676) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 846777889042399268) (lf 101717107957927) (lf 101717107957927)) (lf 66528037642281) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 1564752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399599773) (lf 127555697705016) (lf 103916399599773) (lf 103916399599773)) (lf 7584210991) (lf 3285391)) (node (node (lf 270363) (lf 1099000919389798492) (lf 270363) (lf 270363)) (node (lf 14765605060) (lf 9002956971651933814852) (lf 14765605060) (lf 14765605060)) (lf 70926621122665) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 2064508) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 1098959680723779604) (lf 837765199746654346) (lf 837765199746654346)) (lf 139103053766813) (lf 2023615)) (node (node (lf 7600842263877932630150) (lf 1004413777510744084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772715033) (lf 120952453726244) (lf 31339772715033) (lf 31339772715033)) (lf 16712016101) (lf 3309875)) (node (node (lf 10805780629) (lf 1062972119552196658) (lf 10805780629) (lf 10805780629)) (node (lf 516143) (lf 120959433146436) (lf 516143) (lf 516143)) (lf 132507192107241) (lf 3383707)) (node (node (lf 1564815) (lf 1044909887320260616) (lf 1564815) (lf 1564815)) (lf 184723389923344) (lf 16712114409) (lf 138548935098396))) (node (node (node (lf 13745036271621) (lf 138554572243056) (lf 13745036271621) (lf 13745036271621)) (node (lf 130304812884139) (lf 7231952420594004721684) (lf 130304812884139) (lf 130304812884139)) (lf 1990885) (lf 1157563659344281792)) (node (node (lf 10134659219) (lf 120952655151140) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495894168) (lf 134151559610406) (lf 864792845495894168) (lf 864792845495894168)) (lf 16040943787) (lf 3227975)) (node (node (lf 10537361555) (lf 122609103093830) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 15570108496) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577880275) (lf 94567664025616)) (node (node (lf 1315106069726691365) (lf 8560117987306438590472) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 6241804357) (lf 16846315739) (lf 100066832859176))) (node (node (node (lf 11342651529) (lf 945830694914506760) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664227982) (lf 1044926379994693668) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15906709733) (lf 3326221)) (node (node (lf 85772108734610) (lf 1062972119015325738) (lf 85772108734610) (lf 85772108734610)) (node (lf 9224227824150619963546) (lf 7231952432688632627242) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980484331) (lf 3440987)) (node (node (lf 85837127663781805736280076) (lf 1062960569982378058) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829174300683) (lf 882806687403638840) (lf 58829174300683) (lf 58829174300683)) (lf 138555110105316) (lf 92369177608216)) (node (node (lf 1035923583082487942) (lf 1044926379994693644) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16577650899) (lf 139105067180253) (lf 100067101294636)))) (node (node (node (node (lf 80273610948740) (lf 136351656640566) (lf 80273610948740) (lf 80273610948740)) (node (lf 127555698237606) (lf 1098986069003108364) (lf 127555698237606) (lf 127555698237606)) (lf 9224371956933029675210) (lf 974959)) (node (node (lf 1140973579) (lf 122610311200780) (lf 1140973579) (lf 1140973579)) (node (lf 100617327796375) (lf 101160438923300) (lf 100617327796375) (lf 100617327796375)) (lf 13282196222757368004648) (lf 3309861)) (node (node (lf 10330320810210796666888) (lf 14966997074) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139101174472877) (lf 12617039932) (lf 139101174472877) (lf 139101174472877)) (lf 16175194287) (lf 3252619)) (node (node (lf 86441664369572614215221262) (lf 9126903816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15839494340) (lf 9003002015344788996178) (lf 15839494340) (lf 15839494340)) (lf 13872496543863466164280) (lf 92369446043676))) (node (node (node (lf 1105927) (lf 9150449853951027707962) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422538) (lf 101165002326036) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 778331) (lf 8658067577)) (node (node (lf 10035172900632860393480) (lf 1004423673115541524) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023593) (lf 1098993765584617508) (lf 66524816023593) (lf 66524816023593)) (lf 16175145129) (lf 3408193)) (node (node (lf 101715631349897) (lf 1004423675531460664) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564847) (lf 655430) (lf 1564847) (lf 1564847)) (lf 132507124990184) (lf 3539327)) (node (node (lf 2214830097) (lf 93467615510536) (lf 2214830097) (lf 2214830097)) (lf 6107619411) (lf 141303956185273) (lf 9297996768450533867548))) (node (node (node (lf 9740061023700435124228) (lf 666607518017028104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 7748515297854340235284) (lf 129754989961386) (lf 129754989961386)) (lf 133056612319460) (lf 3219847)) (node (node (lf 14161207443) (lf 129757338239012) (lf 14161207443) (lf 14161207443)) (node (lf 9150449853405433495704) (lf 882796791798988838) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 9224444023324234301610) (lf 3195211)) (node (node (lf 12550627475) (lf 122609640030278) (lf 12550627475) (lf 12550627475)) (node (lf 1876165) (lf 127557442535506) (lf 1876165) (lf 1876165)) (lf 16309182643) (lf 100065222246416)) (node (node (lf 1368103) (lf 81366276538380) (lf 1368103) (lf 1368103)) (lf 5570600981) (lf 16846119099) (lf 131952670539816))) (node (node (node (lf 5033271307) (lf 1062924286098661384) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 12348489764) (lf 133603213631667) (lf 133603213631667)) (lf 16443547845) (lf 3424537)) (node (node (lf 3691192343) (lf 12819333180) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 8560199070791429079082) (lf 35738222026781) (lf 35738222026781)) (lf 132507057823917) (lf 3318163)) (node (node (lf 121506572230805) (lf 120959097602128) (lf 121506572230805) (lf 121506572230805)) (node (lf 1486246157188947978) (lf 1098979471933440056) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 7986667575) (lf 9150341748868272947224)) (node (node (lf 31338833174565) (lf 13153894412) (lf 31338833174565) (lf 31338833174565)) (lf 2040023) (lf 141304224719069) (lf 131952938975276)))) (node (node (node (node (lf 2483101701) (lf 1572928) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 127550328799244) (lf 1400875) (lf 1400875)) (lf 9224371956382669815962) (lf 2105583)) (node (node (lf 9731956871) (lf 134155384815628) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 990895278289027108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175145191) (lf 3457321)) (node (node (lf 10330428900450345582600) (lf 15570108511) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1135012671898730668) (lf 120958896275516) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16040911023) (lf 3539321)) (node (node (lf 1564833) (lf 81372987424776) (lf 1564833) (lf 1564833)) (lf 131405532717199) (lf 16712130805) (lf 8043555121041219354652))) (node (node (node (lf 9597689991) (lf 8855401038958056620110) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 111060607123476) (lf 59926403964965) (lf 59926403964965)) (lf 1827031) (lf 8658034753)) (node (node (lf 9731948680) (lf 1099000914557960212) (lf 9731948680) (lf 9731948680)) (node (lf 106115288719513) (lf 101166210285606) (lf 106115288719513) (lf 106115288719513)) (lf 7315742795) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 122608700407876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705601568) (lf 16375513158) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1990771) (lf 85771570872336)) (node (node (lf 4362346513) (lf 9127378952) (lf 4362346513) (lf 4362346513)) (lf 120410953375891) (lf 8389615723) (lf 113260167282716))) (node (node (node (lf 10268778631) (lf 122604673597448) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 990873288056635412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7047258181) (lf 3178761)) (node (node (lf 1220629) (lf 1062972118746890278) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 107763548586026) (lf 67624059232307) (lf 67624059232307)) (lf 13429788193594314408036) (lf 3178833)) (node (node (lf 14698373275) (lf 129749620613190) (lf 14698373275) (lf 14698373275)) (node (lf 1468229558850871302) (lf 134155183489116) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 13724936103172250681444) (lf 113259361976336)) (node (node (lf 100617059377319) (lf 945837291111350284) (lf 100617059377319) (lf 100617059377319)) (lf 7852498965) (lf 68727329366077) (lf 9150404808059149271080))) (node (node (node (lf 13624270987) (lf 14965571596) (lf 13624270987) (lf 13624270987)) (node (lf 133053390700723) (lf 13556596772) (lf 133053390700723) (lf 133053390700723)) (lf 6912794663) (lf 3440925)) (node (node (lf 10268893319) (lf 14966882372) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 11946033202) (lf 68723570860061) (lf 68723570860061)) (lf 16980484325) (lf 3342691)) (node (node (lf 121508719763613) (lf 1004423677276291154) (lf 121508719763613) (lf 121508719763613)) (node (lf 15772377291) (lf 990895278289190972) (lf 15772377291) (lf 15772377291)) (lf 16712130743) (lf 9150359763266782461976)) (node (node (lf 57728185999399) (lf 14093533196) (lf 57728185999399) (lf 57728185999399)) (lf 1794139) (lf 141304224522429) (lf 9150422824656682041388))))))
set_option maxRecDepth 524288 in
private def p23392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10dc20146878d7e1a1a35ec6bf0d791ac635f86b08d431afc35041978df2065a341c6f90d051ace37c86f28cf71be433d40098d66002234cc6b30d3119be359866e8ccf1acc33346598dee1962336c6f70cd91b7638986dc8d571c4c355469f8e261a7a372c71b0dc91b9e38d86e68e2b1c9c39246ed8e4e1bb237dc72f0df51c3e38787148dc71c5c37146d98e2e1b62335c7170cd51b8639186e088931c8422446518e42194230cc7370c311cb639886188dff1cd430c46fd8e66186237dc72d0c31112637d84488d1b1bfc224468b8dfa11220cbc68b032d1a2634481968d0f1a340cb465d8d0e065a004c65d0011196632c80088cab195400446518ca20022203c437080d0f9e21c83e687d710e41f543e988720fa21f6c43907d92e5e1998b9698870cc46214c478666311a63ac1c91849305e2ab8c1697bf119c5ef40f5866e03d25dac42f176909ae19b826a882f10f420b43a388820e8a1d0c44107410e9e22083a6853f0cd414f42a3866a0a8a152c33505490bc619982f085d70ccc17542e986660ba25d5c07d17550fd621f83f4853b0cd414e42a1866a0a825d8c33317610d2e198834a869b0cc41a6434986620d2220fc43d083d106e21e841a883310f420c441d887a1072611c1c518452f5e19a8bd698e7145c29d4c71818601140f746778e3619da136c1eb03e2121c13646858d0a065a637c175036531b622985668dd71be43754c6b8a2e14d2634c1530305319e0e2834e98cb071c1a742678c6a099c0d94c638152029400b4c61948a2c7c0b28a0098bf0cdc05080f497170f645c54b8d87c20f645c64c45829a17141db8406972f173417547db988a2a8c51383d315491e2e289851108ad1dce19a810105391c6638d87188ee31e2c3ed8773055a1dc23edc2b905661f6a3c5c2bb05620adc3c54b91890a12ea3ffc043005e01c23efc0c50d811eee5338b9107ae2e5a3dac61d0c4a18223c6c5570ffd1dde3c687768f471f7c3dd87b505ea1e8a62ec151030520de45f898707ae252a419cb3514960f5c5ac47ff81b60f22202c147076e10123f1c4d508ad1f7e41b880305ee1ffa176c33305d91e460cc81a3027d1e363c682b505561f7a3c6c7e3055e20ca3bbc78d0eee0aa43c84c5b989a07040d1818698b303541e54c57802601c262ac43f07f9314e02181f098a310f421f83c4989f12242438634989b070409f483785f60c0441b4c4b849a278a624c0d50791311e2e682ec988b311451583cf145931161ee83d715692ffe3228bfe9887191c1a646658dee1992620c48503d930fe04c825e85df0ccc1774c3d866617341774c3b82a6062261cc4d5010a08d261bc1c3018109be19b826e986b0cc40e283489867117c24b4c2f84d6208628f851b08ad088e03a8222902f26e405a89f28f131e2441088130572205a410c2ab056620823c4c7890f020ab43c1465b8986196c6174c31866615242a682ea985f01ec11146c78dee1b1a33ac6f70ce930b623986030acd30ae30285688bb3114422985d8985311bc2428c08984f191c307425d8a1e0cbc04c825c984b02840604c2386323086323834e983f18ec19e4c1d83920d3a60dc46506a91ab603a8be28b6f302432186348b4b16942db8634818b1c8435640bf818a067405f4c1994f607e45614c1781b60f3260ac02106aa0154609c6610d8530460108354981f005c5db82790541303635a86a78e5e1a9a605c19f035e02f2518ca2503f228c233ec7270cf930262e485c708ad301e5408ac903f2270a1a8c3310c960b041a84c0586620d42601c4710b6212ea1d4c441015a0ea2600c3330baa2ffe288863497fb10f419985d70c692fee2ab80db050102ee05081c901752fe62a38457031b15ec2b5418b831606640c64bf788c2074a5fac47f007a0d825f9c1d117e3015c5f7c6910cc31c8c3304bed8a2e14e25f5c6450c112fa6385869297cf081c0e94be5840e07425f1c01b016a023a5f0c4490e121c8437d4bdf804a092c0ea4bdd8a5612fc2704bdb85c606ca5ecc6c50e171c5c3854bd78b12043415046d58daa1c843604bd5804e08f45e9c46d03a104b6096812103652f46298852f0c692f3e23581d48ce71a543878672979b16742d486349797059c04a4bc98cf61be438e4bc78a2a14e207ac51704dd03be07a800f01dd2f162d185b50c6914f6242820f09cf0a4c271c04703e11116273844509c514de29b861f0a792f0e22b85230a9218d25e0c44709292efe06880cf0365184e19b826c875314841d446118c22186c30943a588820e925dec69d0da31bdc36846cb8e421b52329c6530d951c0e36587210e011a8e39086a28db71a9436b46cd88f60d7a32bc6570e051a9632b86cc8cb70dd432d86a484d30cdc134465b8cb61b6a34dc7210d352eee23e84969773035407946718e2619c2085c1070216005a5dbc109020a005a07ec0ff01fa005a1a7c331069d2ed62e5815508352ece29c846f0a752ec618581c5069d0cfe194833e8adf034c14045698ade113c2b44baf93e2092c5754bad93c62a241228a70975709841174ba98496281a5d3c0d30a9a0a025d2c19b034606225d1c19d034a06225d0c28f05a52e7e311861b02a60bb24ebc6230c42267602280470365264e5cf89930036007c4eb4993973e26740128992973f0074011802913292e76121824914e1) (q (ReplayFast.packedGroup 6 0x1a5c365866d1102021c00b88e300ea35a4474895112ca22c426180d506ee25cc1ba48e980ea24046d88906910336d41c58d5f1b5e236c19983371af6093c11b8073012624640b588f690c3357c6d788c110b61184199833710c6081c6c181d10d2e19b46c6808f10c201cc6d348619abe36bc460885b08c22204474886111d600ec10380b517e536d66af8daf1182216c23081d51b5e230442d84610d2e1b1c1aa88fa9b67352c4314db189860e6c1ba4d5f9abe23026d7c8c1004a220a6d6c39b06bd216e42d891c9b5711ec24a46db8db60dd26afc8db047235ec471823d1105216e1b188fb11b60cd419b8c4103ea084442d8d5f1181216e016802110b535ce23886051ae5014e08880529b5309641288da7899608da6d2cd5903a11a2e368868a9b47082401086c90d86199c32b8059056630ca6bdc333066a0cdc1188d7b045d36863328d9a8dbb1b743744bc9979204626cfc4730c0215926cec40b078935366a687ce9aa700b46a981d29b3700ec02c4d998b2220b26cbc4550acd36562a58c489b27002c00980f09b23180c2b644939996124a6a9c6910cae354a6c7c03b022a01626c6c075011d362e26a8085046d362600f8bf69b0f332c24a4d8589821122666c461040a33324bbc4c306e925ce1cd8977080225ca458c97702ce22c26c1c0b5121d36062308ccd999a2fda6bfcbef00b135f65f781d09af7114400881f29af31a3c34b86930d9619b43858375011e0eac270470f88da00b4387469580ee1a526bbc47b06b535d629584e08e1f35640ea46958d2e19b4049455f8d2a1c3c2af4d738b5e35c62a58564850b0ccc19a80db0aae0a120e6c1cd1aca023a6b7c333066e33026b6c54d04fd35ae17b881c9ad301d40494d6785ba13041114d658cd61a4a6b1c5b305a5358630185689abf11b46aecd5903a5356e2a58c949ab31a5c6abc6c706a9355630085688f53152c300856c8f4f1ea43d382f90f5d0d8623d803b06c1354e23d8c329aa303540784d4f8a9631626a6cd4d05520abc3c14d4d8ede0aac3e94d4b866a0cdc6a4c04303d5351e0ce81a5030535161e083f48aab193465645518aaa15426a1c19d0749350603f83909a7f070c0c44d3d838e0d2269dc01f040611ac69cc05917de074a69bc15f0bae106a04fc09d013e005a69ac587054934ce18a834e93af187c4eb826e851b15dc07d828c9a5b0b246964d3181f215c41f5468d8d321a32697c203150d34b63258c049a572a241028b609a5326e4587820714ed349e501824b150d34964f9824b14ed348e08683f49a43053c0c14d1f81b2035c0d94d1d831230ec0a882349a370ccc0a981b29a3305541bf841c9a2f186c2e885d51766115a421c84d0ece0eac4214d158a4202b41d34d13847a2302645c151014e322a688ca7913ea08f456e4d0f82f62efa686c4cb0465336e1898cda9a17054c62346fb8a9a15aa344c1bf04ba190435386b5068114b637d852c81731a2405c4d0988e6159a683c03903b934062908d009a0b134c11a4d03853a160c14146b181a609f230cc6b10c313406056826e99ff0ea461c8c7899fb0e040ae841c99f7004c0764cf58c3a187c67a465d8cee197267cc13501dd33de0d2841c99e7077c13582690c5633ca67ac1df04de33ce0d582a298f302b463c4cf1811e19bc3644cef8cae1b0a379c4fd0de533561998cd499db00bc020801699d704c4017804100e13256238856a8cfb172c64a416f8cfa05ba674c44d08aa15aa673c13d05b133962e4823499c70edc2014ce196a209245404cdf96362a0412389fc983b193460e4cdd829e054400b4c2183923082388c15503111a2633886888a5b1c442964cdb82a630f266cc61d0c4a183a386c66f0e19335e2c0863499ab174417685518aa218d2669c1c519a319341a74ccf838a30ea666c4971997195c3484cc98ca21a3c0ea4cc7860a18ec19f4cc58c8e3192661c62705dd33062658230997f18ec2f34cbd8c9a14ea2f3c33f0bce32ee38a86b6997303ac0748016990719146414cb784d209bc28d8234993710fc64d4cb58d321b22659c1ab027d047633d811c99632edc1514caf8bae107a656c1c7058e3012655c4fd0a6d32a608082a0994f17440ab827b05e1329625b8536994701b405f4ca1814230da64fc1010545327602181ee9937162431a4c99890a07ba64bc1550839109e0d280bc8813051c21385c1081132561bc841c9927119c1258bdf19232fa42724c8f814632360e480c099170df40434c8986f20e8a643c15f0bae1072642c1b90c820cfa641c4f9178d320603580be98ff172c20e4c7d8ca21b0233dc67b0d75101e0a385c1076e101a63dc5170c2531e6290861298ef17042034c4b84022a1a622c0f9023130fe0e28c04808300fc02081b2985f11bc25d4c1f838e3012607c1970dfd2ffe28a83a6979f00440384bcb88de2e423bbc5150a651dc653d846915151cde1ea8a3a8e6b145c135473381b6155c14147318a2e1bca397c00b002603ca133c33704cd1c9e19a8c0e8e4b0cdc6174405886e1012391c02317951c8621b8c448e3717245ff465b80f6196a38bc24918951c4e1978c3e8df31dc43bb46f78652307a356c2450d591bce32685388d7f00a45e7434186520d02146c32d0519097e197825e867b0ca419e433b86520cea204c43708110e7621d839c8807) (ReplayFast.packedGroup 6 0x1bc43d436f88c200ec5f3868f0ca61944224836f1b8d1abe6ab86ae8cd7045433588c507c22362335c66b1bca2332335c11507ae23121bbc48d06d504561b280df120a06c40d08441091a04541c2899306ee37941c5866b017a1d6c43a887f1192235c3b088ca8eb7037c4c9885f10aa21ac43d887910da11841258d751af10dde1c286310c4212343ad885f10aa0e2c299887904960dda3adc0df13260e140d881a110ea21fc46488cd017a1d6c465487588c2081c43a8d9b0cc21a445f34875840e199e230890b0222074c348865717c2125a08ac96b12fe21d41e988cd10e225d42308207003e00ec33380590222045448b89348ccf197c33386530e0e371c458839b130a0e1c4b4487592fe234443a897908c2081c00f89270cce1c1c4588896924f21d401d8937124e01624bfcd89131e0f644bf4d8987be0f4c4c3496b887e10f42208de5078e314400a8455070625ac1ef88d910f625c46c4897c92d7234443a897912d63626103839b1b12363e6e3898b8da21a5a49bc93710ea00746c74761816a0e6c2958760912f06c40d0887512fe262c1c3889712d625e405e875a9b0b00541c14be18b1a315249cc3130c1924be06980f2924f044448bc43f122716cc1fe490b88f6241247cc20503a523be06f835291cb188421f862d0b7a0ff246fc2071b1122f62398d90914f16cc7084805805a3572272c7010ca62fd21ddc45b1b090d4e443822391860d4c49084e511ca0eec45e88050446379c4c2480588f62582111cdfd114e00941118879115a081c45786970cca015c05a897a844710f422084611bfa229c4028223097a0e0c00a800d0ca6009446f81d10d2e1a4433686571b1a12544bd896107560d6c1db884091bf081449c8807826203c2402cdfd114e009423086690d1e074445781f5040a07ec43c893911be04c43ff80b11b19088e3518449044615142a082db125e37e44c843bb87762292260c28f03d50eee47283531bfa139445389210c62188429a82530776379c48b43bb88c22414260847b122610fc21e852b17c220141dd880691cb0d4c6fe88e4914f092c11e88ee89cb0d4c6fe84e5047a2392272c0251242118445386c906aa1392453c43d06a611042648383002a01cc0068025124211843378699012607444578163040a229c4528865026203b2453c0f3114d13961a9838711fd0d4e1a988a5118623e4012892108c2242c493824b09ca2f7a6ffc1811bc304c407744e5897e01dc27248f9804a2484230838b11fe0d5436486991bc237dc47c4de1887a37826fbc2471c112f961b2839092b7033413948bf8736381245bc39b0e121b2c6e244e5887a1a5c349866d0e16024c27281631be9211e0178c5701e10dde22d843f10d621c44368077097e14ac5ee87090d960ddc1db8846915f11845f248ad8076258242cc181087a37da352c4cb04690d4e7058353116e22bc35288bf116e0f6c45446a592421a9445a8401116606c40d0843d08820d944568859017a37fa352c077087e10f41e380c706ca216445688b300360e6c01d86550d4a371a1a9ce0b036206842208353071e379c4ad8365017a38347058353071e256c1e8897d036206841b28963017a1d6c43d4e11826a31524adcde712d20f444b843539bce25fc4b581b103420d4c4a3897906ca02f44ad435386a60e3a705ce0b071d383e26585049c1737940d881a106ca02f4707896912ce21ac70580b5087e0edc3b14e0f836206841b280bd1bca383c4bf897912b721d43ad895a9c1f06c40d08365017a37942208e0b080238364ba887112ae02d43afc39b0ebd382e21e88289c13118401281d49c0f034c141475b816a0e6c3ad4e05807a11fc1af475d8db237123adc43f087a11043ad83b70eb9380e0c080ee9c03058c0774dff816a0e6c3ae4dfd887a11046fdc08509aa0e0a6fcc0d30a9a0a0a6fbc605086537d62ed8432981f143404d8c0e9be70b8418f4df1887e10f460b4def806603c26f6c0d301e137ae1fd85689bd313e429a466b8c62188429a466380aa023433586629bcf10fc21e8de29bcb152c6284de381aa0f1a6f0c607030210ca6efc5d702be0bba2f3c63b0b82179a6eec1c705963012677ccef0929376e68f83c8884f06642134dd9807a076a6bcc24b0d7d35d603b84bf1af12f865f08d749baf091c0ea4dd588b622c46e9cccb03a1374618d82589b9f012c0454dcd816a02526e5c5db0889372609d812b0365371603b8dc49b8f11ec01d835e9b8b12fc1ba486188f621826e1c5cd0c15370623d84969a471624691499b804a007c4cd4dbf819a09cc6dc81d49b7b102c62c4dbb8c7e0cf45f485949b7303143474db78b6630aa6dac4710a9616bc2b54db388da00b40ea4db188e615b2363c6970d8e36be236802d06a936b626084e49abf0be43f947a988e61ea269cc5b30ad12fa635e871e902311346cb47a586660cd4198881110260bdc3d2497386d2085a4b2c4c109c1254601c81f91a711ac619983350d6123ae12581d091d311ec01d849500ae0eac1af48db97d21382430c03b1b59216e42d88611201216e42d88c111b607d41038db290c3216c4308d5f1b5e230423081d10d22195c48788b188f62206295849490c3248c44181af1b6a0e1c1c58d5f1b5e230442d846111b60cd419b81a710c2352c021803103ea07cc0e884510d1e))) (q (ReplayFast.packedGroup 6 0x269e53789b3135e269c0ff89aa936726cc10281f7136926ce4d989ce94df080410481fd040629ba100cad314da080454d4ad3840e07e45694abb88ca117c55d49d588c2119c2368b9293a7121c0f749b383f626ca4e8c47d134b07ec6c047718ee211ac2368b349347268c1f083d716f1268e5b983d916e126864e889a113460f544d249d193a20f841eb89d493a3274c1ec89d09d230f5c55b4e8b8a56272a625cc4b13923a2c4d44c4b9d22312c5354e91840e07e45664e8f939208144d44e8d90660f641f08b2c9d17081c0fd89b08dab1b541ba4a279546289c1ec8aaa9d13272c4d4823f136d3a1e55f89b903f229da742c23f15c93a0e1038bf09d03098c72c4bf1803e2fc40e94e7f807600e45624c9184963242736c5571cd9073603a823d039920d641a87b89cf72a0412589fc973b2e7473d4e7d95be08fc53d4b9d973a2bac11d8a889cf72b74591823f14f120d641a82fb10012f261598bc897d318fc5f4834094c3347c1e34a5994c20f5452c4e798c820d0273bca030b22281a39bc737148539160de81168f6700946c042f785ee1ecc17a87a085ef0c0417b4173847a05ca5cbcb971c8a311a1f3c57107cd39d6239866a9ccf01bc10d46318c6618c426782371cce01f40d94e7380de08525f4cbe90b2d39c63998d229cdf00f40ee469d8636189c30f84311cdd050e0a1869c9cdf140c3074e6d81b60f2a2ccc573055a166232cc46d0cb11d563aa83050e7935f66be80589cd730140cd82a292b7150c4ad4e2f8c4e18ac7174e69854208341524e678102398a051c0a30745399631f883c8b3318fc2cc4bf3803e2fca731c4cf046d39762258e5c9cc3395410c4e5f90f61c9a72ec44d0a45395631986270c62187c72a4e198c6618c413182651c312f6e31986311c9e38c45ed4e5b801600340574e59899e08ca72bc0810365395662781f29ca703540764e51994e1e2a721c19b1c85393e26782309c9b15745e4479381ca1e4a725c26305e11bde1de8558867b114c22a8522823306d408c833c8d0703940de830508521bdc08cc6b90d7619dc3418118979303dc2b98bc89c9310c427c883685ef0bdc3f84e4785420a7c08481ee9c8b056c1194e438356030271fc6270c5609dc71f82a49c8322bc4c583609c7f068c178416d898a141208cc16d02311cb621c84070b821bb6376872c8903120425d43e38ab60f8a42ac51d10a938f631b855d0b2938ee0868d230aae0a9271cc1e10091387e2ab84568c2b387c3bc459b8a9615aa2cbc59b0c2a165a71bc155030938d6037821c9c670c4c3054e3180fa08ca717c41f03460fd2716c4ab1c4531c664e8c709c570554216841c9c5310bc64b4bc997921652713c2e10461389600a8013015d388e27a85369c43043415240fb81f60faa70fc0e50f3538760ef82168c330b042de428d865a15dc30c828c8cc30edc1f546558cc2195270dc1df05a5386665b81b29c2f11ec6c0465d8cba046270ac15f02ae0f2a0c8c7010d360642709c10d0545383601681d29c171c642c94dd982c60c9a6d2c6270c3e0c4c3074659805a36920c8c47f1bb1063e37686b682e700946c68d6503a105c66df841c823f05c40c781728237047c0c8811a82db064c0b6414382861962704c421072d37760a8815b0649376e21586089b9f057c1784dcd8b660b622ccc33d17d2166265bc1a5196e09a26dfc15f02aa0c9232fc65f00ad32de1718081196d364617182349b1307246024d678ff235762ae882c812b077c1514091859215a2001c09500060242609c02100ae304c6084d5784c6148a677c1c303051f9667783548f2b1f9418387948d5f032435748c98a4223226a9c263046135162a28dbe9a6737946ed4d178c4e345a19dc1bf06750dde01283769103116c4404d2f804e0d5268cc01b1b99331e22f8d5298a3349c5b048978902225a475c02511d52f9e01481d29163116c4584bdd88b62f72121c2431acd275e05489d6880f10942034405884a10125f0c64d180921ee084887a915f007c457499b805a266a5dac5811a89264e2168d18931f06e4663467d885619f24c2c43d176925fe0cc81a5018125e618f896b864e054c178494788be304249bc0771b9e1942498cbbf01e5249e1be80a70745245e017813301e123fe22f802d11f1238624084830c6923760e28d3291b308946ef48d782aa106a468c62b0c4e15643c548cb8b9e232a466c1a303360612465c155077a10b420d48c9899a0e0a44bc4c508de115a43fc42d079521ee0f282a290f30824697433b8676303438941db88fa076a43ac85b03f2218a436c551050521ae22080a30365217e0de811890ab146422b48378c3e189c30447618c9637723adc1c506991abe2a182708cd715342b3462d87f615aa1bbc24b1ba904562468353018f04541bb80c71bca19ac01484610c5a0f5c1b78935040a3572316c0c71bca19ac0148461022a242c0d6862d11ba25141e9894706de24cc10281d30d22195c3b0858d0eb60a8424a89430a9a14ac35747618d22195c230890b092d1d6e021890b087e0ff40378495128607c429584530d5f367c4a4436f887e16cc09e83fc818f045447f866b0052118408a80df120a242c21f843d08820f8441b88e1182e0f1c6288931018e005400984530a7e11541c189710d5e09c414381f103ea354c2c683fd06de) (q (ReplayFast.packedGroup 6 0x8bc11880151175240e54d8c410a7523f622584530ad923b6117807d1cad23560fb81f91371234e4d78abe919f10341e245d388ce174a463c9a3136122ee22884550506391a45cc55d0fb122ae7368d228417123c1054271819a09c2451c0cd1b7209c244dc62b17360a8a2cac1bd0b2912d625a853691330e3c74e83969127060412c408b804a07546b2808a8ba7009412585d2911f114422684ba8dab0e6c36a488b8afe0a82442ccdd030521f673e8af3155208f450a487780460594049487388ce236c475486f8c9214e2434c1bd037e1cea42ece1313b205a44fa485780ea1942429ccf118211b5636a8dae8a3f0cdc28f86348daf1e2c29d400188760004412415d82ba1b5a428c3f70ad50dc61b883fc8e1307241a4433f99760cfa1b8c371074d1b8e2a4854b11ad1b7e0af85d705d90ebe16581c70699000636f83af00020de41d046c58e122592000c3f70c561b8c0d583f50002152c1cf86c5034a367c33e856508ee0e42371cc89075d1b7e21c88268daf056400b4001886e0004414443587420e8c315837183560fd2000c371086a00041d083a30c4e069420f4001886a0dc41d08435000210e441383bd10a91b161d083a30c4e33da2e9cd7517bd16060af8cae88f3173c2e98456886b10ec412437186e20ebe21b882886e310ec1bc882486bb120c2c0845680ff1b8c367404d888e137a01bc6e10dad00061ab88fd1256000401b804d0d82194c6bb8902809b36bc1ed88ce806f000422c8037009a009c1aa86c10ca635dc463404d90fa00de000848d08f2221422c802d06aa1b0436580370712242201bc43b086e3b22000c92b089e000448f846f00fe1b0436480370d961a64026887710ba0dc41ea886910de102c62c88531af2215a026c6c30dc210ec49283af016a21f41ae804d10090d761f084390d82194c21d835d0d960dc41ea844f1156224c6de888e80ff1164608887710ba00b460d4037806e0f6c43940378d82194c21d843907b63b144ac40019256247c000803700fe10ec21c83d5086a1b04329835d118e222c4aa44359b5e306c013887c8003000421a802f026612c4038443587c2228a03fc0010d8a0f546d786c10d921b2c34c86530dbe11bc4c1889900fe0f8445d407f90a210ec21b8435005e035400b807306e625bc041808500fe226c476812d17aa07d40384899887610e401b835d12bd1b7e3628daf0d82194c21d843907c222e436f803706ba257236fc3d5130236bc36086cb0dbe0f6c4c446df889e10ec21b802f01aa316400b840b00e60dcc4b646c591aa234a000c0b1087610e43628ec3075e1b7c37086530d86306c000835d118d1b160588459087622643628354913300b444c88d588de235244cc0271131222e016844f08b2222c1258db31aea0f6c1f0894d12b236f44554371887610dc25f83709aef10ec21c8d769d9708145f34ec980ee0dca763c0d5002d3b1601d835c9d8710ec6d786c58d8a0eba138c54504e13a462188e909d83191c1a54da388fa00e43608da30d36341a75fc3ab10491c7e7278d8b07491a86350871e9d7b15842b188549c770cd42bf86348953145c71d449d8952127422b499d933a07ca682c2e51a093aee2a8827e9d73154c2a786349d6f160431a855307e92a8e1e88aa2956b0f5455a4a2d87b60f845164eb58c9a31ca1d6c6c507593ace24281f087670ecc362c6e30d893ac62a485470c693abe2e084230bc53ab63248bec9d5715ec2bc84569d5312dc65e459581f215c431f83410d7219dc373871910be34c41ec85949d4f192c6c4467b8cf639e2752c4a3095e3022751c6430c113a860e18cef0c0e061274fc3c3083d29465288ab1956208140ff8a6a9d3b13241c14e9b81d603a419b8c630366054465c4e99802e318c021826e9c73017471c46738052074c33980e69b2f06fc5f44b9588e6365c2824a6994d22e525bccb79165e2d7c1f08a449d2f0f745964e95889611442824a51961e294453b4d5f8fe2357c3fc4e93965e2d541eb8a449d230c6c28186109d1b131c2824e858c4e186c25085349ccb189c30d8538895b040416c44a1894212b46044115822a248271dc4b51c53192429d45a588de114426385a50975384e0b3816b1471355e1318b9a9aa7280c685c23d15d1294e2678a52957711b455d4cb58c7a3992612c5891c752ed62678d5291d7119c4754baf8b9638a25d6c5891c25041e0838bb49327174c4c94ad38626342a49bc01b126d2ac656681f7150d29460fd8abe93cb2c4458189f314ee11944f28cb517bd27961aa8daf004e2792527cbad149e2ebc11e8a04944329445698a21047a2ac234fc127036519e634f86789737010c4e94af1847a2bc2402c46d1009284e1ec8a1294d32e6c1eb8a68945730944e9483390663a44517483387aa0f8451547379d1a1cdc4194b93940607ec4f54af995f22c825bccb7914960f6c51d4b7987be0f7459a4b7395022d3c0fd8ac895f329e40fd8ac095a7294457c4a9b890e07b2537cd2307f9294e2438d56840308044dc4a519d0a27a41228a748f8b118401d8bf08233039408c476d8f8a1db415c87ca949f2eb411f8bae939f2d8441ac9cb040e2a221f4c0f907d10bde17b883492ef01ec4bb479d85ba1e724dac10d07f926ce4f18a2502ce2a124d8ca4f14a60f5452849af840626c24d5c46b16c9) (ReplayFast.packedGroup 6 0x2d44294401928237f447341fd83f6230a0d4c4a708ad02f60d48363017a0f4c1a941a98352382205ec6291e46188421081a90c1e258c6f288ef017a25141ee88b5114e03bc49a813310e23ca40d8c921022a07f44a340bd8f3a258c4778de506ca21c44ba8895036206840b380b5017a1cfa0d4c8ef1e5a258c6f28401035225141c3896912ea0e6c4ab41a99e46258c3018de5080224f4281847311de18a431081a103520f7445a88a7069a0bdc17686fb1e3e2252200c3d308021e761b1835288030f4c1e7879d1e46140c4b1860311de10f449d894108022314444824702d61e7a3cecf230a06258c30188ef0c5206a46fe838705de239c49d88a9111237e4120816b0f3a24b24b1cf23084218a4310843f087a110430489631d3a0e1c00a83c71bce261c1e7894a9bcf0f44792496391de3cac6f389631e5b3cbc2128f2c9bcf25c41e88de69e5b10f4220884092c70e6c79883d112c5379e4b48de71e593cc64b18f2d1bce255a797c4410f7d3cae79589751bce25f4796c3df11493cae1e8897c91df10840d081a911de06124d2c02913493c9e0d681a10b5e31541b4813e9be3017c00b48ef9e4623bc6f884211e560f441e783631e4e252a795cdf11e53379c2108363128a0f6c4c38f278c060e5a791cf23105d3c961ed89449e4710f4790c42310513c7e2d782229e3b16c42b44f1b826a3c662dd82d89be310840d081a903111cae01d89048e5315042a189451be224b2359c3cb0a96171c30641938e561acc39486e7032503ee2bb80fa9e2f13ac27a84568d3f13bc27f8eaa826f0034008808100e204dc34f4f158662193475c4909854e242437c4f1397f61602256c4ad0549376e2e58dda9e2301bc1694f0f99120b4a1e1c5cf0786235a2b6c4710ad93c3623785049e1733b40c24f0999ba061226ac08509aa08ca783c1c10f22060a782c0ab002d3856302854b1c2a311a781c3ab0e9135fe6bf8e0c8d171a2c1af449b8c56187c2de449980663542221c49b088612622a9c97f010d0f362a9840d079911162ee84449e032ba40fd8abc8eef19243bb4c7d9a5e009c63e4ed988ca3052765cc8907f93a7e16b86f91dcd38e676c83909133106c44c4da38c4e14ea6b5c3391ad507f60fe8da291f3118447c4e19815238e25edce1917b509d60ab827497a700b45e948cf8aa6233a43ac87511812576012895c9cbf11847654911837e39e20acc1591d3d00060008910839b00940e64bdb899e2f6a21cc5831cbd0a3621c828c9a67152c69947278b061c9a3e2c2070f893bfe05580489db30e5c216838291a7234c5358a7703fa26a258ecb1d079e2c5269fc97f1a7d27c64f8823b13c51b6636c89768e2307143884c43838e310a578c61f033a3012506caf11419046e028811a8eef12cc3bb42e985d2066476c82ea84eb09d41784efd890a08446294efb8b3e16ac31a4ef988fa11840fd849698c311b422f8a8694ab15ec245484b884a10a4425485d90ba318242fca0d16fe059c52a467b837206dc3ac41bd837a19ec42f4ef78b76312a77ac64905963622776c5771dd9331e25c836a91ab2a046638b2a91a723544694ef38c4e18321f1c0df07c53bc62bf82a298ef071c15f8647061a0d320c9c3b707d6064c63b4663816a198a777c6250c191bb62b886ed0e4118fe15c81bd1cf1046631f82b902313bb61db80fa9dd72b6c53b823f16213ba615d882c9dcf2b6c53b823d13e53b9630e8c9e9dc729dc32c8b029a8b11846a245e58b8218ec2f24e0d88da3832770c57f053d3b360a982e89993009403b8cc88d1b119c25f868d03a935ae7668d6a9dbf192c1a54e6f88fe39ba76ec4b706d53b561858ed49db70a540f84d2d838a34b26dec1c7057e04046de82a09db3186c1a74ed789660daa76acb9f18cd3b4e160857f0542066c1a84ed18aa60f12767c1c11a353b3618287a69ad735ac3d34ec9838e193415f8c049c6f070471b4ec78c6a104c7384ec58bf617bc31a4ec3849e0c9a73ec1c906a139c675c83ca85cf36fc17385d898d30c3c6344e5781060e0a710c4d305ca08da709c4c5098e18d24c1c4731305375e28084f108ad370e21988989b7b18746024db99042115c2658612882b103c20a838e9b67102c2194abb8c0a0e5a554c01501e12a9e2a583ca93ab275455d8aa908b62a9a6d0c5610ac6115a6cfc315186935e63238dc29aef0c5c6624807805e201a6bac6490dad32ee2658cba9ab3093c6864b7b88d2117c5bd4d2b804e33de22f847d0fc933c63f082ad0fb9335e30e862b0a7532ee352823100fa09ba657cd2b100931ae21883968dbb19242598c728a1b0ac4409439d89f21914635409b8ae203e41d5850d01360e7436e83ea89c7040427147178e2e2a241238a04991316247104c6f881639b2613cb65140e09145764bd588220582579c1f1188201143094a159b421a5a4d8c1df04dd26be1638d3c875f192c1d7471f9ce22f5a117c22f014e1c7a4d1c44d08aa15b24c4c23d0e1d260e2a5856c8d47009c2328d5917bd090e12186a30d1e2f7a3d2c2890f4926060e3813d180925be21f8cd692db03bc5bc4965821a16245eb82a503be0b624afcbbf01e203cc0928c6e92bb11ac6eb42dd95b62bec16e8b0092b300bc76349558b06253616c82a2925719341a549258b9a309a48fce95185d24263268d889177)))) (q (q (ReplayFast.packedGroup 6 0xf843dd44c7898e34ee2e8845694b3002c52c496f92de161422b4d1f8f0a346e15988149a1f0b9418f43c187820ff22eac5d508ad33ee65382f10bae0f1237bc4790ded288e2058dfa93c30f5c1f08a22887b10f41e449df93b627841ea89de99db17fc0d64ceb82fe072a66acd151bf5330e6d983909967161c2c1845685c70cdc11682e301fa0682649c6430b42147c6d04c5589a206b24b2c96507f916b62d085ad0359313e2c581ac982b32ec1354c018996115a5f8c015021d2fbe0d682f10aa2162a5f3c2e317a302043524bcd85c606825e4c5f10bfa06b242cc85905a62f162d385b903592f0e03e80ae977f07040c14bbb9d5616f25d4c125025e0682533cd170d4929962448eda92fb25f42824a6183ae216c2a88299111a115a52ec6430c1529660098e9894af06940ce8186933b189430d85bc8f330f941fe47958f2a0c04181879893230bb461c407f80fe0ec24c3c64d18c909ee13d845692fb3aac121497b8bea199a4bac47b0fc925c61068c9c8fcb117c3f24139867a225a094c129027206824b5c6450ad125a666e81a092cf034c00b449d89ea13ac24e8d7492c700fc1d147398e72039439e493188f224c24b0ca8b17522d924afc7ef0fe60ab441649539cf62d424a7c10b07e9252e0ae841a9293067c0d780c0882f11e420b49458c3a18ac29c494388d62f9a4a0cd25162124fe38586ce9277132c45948578c9a2602334cd8d10ae19a249ac9fd150208f457249338aa20a02498c4d10705107623c841c925b172c0b0492182b6005a48dc0c112fe037404f4911833a32ca485c33502020682482c96b05d5047602881bb056a047448847e38fc6132c1c848f5845a056c661861291df011c02281a08c43008431048ed88ba2eea428cd950a962142473c8e711da29941ed8a5691db0f3c1e88a5c91cf296453348e58b9a0c3430648e18102068230cc57f0c31165e24782bb0b2d23160e281530616060a461ca8b16c6081c4e648b3849e389a456c2631cc522a640f830d103522963e7882d055a1f4a003c0071e2904de0038136913f001c785489d800e3bea448c0071d7522360038e129113001c7634887800e39c243cc0071d9d21b60038ec490cf001c4af4865800e2f1242cc0071b911d7600388ec8a3f001c28f472b800e2982394c0071d6d1c6e003886c8d8b001c74d4675800e3ae2333c0071d61198e003899c8b4b001c2d24655800e38ea31ac007126104b6003812c8b6f001c4704551800e1542220c0071a1d10fe0038d1a887b001c68f4401800e33b21ddc00719d50dd60038cd48083001c0204267800e099a1b7c0070e350d4e0038c4e8487001c2db423f800e2f32111c00717a107f60038c008367001c5e141b1800e2efa0d6c0070c69068600381b2827f21e474740e781ca2f22071c0070bd217d42778c4f08ad031e229854f054a39a464e4059888e0dd2003c00701c60d4a003c00706d2248402c81fd018e248202cc8c3100a016205ec0430422326202cc0590179022e0b28247011502f60038369124204fc4a180e712961174485893f0e5202f448d839b128237f41c488e712922224122852b07761b1209fc4411049039e02c80e71111045638188be81cf016408a80e30446008c073411580ee01d420040e79bca01644a280cb000e24fc0718115007a0dbc49989210ca21a3c72f88c481c70da4003405986ca001a02ac8bf07361d74367400790ca001c4618203100a01644a188c3000e080c402805900aa252c23580e3016a2222071cbf1007624fa02cc0551186001c05e891b07160e140718059113d038e153811106c6239202cc8c3000e080c00f846b03a61a5c3328d3b1b3622b444689530ba6253a02ac05501be016405e891b06a618042d7856880b3230c003820300aa016405e891b10b2037c07184710b5e1bec1c88dfd100a239c49d89491112090c49640e38362088c4444059803e0d8c490866700b101560d081ad000e0a9c09f88c31e4e31544908115114a163448589a4800f230c47a8865000e221c02a8e1108da241401d8c550222038c43388b281c702d460a4055803e16342dd8934800f219400f88f5000e015449088a51216081c09a896318a901562dd83631c2222a2003c8f510ca001c4778889017a246c1c4894100ee007c4a180b501ce24842dd893f18aa00ec088866300aa038c32a40e788c21caa003c007111222741b18921111a224410388df199622c2003c00712920d8c4908961128e25ea003c01f087e2f7c12586970cea19b411f81630006024c00380e7022201441fe858d0b7624844858d80847f2f7c3488657017a246c21e823f06c60e1449084331216081c2ed8881192612fc4b3423f817a246c21e8df517be1a4c3858467047e324c47384bf1bfa25024b1c58d1b01219e1eb89751bca0f844be472b90ce23143958e828a8b1a4432b8daa84e715141394957889e12ea44fc97d12e2227c2e9899092a3007c6c04947816a1f1249ec01f12a10166490811500b2237a49ac9211216081c6c04663817a246c1c4894100ee198c4a148ef817a0e2c48d48b588a615aa453c18119f12256125865880b32fbc02c462988e618a202cc01f007207e402c4871801633ea429c0c504e108fe11f8dac8f3f0964129822b064103b601780ec8f3b114464e46298996180c12785048c43) (q (ReplayFast.packedGroup 6 0x29c25c5c64d183d1ef63de8390963316ec6734af7905e207c18287ac95eb207c3c282b50fa9134e58b84d316352b765db82a08aa7005c04f855295970f4c6ca8b8e958314bc29884851b892af613b8d8a947f207c3c282ab102909ee13d82ee806f00dc05f4669819a19a20fbc85b03ee230201bc369006d1e5e32485bc8d0735343f587750fc21a0c3cb427b845609ec17644d78f16135a040c081046d286e4e38acb03f22a123ddc7bb1b022e2c47340498216012201bccab006d2866259853692df25bc0d649ef99962f4a4c8c3350a6213ac78b8cb30aa20a924a1c5171535246e47781ee91a312ac22b48b387fa10cc1df8d22878725fc02d81c3078633bc2168c5914dd1fee2e686a483b31fec0ec87ec806f00dc3fa47fd83720d0217fc2ff0ff920e63338c9490070adc41647958b9606b2307c6270c1d1dfe73680c707951dee3bd8803056a1dfa3bdc2b705761dea24ecd370f1a373a221c1d703da0d4e42d835283fb114422a858b03f90ec66e78e51078d0bee56e8b1b15822c5c03d8b18806f02fc50d83b1107200dc4f884cb183a08e44bf849d08de14c4297849f08ae110c1ba82fa893b25fc7218c81076220e401b89f10996307465182391b46335c221879505f60bb424e8d570a76192445982d70df23cda459c28f1c463cda24ec037183a20e46518a510dc212744a682d68dc309dc16743b186d20ec2269c39b16310ec66408037107225fc6898c1d194614940588da306ca2c8458b847b163629e44fa802513e208e458a8daf13de1f943618ac1040a1b846ab8f3707622f141cd82d716320a3c4c84443994238c461b43c38312062c0178cdc80ff068c0438bb6806f20e427c80bf143222cc77e80370c9208e41928cd718e6018c41c849d08a613d427581c906a219246c48ef5066208e42d988d11e3e323201bcca3143220e4459849d08a63bf43248c7309a613ac11c8c8f03923bd42928c37013a00fc7188063002e01fc1b280631c8602c45f3838f1c0600dc3d4854d123500de63089350b1a00dc51f802b06aa1b2436186990cae110c543894316c501fe1c483c31d3900de49a8abd00fe29c453e803714fd286605f8efd116628643248c73107213ac27c82391c62317a50cc8b310723bf427c806309ea192411c8327063e14ec75b8c36917f192466b8d7508e616f203fc1fb00fe08f445f8a1880ff2bdc03f8af4916722cc05f4d29827e34a22cac2b90b29388e711882c9e7f16142454e2385760adc3c14323810e33740ad83229213145c5cd48b399020d947218efd19ae388c6518063121222cc28b8b9b129a0a94646809f04f21e2a459c90900c6390c77e8cd71b46328c65e894d05b222ca762ca071d632a2c11e8aec943f2cac5a983e1148122ce41c84eb09f208e41508ec503d222cc193831f1d6230da484cefd194614944848a1f0a2e2e6c16a8f3c943f328c721883909f23bf465e8e9f143e3b0a762c83909f2328c11c8ec519393cf655f8b0f14ee27bc5814ac795022b240fb8b08957b2b1c56280371579306660c89bc9dfb0da405f4be793ee29ec11e8ade947f28fc51e80371469287e41c8239038632845f34a1b89f220e641c853687670ecc69749ef805a11f44f748bf917e287a4f7c1fb0fc925de2258c6c917f27bc03f8a1a8f7b0e0c2088396806f0e6c1d8803712ed1ec63ef827080ff22fc1cd807e89a70724638407b898601ec1cd86db117d0c1e269823085f70bec18387b105fa1ef26e2c33508ae32cc2a88e46914b0e6c6e28037076120e62598239017e293c38b8e43194620e403588a50c3a1934322894d017a3b160508c5f986e0c9a452cbed0a7202f431585111c4e0a9241cc239017e293c77e8c5f09aa3b12124cb0114ee092458847b79106248c12588c08a1b229441682b70a190c1e17a83030f6d0bee180830705f620e279dc6450c15269653c8ac1164228e423e89a49e7329e44028b148477238c11d88c09a2308ec57249f19a2227c4123824114e1344e11c8d6f1a253cde58089f3048e29da279c4e909e6302470847178e2e29e44fa824b1645043e2be810e8dab130c36a4f3594ee3cce4028b029a27238c68988829e63117c22d8b3297670a84797861d0c562eca4d5c46713553cbe65982a09e5b32cc6544f2b86d22442794c4d5071d36460408d909e4f32cc15247e388aa1f8a792c1c517c1135e26b84569e473b3c10a4f1f88ae329c04f4f1597f6373a785c46f1d313bee2db8c029db718dc42745d585e217442ea45678cce159a767c4850cc53b1e75c831e9d8b0d9c1c84ebb84c6085275cc333035a34ee0fe8d3a979b2f343ae4be79a1a2f9c6b7809d03413ade728809e9d6309d404f4e9b8c0611cc74cc88d0a0939c62698e709b9f175c6e745358c8a14d209bcd0d099638c409b4e8f89fe13bc6594e838cce342273dcd59126923465f38d0d116638c47388011002a06840d6810f07e223425f8c01117e139c617282309cd319d41e44e63827604d40c24da38c36368a30cc64b0c3138ee47781ea9c270d4c3314ced8be633b26bdcd7b033a38c422886628ce711843394e11996606b2704cf17120b0c7c13b89049bfb0cdc1358613008a37226fac04503e129660088a589bcf190c32a4de58a2e0cdc3248eab035937261a981f09b670f741f08ab89b2b0f744734d8191ce) (ReplayFast.packedGroup 6 0x10cc726816317262e3a1e6c5b30e6e0f341e4833d178926961678737079a1e341e3842d081e072c71182a5035609a41278af71349388e28f84e704cd1e66282844f07921cda1adc2d91bb22c245818b0f14ee36bc3608653160a11ec583839b0f320d6a6ecce230ede1f4c15c882c811b2c0c53b89f3160e104c03b8daf0d9219bc047808d0472376479b42758142010c76183210c2609b42a9862704e93ade0218d570caa372274fcca1044a0c826b5cd6b103d394632588dc954328a455983e1154139361d183a11a2a06740d586309c230ac43c04d4b93461412404c8091d7e1d32657c60117292dfe19a857f1119276e01689da94cb190c5dd460d8c86183252fc3351c2128765bf8a1d02ca297a4c5c98b17e923fe5328d57035912464f28d4b13aa32bc248841313ee009453d4413805a104a248ce4d06aa1b2436186990cae23fc248847b14f91f8e228844d0fc5161e2c38c9c98df0ff45eb8c6f1a450ece58889f316062c2458784650a560eca657cd4b1c7e14ac5448caf1665393653d8b27040a385a4edc0250052276a71fc95315f138b636f83829c33027c6464dbf8c56189c2ac88549b2b2d3c50185d3168935d626a8a4e94470e4451183969a9731443d3495788a6255a685c2051a152bf657e83550e1e1b244f1866f000535165818a3707ae2c2a685ca7b15060f5c5124a39962a2c941f08a389203238c480807b120d2b7e6898bc913e107364fb8a7b15be25340e64cd1889e14124a6c94d166126265458aed140e262459a4cc9834a1072636ca03150e342c3d34c5f926a2be262bcb3116c60f8452347e78fd23c0c3f34c1d904209ba594c9f7004628ea57ec70f08252be6540870f16552b665018a87048e2c82209c02713c51036209840d071d2b5e1ea8a82893b27dc53d80250939296653c870f162917662ec835292cb0efc1fe4955971e1c3c5938b2915862cac03d8ade929b2b0c0fd8a7a8f671e3439b47a796621c3c543476d877a370a136cd4b00863524050826c8df332cc65846e396061c3c53b40c981923322261c00f18ad127653d8afd1a8a2cb21ddcc5f02ea0eea1d6c76d14f628941f08a8a806300dc5e78525183a2b5c1b484f509d6368c66b83ad00620e1c24e8d0d0a2e379407a8cbd0356253456c449d983a00c41c483ad06d22b5c27c84f5006e2f3c26186491aea14ec28a8e9d0df20fdc24e87a70f660d2c24d86e306491ece01b8c1d00620e241c384c30b66211c5bc47a7859e29443e1831f13e11db669b8b2716622b0c4fb847b03f61eca37cc4c3006e0da4324853b183a13d46ba8ad7075a00c41c48cd71b4613e46ca8e3f120a211c4f8818b10ba1f0c3d38af889870eb460e8031070e0da46d18ad709f200dc5e7852509862b6465e85130a2a3a743b683870712259444c44c386d230741d684f50df2130a3b6c1991b7e3342261cad706d20eb460e8031070e0e2466b84f9006e149463684c313e21db416c8f3c89872534466832680630eb41b48cd71b46307456b84eb09ea00dc5e785250986343428b8de501ea296465e81ab00e225340188ad889870d941b483ad183a13d44aa84c31ae92e4e63083550cb21b245c9866f1c1335a4049807715c536561608e6a92ab0eb460e84f506d214944aa8ad90c9a1b5c261c53f171e130c69bcbe70e1d130e5988b2716522b0c56f8b2b08c211ec1cd803d09861a2a56cc2d715b125561d68369183a13d44aa86f98c9a1be436b4c6d979e00bc16c8cb092ab0eb460e84f518da1e2c4da895498db0da466b83ad183a122c78b86f9984a0ff21d6cc1d15ae00dc5e78c6d1a1a09845ff8c1d075a0e2401b804300e200c41b48da31a96335c48481ad0c922f3c56b8c6d1a1a1a9465e87ff1d3a34dc4b281e905ae1be4677cb0d16060f7451b49659d3a33bc78b43ad806e010c038803106d2368c6a58cd7121206b43248bcf15ae30746368d0d0d4a32f4292896505ae1be41d64d7b8336060a1d6ca7716122c0c5838b051b5e0e6c1d649658c9207a478b827712c9039e0da80e681c713fc0714951840e25420c9c4230325328e31b8ca28d8b07043624b1984262c626b8c2611af504e62978138818f155c06341f783ee23ca673c63d1db523d605288f491cb191c47240ff81fe38620acc5cf02b132ae0348061002d0d4e0eb835299470acc7264873849621ca2d2c4c50b4931b601b8369121232f43ff8c1d09f22b5c651838918da2ffc0d2819d195606143d0c9f110ba1e82636cc1d19460e2401b804300e20d641b489090a76192465e87ff09f22b5c5e78e2d1b46339c6ca8c6d18f606946b8889898db31b40f74d958eda0b646c0ca3716060f845894cef877a0ff2673c9f1195631ec0f784530aca2de2655c1a5033a06141934ca3806e010c0388359071e003c1b489090a76192465e8c1d09f22b5c65181ef1a92114c6778ce7195533be1fe887f1a45339e19389f0994719246518cab8eda0b6436a4ca38c9213e46d189f11d3e07a47044c73944a28d411e89d897cf2f9c4028b93047a3c0256cc6f91e792b5e27e8c1c94672b5c56c83e11465317e07680d107751b5653b89f316062c145848adb160e01d436a4bcf801a2f3a60fca7b1666092c4fb477b944a292412589d88edb1dec3b64c1d86d214da13dc01702af055c13d4b8f94fa29fc5358a8100f6))) (q (ReplayFast.packedGroup 6 0x2e6c2258451074e06740d58c0506a23cbc323866b1b01073602d81cd06b600fc045870918ea133475380310785073602d803f01162c0c4f98b0f004e117c1aa86c90cde0d6c0588c750e1213340e640a39c06096202dcaf5014602c401f808b1606318420983550d9219bc0e683b3010a2c0c2688389161a016c4ac83cf161507360e689f289a30e2467740a3807e0d6c1cc8d150146163404584910986245c1c480e38faa07dc5288c9d16f2114c0718db08147376458189f3161e2c14013845f06aa1b0436486530cde1b347028005157e1ffc64e8a370146114c2688f3710ee2c02268cc2d1b010eb64ab8c94839b2b6c7738d8c814737644f240638c8e1e5201fc03f0146072404580630c9631d41608d49069e13341b285b30b7602c42c683ad100e03540e689891a6e2b5a266c4d50612362a1e6c33d0ccd0eee2668c54807f130c051806301160d6c2d9836507ee00fc1bc83cc81b705d444f40c79806191c2f485b680c7028c0318c8f0986018c16a808b06f20ff40868589018d00fe2618331005e03b403881c5007e0eec1d3861f18cd018e045835b01460b541fe8c8d013a31d40318e430b120fd470c83bf01b60e0c3ce8c88838708e46ba40c79a2a1dfc1fa40a386ca022c16c82cf066a134424e8e4312fe0fdc05180c719f2245c0e1801510d638e2063c5b31c860e5c39b83350816233c6ce8373178a031c00a88c889a313342688bc481470b642d98771059e1274721805b12fe02c42bf8335011600c42a98cf9122e058c0e18c37002a034c06a886b01420a940518e9d193a0e2420d8e951a7e388411c8afd13122cbc1e88b2c8aa70e245bc449d85b20fdc2d9808b0986211c5bc873706e7102c1e3409f965200ac01389d881170da4045408f97121964559408b813e0a9c045836506e62d3c4fe8b2b1682009c03b845f06aa1b243378699093a02c463a8c8d0e12023c04e8e7b12a5127654083c99cbe211c52043738116027c153836500620dcc63a8c8d1d4e1c2404e83911ab20f0e3ea882d18da3ba4247878686e7022c04f82a705da0d6e018826c85db0e8c57883a0813f022c1b2809f169e27f45958b411612117c013835500ee1b2433782ed016231d4646808f013a08e44a98d0d12690bb65e78365011603065408b2b0662317c57c88050472337c5b983451a0a010c47f409f86ca0e44060808b06ca027c646809d18ea1c246ac86d4813f03040458c8d013a072463a8365013e192c73e834f1a920bb204fc2d50116030401887d506ca32341c7809d18ea027c6aa835a813f31d472183fd1a46031c646806307863084459809e86b720b46ac860718da26242478d5d106103061b2839106ca00c40608b0f14ee27cc5838b050daa2c0c2308d2f07361b043298e05157e355c1d0826c818303045e78365011600c43f383a3074234540ce861f17360d3c176cd59171e2f9c4aa40c189860d940458331006203042c6864b07ee169c2d982c1111a245c136873707460e8468a83c9078e06940ce8a9b089e19f41a78505049e0eb2136c82b1d7e1d4a060c36505aa022c01883fd01820e8c1d08d15033a187c5cd834f129a09b464440c18182210a136c93b1a6e2e3a060c82b091e3afc5a2875f1675023677c84611ba5022e1b48be506ca0d6c046864301160a9c44d84ef09fe2eea045c08d06e60d6c0458e431292016c48b80ef002a034c0e18ad3018202840518da70da9028e0e185a7059e0a94515886d179234fa045c373011a02c40518b0314ee27cc5838a3718c201dc0458b010c0e33ba051c37306b60fdc4bf808d1d4216cc5bc87370bde181c3c682ed1472140c17b408d86e6390c1ad808d054e028c48b80ef01a6070c44580c1014235245288d4c81470dcc4bf894906b600c4051838f04da16ac2cf84731306268c6d884530a9206cc20f8ca1086509b61b9835b07ee02341538e4300621cdc3c6888b1a9a2ac46298d4904da3a5474f8225194209d66b58a38811b0dcc058835b011a0b3c13a8e430b661dc42d380b10062245c077801501a603540b18c37054a028464e8e95071e08e46ff8da905b61e9c57e849c84eb0dcc031835b07ee016c4a480b1011a16e42d98e43059e169c4bf827516f21cdc467878d178a0a945158eb7038609442a98cfb064109d61b9806306b60fdc4a480b1011a16e42d980a31c860b3c2d3888d006214141c7844f0e6e233c3c683c5178a0a942168e5d1d6e09d41ffc9f10fe90dce1ad8031108e0dcc32183ff0f32226e300838e8f330a9c50f849b133a16f41d086550af61f9c6298ab087ff0ffc2d98603160629dc79b870e87ff211c1fb84c3071e10ac1e6c3c70e6d0dce0188373079a11cc4c189a30a0a08e43d38af9054e211c0188d0b0fce0e8c1d08d150356226c6a643cd80620d6c4238373071e0a9c1fb84c30936287c1d087e715621cdc3c683c9078e1154227842d0a0a114c11c8c53193a222c0d58613049e2bdc52c437386b6211c1fb84c3079a2c0c58489f3160e2c142098c6106aa01dc1cd86c10d960dcc1ff83c71a890f361ad884707ee00c42d385b3059e0f3450f87e707460e8468a81ab17361ecc15243cd8062130c1ad83f7108e16cc2dc82cf16fe0e3c19a85a70b1a1e6411c8501134a0f341d18963074206940d580710c4e21545cd8019018e15644a6841f04ee) (q (ReplayFast.packedGroup 6 0x375a54bcb2d166a0f445974a959d262a4e1e98e968f9b09b457c47438fae1f4c3a186890f9929e6545870f166926ee53c8b2113762c5c6c788ae91c30ff451a88e105a52a3e14a82d294e732cc2564a6d87460e8405589d294d331246f184530839298e32c8b2694b72a2c32c8b3494b304d46f64a3985860b1451acf0f07f928ce0ef8218945707cc16281ee9243267c4de83e11399204673a88111e4e0b4a2eac50106420b4c5d081e503ce375c2ea8ca7124118a60eb81eb10b618a2513ca81169e081c4e146298c521cba50bcc630c25284e5428659165d282e5428b5b040e271a504c95301e22edc06982a493eb30c468449ed83d62a6c02283a490770eac41d47e988d21fa2496c92d035927860538f0493bf01141d349db8c3e3bca4dbc61d1ddd12b625682d0934b04d45df499982b209f24bfc1230341258e0be81770341254e0068aa8929b02d439c4949991223864708d22925b0d4c291492b8b6e30ba46dc5cb1da11fa603a86208bb317640f747e18fc2236c5518aaa8fc32ae455a8aa48fbb07044734415882a207a3bac7ad0852140c41741bd8fba1dd43f487e101ee06f248bcecb05ad23fe312862b12dd23864708e6c91cf062c61d8e0691c3377c399440d881a0e6246dc3db079e2ada465c5030ad11f065de8e6e8f7f1f0439f83ab0f7d2326312862b0c5e25ba45fc1bb194522ce5508a3313b61c3c4e88b86913f0e8c136477f8efe1f0a418ccb91899138641884e090ef07b41a985cd10ed226e225845108a6381c796487783ae216c0f681eb1c760d4c008801312591d565348b8d14c60f5452d441f88f2107a003c75507f6001a435c8b910591d563aa836a909f277c4f08a13142d213607480eb02ee318c5d4484580221a92419c9931196115a40bc82d103e0ab440a479993ea2c6c05a89ba8f2b32cc64f4755800e2e2c3aa8c9f0b06120c78b89448eab0854469850d1e691d2e47d880511811d26040841e8e8f0ccc73485808e6b01f44704669872e1e541c842b18f8620b415887ee8b3338c45e644a181a61c6a1bacdcf09aa160215ac4a117d5091645f8536800f001c1b542018bda2272003c4b3000d03d64d489b7047a265a003c0f5000e080410d8dd8840303d4326821b000e335c3cc415b949228d412289d881eb12dc00381cd175a0ff2003c007040214944198816800f1d1c27a84eb006e12342978531096e127c78b80f505e6056c39a8dc50daa001c7438598800f3c5c2978531066215440038b03137227cc56d8e7f056a2bec585807508d2033463e415b8e8e14bc298849f09fa13d42758cbb1ade345c4b783fc81eb13f407a89f316022b6c120866881eb32ec1ba81a502b603d468647478e9214da2ccc74710d21d1c3a585990e891d2625b80370daa3a1c3a447518eaa1d42419cb03157e34ac5874817902e282a418cbd906a901fe0d5807e902f2664504802113da11f450587e514110ae6416881f05721e1239dc1b70e75204e5b78805152d1f3e5498a73152e29b403d8a948cd32c0c47989b9157e2c244f98adb0cea15440108039102e2c2c3348afa8f773b8415447a788ce236c0ea479d8cea0f123ccce6b03990aa61548d4c8f2b0de4219478796d21964547478386a6246a3c0ca810cb22caa3bfc8030fe51d7e1d380ab19311c2654089c304062c2236ac81716111b362db84568d8f32cc15146c3890a2bca357ccb3053d19f67238c408af7272c4d4824b132d15e623884ba856b14bc78b853111e6199c58942af8af615e2154c2af0f060aa43c042af856a0abc409456d895e15b2335c8ef193115b62d4859d0486199c2b6462982ea23ba2bcc5791e2d188e4958dd88b3f21541d043419cf20d0465a884c882b206c17c882e8797043469181a1082a0f2a268c45519a113364198a26893b213c3b483ab108912462fa85e914bd05fe0d18d7a82f305fc0bc81a088bf057420f441382aa395a1e4c52b16b90f0e2958a48839b20b40e6882d0f9e0acc3b743b384da2c221ccc8ab07f90d6e59f8acf15da01ec5a443518f76239c1ef8aca851f18bc31185bc839b0aec7084173862a062a071c473111a17a428240c1836203c205eca3b079e290a058c7f30ef20ad43e1409d88fa2b12045ca4f05c21c5a01fc4731a9500c61b28031007e022c4fe8b2b01c602c463a809d0e1213345728b09150211b40b98ac7040a02f45a7409d81c600c4646809d007e0302071c03f01c62c245958a8106d22d3c36383c881c72f3c01f803101830da406040db8c8616f202dcb6f0e1e2a5a018c36901b6016c058803f15022d3c1028b2b13fa00c444a8b50806300fc5958a8108da2d3c10289fd02e62b940458031039a038c5a941cd87b60e245a640e38c52337c32c40db807e2c2458c803f16120b641678b2b007e27f42d98b53169e2a04143858d1b5e2cdc36086c90d8611ec06286990cae30cc6fb8b7316360a3c57f86af14820f6c6ff8b4c80b7016c6ec803f0b1a2a045958daf0d921a64361865701b60da45a740db9df2397c56487ff1481016e01f849d161100fe1b28369007e016c0e68c8f06a2345404580db06b6163424840db89862f3c1c480db01c503b63018ec081b70cc407681c501b630d21adc82d0faa0aec3c243519a2a323c1cc8b0313e62c3c582802708be0d5436086531c0a2afc3ff8c9d1a92) (ReplayFast.packedGroup 6 0x1241c3806d067a0e2c3d58885113e09b43b688c30fa9227e162826d0972227a461c3651ded221619e8885049e01241c587ab116731e4136489f86ca175410c4885867a221444cc18b111321743d64885871601223bac263193101b6036813d00920e2c1c3806d067a1eac3ba8e63034a227a3bac04907160cf43d5804906c60e2c3ba85e090bf0ea44f6481185861ebe1d485d480db01b416c47ab94822d4c1ef8b4c8edb0ea453645d5874207961d180451ca901b6024806d06c603261b2821880db01241ac850307160e1c19e8239041a083c036824f05a617545d081e51e1203240ce889e8bc328045ad8a85138e251c59c40c993862cdc01d80c88bb32d8c5458b3f139a251c50340c9969e29045a98b4113fa2a0457f845d019116164cf89d9148e28f44a38a2480db083c10680490a060e2c1c3833d047201b40c5885d17421d446b586df0b0a16e63d784230f55008e2dc8023005227a22dcca29004a27720b4c16910bd16165a689c7016a280220ccb55148a0f645af433d826a0cf21decaa304a10cf60248363077a0124019847509e2140c1c3838b01de161475585e102ea0c3c167849901e2106450480130b7217641d4833c8bc3012423a838b077a0e1c28180ef0b0a00c41fb85e11bc6055453445e197460e8c11c806d04f61f9c24e8a0b0bc2230a2c2c3bd05b1134e4e689c707a227121dec04906c604d4024849909e2140c1c38033071611d40788013019e0d9410c81d710b6239c162833d1a2a39541d0433d84da09ea165c9c315022cdc7208b4e84f72d4c5a683d1169501b626989ba80930124036821306b9057653982d0812316146eb404182f605d4020406d809201b413d809100620b2c46540918a0609ec048806d80920d74024827b00da05741de85010a0601bc03485b305a620446848bb7124e0cf213dc04904f60d7609e803084f709ec024806d0a022de4030806f0c4e254c655895906ba034442a8898877b08345cd427b8a0201b4024806b04720e2409e8031041a018403483bd04f61f321dec23911b90576024813d02b90d76313862b117d0576024850100da2084018820d06ba244c0248031041a1404036806b10420d7429086270c560ff42c688bf047209b4459406d809201b40ae813d00620b243b6820d0a060e3c442834506623a0c278850107fa0ef4464888906a122161c78251010a32ac1fe83bd9e7e2a820aec06d0eda012409e803100d201840ae8315155505760248503027a00c403682c900d20184106815c80db1db41de85b316f2012409e8031041a0ef452a8dd70b6616e43b6806900c207d4280850304720e240368433110a23761278954910b22140cf887f8cea1cda036c5b30b1a08e423c806d17890ef6024813d0062083428084f105a632cc2458ab51bad05761c4850107fa10cc79f8dd7077a05723b6c049027a00c4034876d059221fc46e8d5112a6187437b487f9bc201223b6c049027a00c403481f5047221fc2d98d510eda01ac1c488ed87421f3243fc049027a00c4034820d09e2140443f48e78c9e0ff447f83f4917f04c401788071aa2034c2ac487f85a632cc504476d8fc2196454b472593c20e9a37bc94f07f917461eb8a828b9f28944028a3a84fb0ccc13e415d82ba107a263c1b1100d12b659884818cb22a1a1e5c543079509ee290827a8797157c0e743bf94aa090a13dc6270a3a094413d83a31c9a055c4f0435d80d21c940838227195501b642d88fb123a230449489ef11d901ae036806b00610bbe78882d085d30d14327428185d20bbc2e88280868f2a2c56781f9139909d652f82d281032d4c59583d51695012605f836b0b760124617848312ae11bc2408bcb04ea0cc42d28347026a0d7418a89a5118a351c1288c1d01010d761b580490b76255c5e587d5180e0d743ba8a1a86bb11bc1c4859f04d909fe789827e868f0cc416a83fd1a46322473683bf0e660c245fe834707960d7443f88e686bb03bc01a89e10faa09b4603432183360fd2024c2750662140c1b5846f03ea0af416482c7041e129c2b483fd00920d1418a84f11bae0d742e7896c80930ff4237825109960d7419081c507fa12b401a8d4718ba012444244ad81be22fa190c2510996115c08380ef006a0c84114810b002e0fd477f876c8643094426584570ad208e413e86f70eea10cc5094275817e0dac23785bb0a06193c13a888f1796120419083f9026a30bc4bb8483081b1ecc256432187fa0b5c48b8d23081a297a13ac36b0b76140c11c820f094e09d4127856909e2375c55a813b026a04ac1618035064225541c48e631c6e3c2477f8e5686430c845598b7884eb0dac253820f0b76140c23782510996115c55c8ab5027604d40958275134a31a40404275806a15a450f825104ea131c1148157002e3bfc1364abf9b16393255cc4a708ae083c2dd8d010ad22ad409a8ab784da287a55ac3fd184a0b4a2e7c3890866173c1de8e2f03592ace23783890866057c78a841e95631964460416982d205ac4ee427b9b16021413d4a2f8bd217d477d4a2d945a28ba412c775141510ee416882b0f5a339c40d832b028a1d4c0db8785102a20bc412857301ee170c21d8c0e8e4b1c94083826998c609a2555c1c511092aa63b484230ec922fe4168753102a1e1445f882e954b0af47304aa3831230ec0404aa1820e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0248d3d044a14042788239077a36045bc850d07121f343b68794877b0ebc031822502660ebc465434d96aa0f545af4225875e018c4d7833d113e0ebc2858b79075e018c4d7833d00de0874278871f094e0944285838f042a04bc09284f7077a089439781f2844b089468a834c877b104c1de44f78a0213c44428cb3157a0a821d7c4fd09ee012419e83871ca20ebc32580ef07160d3c0ce83a3086913de27b8807113113de423880709ee08e41fd80ef12a6216425183631bae2e945d1825100623b7c37187d515f20aa4469826d111609dc45683a690b30fec4238031109b34a43ea4847913e0fec4a980ef0972126c4ce8807071e2e8c10e825100c201a44ac83a7129637ea403c807097208e427b838907160da43ea87cd0eda234a403c49b09ee0e2c1c4823911d91f661308bc289ef13dc27684b30fa73aac3cb47d18712107c21941bd8552037c42389a70379016e6d8854d1dc20aa41c5805a85f31f443ec82f90fa51fbe790882e89e70cd427940d98f1a03623dbc0ab07451d261858cce8e8f0c346bc46c79a261eda323c1a51ae118be03580be84cb133c132432380220c8a2eac33317dd13ce32284f287631e341d841379ade04da06cc0d919f5142e0318503135e0e241c5850b086617541d488d9069b07d46b5826d0699175603185030a1610cc1c58389135e193c19e806f0a0213c41fc8251043a0854317871f03ae11e40ac885b0baa04e473487470e91175672685d504ee1b7a285c0630a0626bc327833d00de070447f850b024a03ac0bb83890a0213c4128821d042a075c363885b0c8e3b3a3a8c4d11d1a193c62746c7924e1b1c2ea405b84da016a285c337109a23fa209c06f03822e943a8818903c23bfc20945098a12142c224475198b62e9436243a5874a2022363c4f10d8e10e40f38dd68e3f11bc0d4471192a61a92120c24114f51ace64385cb19fa1a92323ccb30d8e0a840f38a5314c1025625380948c5f129c1b542bb81121d5a08dc2bb0235131e5c28805155d130e4ed816c886b21743df87aa87ff09bc60a81a5188d091e54088051655090658a824713ed024674a84d11b71023e4b9821480c7023c1ff82d504820cc404883fd0b1218bc21a84ff13b6239432380631a460e643598c89002a130c5c886a506d627bc1c3876c886b18bc2638091086918be04783ff05aa131c077809107120e2c317842b156e0ff43b68399191118be1c5891f0adf00c41b544c7811e0ffc16a8241066202440e283fd021a1624263818b17461c440d883f518b2134432386b2898f0e24218842d09a2131c62c8d22898f07144628d4703060e8c0a886a513dd0ffe1208ec1012209041ff8c35086b13444b68475070e383c2cf89ee87ff09041c4838b13da30d40778ab6869b2df44028a9c8483024404782d91bb22c0453b87f5048e27ca0b4ccdd0311039e3f08805152d023e073808f071637bc24c83fd01de2e8c5d280d107ea348c0c486250c5618bc0e28859113d023e073808f01dd0256106848a811f023c21889b713b602445d18c23012a0b4c3fa816915bd0256047843118462e944db809103ea090404a87891e5234541368812812b02547944241811e10c46118cdb07fa1c7c3c488e682d326c4794408f81ce023c67c8168811f05a404884d101ce07d41a682bd0ade254c1fe824107fe023a120c1c506622e8c1c784c709923c341b5408f89a20e242168c59086a0904047434d85a60d342658f0d12a634340ef8a3901a6201c519434d85a60cd432783fd0b123a64237834c87ff3b54352434d86d60834470416981ce03bc0b4809109a2039c1c784c907fa254c1ff8c3909aa244c68a856f1c5905a604884d101ce07d41c4817d085a0ff44a98c5902d215bc1a68435886a09b21a6c08f04821a945cf834d0f12204a047c7f91aba023a0b4c3fd17ae03bc216839881cf1d441c583870316039c4ed83a104da05a43d640e78ea20e2c0c583fd070e024423a84d102da3a34707859f0fde227c15e882d04da339c12080e693df09b412087f48fdf193c44f82d3066a326a073c82d0ff21de43cd87ef1aba039a0b4c169143927b61d1819d0742187c1a6475196f207d41c4875113d31eb42e789dd81ca1e123a8cd4707462ada1a5c6d50e721d44526409186960ff44ee8def0932033c083809107e927761a5838b1131271606783f4869701241a582390dc50d2e1a58049057230d4077434b869600c4465c0490a021fa646587d48f032c0c4f98adb13722c4c3f48b08869701243c08349033a0d2c30f83a7156d1e0602489c506d2085401a8780938b012410e821700d21e063c087891b011e060fa80490472079c6eb87810872249c136407f80fe0a824ddc4cb172e33024d2cd011c620e8a4bbc2c71885251e5458b25048e281a120c2411a222832132c2651c61245e703856f020221e2489c1df175909064f48a7504822a7203dcad115de2db403d8b6a8b07114c2c18e4691ff07047838c5d1a42019c6f848c98c3a2322473cb0d16260f6c58148dd806234a2465cd291722234a461ccb308ae215425381e7091522164428cf31c3a33d4312862b099612c452f489f86c60d9410e488599e6077c1138215054601a45db451d8a3a0e82043c151010d1afe19a82911119008e0118b4d14822d4c4fe8a8102ce38246b286be867b) (q (ReplayFast.packedGroup 6 0xb2404a85b30046134403781f500c2345449387f5195634344f8831f01b21cdc7018351152d025627c804904760b240118241063e0c9c02d82130b6638a466b8da300de13d404a88bf16f21cdc675842d078e035c5ed83b0848308ec024805b042616cc0118cd71b4607d404a88bf0fea09044a383e10b9d08ee024805b00de0ff20fec9bb13e1027624a8dab0139025627a8f170f16025202dc049198e016a0b8c23b11ed016e02d847302e20fe42b585470a960c8401181fd00b611cc2b5854b0a8e2e542fa860305f201220b8c3fd022204d401181fd00b611cc2b5854b195e01240fa836b041e3a4c3ed8a93133e28ec73f80211afd016e02d82c30c0e05c409a8b7882e30b0c0b8805b00920b4c19a83fd0b122f241b5820f156a225a161c05b03fa01240fa802300c604d4277836b041e154c03089a513e225520b8c05b03fa01241638c2300c6181c4b6406184da091a02dc05b0046018418f833303fa193c74a84d100920b8c16183f90b1605c474c42e380b607f432782e302e311bc1b5406183fa016c0118e9509a2012403182c307f20dac2588f0d112e383c030875080b707f401184d1009207d4163806305d20dac2588f0d112e3a3426481710742016a174c023009207f419882c700c60ba41fe8e0306d612c474c83ef0e6d0d464028db30fc2312451642e3804607f45ca8e0f0a0a3a34171433d89de25ba190cab507fa0b4c14983f485f30b1c1a7832107f90b8e0fe802300c60b4c35f8978857f1d6441d883c84fb0c0c65f41fd9dba01220f1c27d126501862648060809301242dd804907f615ba0dec3db079e2d6203fcc7b1bea09aa024c35d037a11cc02480230df60dac4478bcb00fe05720dec35d009206f430f86270c6624ac1b541bd83c601240de813507f20dac6178bcb090607f43038b7883fb331420641bd83c6012403182d905aa17f42f883310379078e0248023123e0daa0dece8f03590126024852f06ba0daa024c0490ad2180c0de404989f201220dec6450a76127c27982d1198a0b52063c131006101261ae836b0a5e127c23781bd004604ec09580c70092078c4c882d083c7008c0de836b093e04ec0638049026a04ac1fc852f0a620cc415f81fd176232ec4908a1f03c61f520fec52f0a62127c2378023064a345c0fe8eb908ae153c2a882e3196e0d42171c32503fa16641ba85d5034a37745ff8dc2809314bc298846f00920afc14a8ec6809314bc29881f112061b0c00880490d49031e0de813502560dac297849f08de261c1688991066a14bc298846f018e21fc22b41e390ea3064518873716f20f8433a8d9d06b506f61b5846f093e14c429782d507fa06f40868990837b11bc0eb84e7018e216c3948456818f075c42d84cb111a0a54361407f8662031c48f404985aa07c4005801301520b8c50b40238a06008c024889f004606f416484fd0b660cf2030c85b1202243a02dc26d0fde131a024c05b09fa01241278c7904721f32024c4fd00fe0e24011805b037a12e4024821703ae216c10e806900de018411c81e30b5622f447e83cd03e60df439341e383ea26745bc8a1301de354446b87ee80ff016c01181bd097213f4024821d00d2018410b824f0472078c45e88fd0a9a01fc0f941e3893623b20dec569037a008c0fa8239113e078c52d41bd89fa008c2b4833d058e13f4024836300b6008c1b28219070e0cf418a8309057a1ebc21d40238a06008a09cc2690271008e0de802300b6093c1b1836905f2104c1fd84a30b5e168c2da87d509e211bc127823911a6105c3848781055222cc64c8e470016387c6f68736882f13c41278315082e13b663c843584da1c2220bcc05033203bc469846f1882391c70f83518fa20d42209c1bd00b6093c01182f908de0da43f442f986d20d8c23784ed093e14c429780070d862b045308c7b03562eca0dec503037a00c41fd82f8877b1db4136434b969e2a041028b0885f306f401883651bd608e453c81e39aba20ba0dec84d0047008c27e83630091008e02d802309f606f2011c1e31bd613f4024838703c6016c1278239067a0afc1c58135027a008c3ea41e383660d8c27e805b03c60c546e6833c8047312c42f826d0045078e0d9838b006220943ea41bd862e180c19e41b389fa012202dc50300b503c66d08eab0a3d01b61a981f280b7016c0d984b9077a03c419b806d03c6085c6eb854904a2098c44e41b38ad201b2078c05b00da15a425c89a308e62fe447e8db109fa0ef42d5821d042e018403481d703e6216c21c8927036501fe2bf807e80b7016c6f5806c80b70be41de84fd00da11cc01889a3130615a46d888fd17f23b7c2a6805b070e0e2c1ac8417075209441138add05521b540de80f100262aa40f88a1b0fce2dd20dec18b0695016e03682f909fa0ef402d82510ad236c42a685491dbe0cdc44e85af04c63b840de405b806200d41de803100da15a42d78d2905f20cdc6d88549113a14842a68edf134611cc5fc84fd04720944113826315ba016c0c5868285f301b46f583bd09fa01b401885691b6223f476f854d0b0607b415488d316020be43a1821f1861078e25381e3042d0ef669c806c875f17845a642258c6e178a036c50309fa01b20b9c0f11aa22712036c3bd06ca0ebc031838b070e089428087e900da04d40b98c650c3e0e8421a43bd875e) (ReplayFast.packedGroup 6 0x216c4e8891c8127230404688a10052024c42d8183123a11f40648915050a23c42a183df12320e2c49186c70d1a0e1448340c9811a0f64450408d91821b1c046818302e223cc049885b03ae0cd4198813501920b5a046c85b03062474441858d011905c60b8891d03070d8c049417186660cd40c188f11ada12341538170833f18bc2d2418390b607fc24682a70126075c19a828911060d9410d88631816360c3a2417182e224a2049c0930d8e216c46081fb0d9905c61478d98812705c438688fb0666067c0d3833711ee238c6c58907012633041188923110612f4232824d0fd2093419983310c6623042a983b1060a0bfa049c3370666362c48388fb0472060c441802700ee07dc0b180930cda1a5c47d86330fc107de0d988f70306216c47986b10f4a23c20c1c183036706cc12c41838472060c3a5888283070cdc1998d8b120e23ec44188c103ee11b42a941718ff2087c386819f034e220c0b8818304a21e8a3fcc21f0e1a23ec319817115611fa60c187a38f361d2e3d188a08e1b1d2c48e88a111f60f841ee89290e1a35cc48c47e197a623023a5c6330e9519f6242867c8c8319043fe42098b2208246e045d589f217523edc39f07251f664f083a28fa3281405a8b508f9b1d3c02887c6809b013444047c18aba365a3ddc5bb1c511e8e0b288f68dbf30e426a86df19a9097e287825e8cbf04f41b045338076197a217c42f1cd904de31781368143028463841af835e14ca359c23905ed12c628184b08b330c344924555808a1f62191c00d0645135e56f8a4e896310ac35943cb88d60f2a248c47309210d1e3e08e048613115c1bf84d682d307040b441c7896214dc5c584b10c9a14e45f68347130e0c240e38253025618c21a3c363096219342aa87f51716261c3dd85390a221f547648c410f461d840e383310ad2215c095813518320d1c2cc83e114623a223ddc4b10e611e8e6bb87f50962261c6bb830d0c9a14e45f68e4f149d1e860198bb8896312c45c5864d012a14ea258c52f096215543ea44b190ae193476485551896250c29d41a9896206a2291c4c50a451e3e4e480b5169d1d460e08f088e870e1c1d0473b88e6008c2824423893a108c554884107562122394c06b0045197e03b801b016a016432f458188c214ac5e0887284ff2fec13f858113311c7e0c587a08e1b22841eb89148ddb37ec1c746e3834a06740c246cb9a863c221afc18b0f350166365865300760e6c02c835e8da306ac1508df48217042c12046af9722223c35746cd8cb223ea319c1f510ea031c0fb4303950a28041258b5c85fb18bc01141e788ae079c3ca40c38c66187c315852f1e15028605080c285eb0bf441187f905ea207217ec5db1abe0bf418188188d7f1c943f34157861e055a299c07d0a651a761d082650745023601281fb011910de19584368d2b2fc439a44178c4a18741a984168b8b0cac21284378b8a10dc37646839d6621143614361841a00c20e9c46b003e080c0e9409b9b8236ac6e383610136366a32ac4731d1a05b42d68b948c9f11841038545115d18de2bf80da8c1f19b45f144e188ca138204ac03706c60252305c1ad113a33a45fc45e38a06162c748843107260c6c5d184770d3a21444c28255074e37ea2eac3bf0a69169601182588b170c6c21d45878a063742225ce651e7507e601c81f9089515be6c88184879f0f3c0d0434d9a9e31642e38608837b2a5c0de834c8abf085c0184553804a1a54241454f804a007c4cb45339a0a09940d6451f83ea2372285c46b0abe074a280cd690e1a36b2038c02f00e2048436244fb864a3c9418f44e98c8a11c42f484e90a5e25ec36644f78c223414751410f8caa043a157c5bd055e14ca279c5c119c5030e6408031018513c67528a5c89cf169478644e58f763762263c57d129d128e30f860e8427084c0634495841a031a148c1ad05222242241c02503a1112e00f8d7c887b03f411a823318c621e221dc4310315109e1c584c283e7277c0f940dd834a037220bc29503d9104e4f18997040e280a206c4310c210fc661e87a2867b17f42f8833c87df2d3c54089c30f8a2cda1f2c9dd0f590f3e1f8843c83bb11f40ee43ad8b5e0eb21e6c17512fd0efe30f86270c150a7614e858719510ec62338c9111d50dd638b8bd113e10d6e3018b9486a322ac5eb42f99e460872174c2f71e710b8e22588b485873024306424191920fd211dc9bb1c1d07661f08b6e81c7189430d80e2836b26ac544845b150d02ee1988427017638ea030c86900c206ec3ac40dd835603744f040e7836a1cea06cc6c70eb902de0ec87c680c321a43c7405b832a02da024c09500c2012402d820d00de008c1fb823b00c20fdc02d809507ca0124034820d00de07d4011806301b209b468a89271a1a09045bc8d5101cd0906303882f1aba262211dc473172a1bec2b586030bea28d42a3823a812b0184024805b0426027429283e5041a07d404a423b8a960be204ecc6114f61184598409584760254706868f0d22194c32b809d16762fd45664095812a2a1a11dcb2715862fd436887051b562cc206ccac916562a0459b898b1c19035e6a98a86812b29f453584e51b55018604a80490476016c106821300de07d42d385b300c2163406b826d09fe1d2c1df862710aa22fc5bc843113d1035e5a788d5166d0186024805b0476))) (q (ReplayFast.packedGroup 6 0x161c61181ab00fa3b9c3f480e901b101f603e86a481b306ac054831300e205e406085fd09421b342f8817502f6031c61187e901d6318c39587730d3e1432054c071018e03042c38179021e03640d58c2313e22e8c79b84cb00fa38c42fd86a504c202a45698cb901a6078c7788dd8821f054c1ba40d9818e05e403880c118463cdc34680d9033605f44db82a91bb23bc406d8c291bcd03663468189036206842f785fb0b6e0fcc6c9810f07f901c606c80c1018e161c0bc862f18460c4c0bd81750246068403881010e222bd477340718c4e187c33f81391dce1a94660801100e206be46987d482731a34154412382f205d40bd86270c3e18ac06380c10b0e308c0d5826503d23b9c15182a90a1a03a407580db13c204e2063c1791846031c315861f0c4e048c189817b030205d40d781ab03d204d40d5862b059e0a9406987331bde06f20f4c2670e5506be0bc817b018218bc1e681b11bde0122091c0c701b310c44ed40c7818213fc61180c705b2190c0bc82cf1bce173425080c10afe16dc3668587058603641ff81fc81b307a40fe40c7826a05e2060c58702f2308c14c840d062605ec0c088370182293c06383cd01d203ac0918c6301b1031e16782d91bce190c3d18293035d03060bc840d03020a6406385870c5e1d343e180c100a204d43bc4299881a161c3fa817903021ed40ba817b0626161c6118a4f128230e414c80db06c60e5214ccdd90a1a040448588bb01521b120bcc587184610ec3bf817905320a7421885810c8a190c4478a4f1282135c2b74581853a10c441b82990b0e1dfc21d8313184618244668a4f128217cc3d184f7038200542c087e88be7233452789410f46135e0e08dd8853b05e421d860706c62de214cc17918463c6421881c10b0e05e43bf843b0c5e06141b181510092293c68284f70ade2fac4474179887605e42fe877f0bfe135a0bcc7d50efe10ec189858705fe05e45da8a4f1d8a31cc303829907be282a14cc0310086019c3a841798efe17cc17f843b0626161c14c88190c4a15fc14a829b105a147c69481c1053a1ff4189873504c21a940bc8608903310ec3bf86b10d9a135e181896107be1dea14cc2990b0206b426b801519c917ce2c388190876181c2f9877f0626308c40e8807176a3b141ef8c72903b23345228a8516be28041ec823d16aa2b9c3998bdb176a070404684e5161920663e585f388760c4c2c38819103a17cc2e48822835f189473881af04dd208e3bf843b0b0e308c527856f038202341548940903b161c21d8313103210c430448198be21b34244880785fe1f52244c443091207c44228dfc8eff161c3fa40b181620fec3bf40bd952a02f4749464f95022d3c59b864f13851ffe28b85831536001a3fecee701ae16447588e768ff30bd479c46d18da2184c33e440f88e2150c22b424d9bf21534497824d1bda0c4c6f543cf881e0f3a3f4c2a9111637623f0c9410daa2c444dc8a7708ce2fcc01d8b04892701dc02c433381d603a45698cdb122e01f421e42278b22124c47c40fd98c6089c07e406580ca017419940fd81fa06823eec36304360da400347cb886220da33fc6630cfd190612f8c0d0c811f2611c86df1739106661c8392860b10641828a4307a2292a3d2c8df003e28523d1c7351a090c1620c83d307be2d62060c305138d00a601480c08d2b00a434a40418052010239ac0290e69182e014860a8cab00a432a44e78052139a274c02909d10cf6014833c852300a414843cd80520f3217cc02905f11e76014891a8f1b00a44954783805228ba3afc02912591d760148962894300a42504201805208023a5c0290f391d1601488388e5700a43c1466b805219aa2b6c0290ad91c6e0148e6882f300a40bc470d80523a62071c02901c50eee01483ba8df300a474d46cd80522f22363c02912dd159e01485668d6300a4676468d80522ea2094c02902511a060148e128cff00a46e445ad805216b233ac029178919c60148e3a8ccf00a44be4663805223ba31ac029113918ce014888c8b7300a444345b7805221b22d4c02910cd1696014875c8b3b00a4395458180521c6a2a8c0290ce9150e01486668a0300a433144d5805218d2096c0290259134e01485b6899f00a469944a580521542220c02908811006014840086df00a41b742438052090a11fc029047d088e0148222836300a40d841ad805206b20d0c0290341119603587fe879f00a41e743b18e4e115a1a6c84b0b710cde0148864866b189469d4333805207044b443318052133c10043058842273426983df07b6267c4de836300660c14321828f139226e4694821d0b221f2a182c6090b960d3217fcc4b03ea00c409e8a5085df07d41ae42d787f21e3216ac2d1038e0b52147c1351aa10a26014846f0b521674252888d1b423a62142c2fd123d093649787dd1bd908ae68a84d50d39086e28a8d150ebd07ee2c08ccb11d5047e0fd8804822f14ac3e4405b836e047c33f86810cee19c402d811683ff293c5a889fd15022b940fbc02508ce14020d3c033072d060e3038ec082e308ac11486f88193225c24d409388ce11845b0408d83820714167402982e223cc19a83310052163417788c10052060c48e84610b1a05c4479885b03ae0cd4198886304320b5c088893c805305c44798093125200a42d8882c8053023445088c10052) (q (ReplayFast.packedGroup 6 0x15840908135015632a41b1895f1dc50196020805d0bd217d40d686330c0618040c5812719b637e45d284731846115c44b8487042e34d40328d62824f010402e86030c022e940c584730b0e18bc26581271a3904b6020805d08e6180c30085870c5e062c5d289f11746043c26581a1024f0704093854d174e034c6008491196637bc24380490545049e02e84cb0b0e2b4c4a982348003000429641238002197205cc0010171036e00086fc81b3000434240d58002065a063c0010d0d030600086fe811717e42f681ac80bb1dfc06a84310182161c020808b00ba00545278c3903162ebc2fc85ed154e150c31a856b08ee02f202ec08b018201740208c2301b22e742fc85ed00fa06b406380db17f2158c0918eeb0522083451a41238f1216241fe40db889a182a06cc08b0182161c02082350b9218d4674408b81162b4a06ac0d500820364107820d01b611dc1b5412187ea0ff206dcc2300ba010406a80d90b660b4c14a856b0a960c8206cc0d500ba01040608c2301b208640348ded146a158c2d0848b0485036621880c100ba01046118471094e15b437d8ce90e8a0b4c2fc8ba51e4d03563bf871700ba254c2c380410182308c18985f90bda05ec0d6807d149e031c10b8bab036232aa063c21d043216b454740c188620e5c1b1805d018e030421884a3072e37bc3ed84408183031c290858701aa03042178da50e65035602080c701aa146475e85210b0e017406c8e2708750366020854d0c56336c141800f002a1bda06ac0c70a42161c060cad31c9e0302063c4311b4a161c31780c7072614dc61c8a4f1011031e2188da50b0e176c0b18393187207fa055c1350266087202ec43100ba161c0c581c1008204e41668ce90ade0302052c4b70431017609a805c811f070439a843c80bb03ac2188041049a2b4c0e0858700ba17e42f68175011e293c052807d1c9e2f6c0908eba814b085c10e8bab0259023e02e80410bda17e4047862b00fa38d2047c05d02ea01042f685f901d610c412681c10b0e308c65481ad00de07d410e82f908e2146c078808e80bb03ac2188041049a07d42c38c2319b205a438b8ca900ba08742d7808f92be1f8203ec23f0e89019610c81270262295c032821880833a44218804080e3336c68684cb0666254a020c0ab00e2227c5bc80d900fa02ac03880d501b6330405285fd02ea05ec2f88041042e0874340866306a600bc747863309fe322c1d8404188de02940bd817500fa036c66080d5015601c425c808f0c56322c063804110f60be2063ccb9018e126401989671b7d031e0bd8175071e0e7c22081a1195626d417c408f814a1b3403885f102f605d42fe807d01563a3c340808e814b035405280ab00e218bc4db89db018e018c07480eb0e49036e052807d0c5e036a06ac62f00fa029406a80db8b9a336c189860d09962a8c0e0806281ab01f4660862f014a02ac03889ef011e13bc2fe817502f617c43af8e8f0d0102960388645096e39246f4407d8b0e036c06a8431015601c403e88370246029413541238862036c03e841881b703540e0843102a6336c189822d01b6061c4eb8cb880fb01f409180d50862276c0a7817501d203ac631868c829f10c406a80ab00e204e60e08185119a06940328790824703540558071182a029630981e103560294037883080fb03540e08431099601f468e8d910d1a061206ac431015601c42c380d50c3e148406d812319e6077c61c8baf042e08541b386ec824702ac06a8071024612e424d41238156035461187890a42145c31783b281ab10c403880d502463a145f5412389f2035206dc5cd1271035606a843101b302ac038889f072d035606a80d909fe0cf41fe40d981aa1a7c36640d5815610c4038862f0c2226dc03180c78972036a055c431018e0364189831b027203540558071184620dc0918185034a10643094123833a070470d826e818f05e40e0862f018e036418d81390156048c2188397072620dc0c281c3029e20241ac872482f310c406c80d518460b4c063831b02720c4c03887b5106e18bc2ed8163072e0e4c61c81c303fe20241bd835706b21c9446183c106e104e606c80c70c5e02ac30380490f560e1c13683590f6e3c240ce83a2818f13e406380d900e2392435882b50a690366055843a81ab036403880d5058a18bc27c812304da01241b283870f5e0862091c43101561eaa06cc4b900e103563e5840d01aa03642f185a7015619d42e586b102461b8c30941238c8613dc00a85b9060903563e580d90bc6190c06a8675060e030206cc0ab08622de206ac5cd1c65031e21887b48157308c09a80c705a602ac24c8a6e815702ac63540c7815610c409a8e91072e37bc00a84f70183293c3fa40ab815202ac31785e300660e2c27c84ef070e03040638d1d0382018c30689530ff5030601985e300e207d431781630182031c4ed89f10749031e0bd83cd005102ae0548475071600cc2f180710c5e308c27c84ef070e2e8c18985fd0be201f40638c8b015614744f08cb912ce03546df866704e9031e03e81f502c609b4060c93516a62a044fe8b4108d6154a054c62f009101c62c387f50182161c0bc8c23018e01c4054831302f605d42fe85f10d9a128406c81a107e61a3409186a519760a6c34a41239dce184c39584e481b302a4189807102f203042fe84a1018e) (ReplayFast.packedGroup 6 0x2d2c50f83f91bc501b628186070206310c218838b071213e4317805900da066c44b810f03ea39cc79c8101075207920cdc19b19e201bc1b5419b83ea0adc17f885f057d01b60818431071213e4281862f0c0e17ec2f78c4307f6210c1d487b700da0e8c34e82fb034a0fc2087c3fb12ad040e3038ec100b2043c08182a8821f13e427f84ef0c5e181c3008a6500c5040e303862f09f2180425c806280b3181c300805907162c0c5808b1313e62dec69786c90d32257453b41018f7e202418082be80b3181c1b4862f00461b5479b874c808f19ec3dc4029890a011c02c84b703e20a5c0868287005214f40d5819b14ee2bec1b18b03021e133c6d787b11615016629e848500b216bc081857880b30d8c014853d1b0100a6242804703463264080853d005206ac63d80cf1bde07c4232805903b213f41c88ead18de0e5a0ecc485008e326429e81ab18f607c414d89e514ce088a02cc073010a2c1c4dc8a7716062c1400f846d06aa201436080590e1100a608081a3005214f402380cf1bde12140f88297021a07642378941089e312422c8019050e07fc5488a99151a1ec41aa41ff83aa1c3c3478b6710a62dc20ecc101034614f402380cf1bde12140f88297021a1abc2d78a7716062c4c1ea870f16163b9c3ba81fe805304040d5819b0051068e29e810394ee07d41b18f328203049424284e3042214f408181a30336040417c8a37096e32041b18d1504da07645bb41038a7a066c08181ab024a133c1b18d4483ff312438d85b512ad07f60ba817b034107e63c482d3146d017602e89fc83ef034c6f741e3849629fa0f0c3c916b5030637580c082ff092c0bf41df817e0bf402484d11c1e1c341c3859f0afa159c404849d1086157476241c99a2a2afa0d6c7610061066636d8dc680eb01d4236823d0c41065e2fa81ac8313081c0fd418790c20e6c36c86ce817703bc52540a18a76025429c401383ea1d840188013189616ec0fa87610062234a016c7ef1415004e00981f50c96061c1a180a1005a010443b40a18176061c2dd8013068607d43b0864b03120d4c33a8521128602840fa8031032d06260d281a30c4e1e8c30940bb83ea192c009818706861d8401885bb0cfe19c431380bb031233fc0cb85bb0a7506260098187068607d4325867f0bae0c341858761006216ec3f78188830f07d400987610062192c6c48c051a5206640ce8c41030e07241708c7b09d9061e0fa8761006234a43258d8919fe061a0e4cc410392189c17286c28393392c19b401383ea078417f80130c960d3c0e487610062077c4a18a9b19fe065a0efc64b03ea07841a781c9033a1d8401883a703bd004e00981e18b763b7a009c64b069e06640fa82ff03c207b40f584510022004c119828083c307d417f864b069e07240cc8761006223d468a81e103e2004c1408e8103bd078668a81f505fe192c1a781c90ec200c424381df9c52065e1368a26831310cc505402d83da19c41738442804f009c010802d1329061e259843482ff02d4233848317e61a5c002860e80c30a9c0308f25057101860c482a71e4a061401b80410c92061c26c819703be11542278bbb0a9a152403081e1111623340bf8421085a0bcc40f88290bce20ba0f0c4a90c920a9c09341df854e06141224197854e06140c484a9043a00bc3248da3048a254c21c81268313061429b82a7031219247928185055215fc5bf879708e615fc3cb8da3048a37942a6858283130a9c7928dd8830f14dc0c2c4b3054e3c9425b8dd882f30d8c003416f81f2198206cc16f01b105a628a86f282a3137413e414f951627340fc8ace827322dc5ee407d806a01f40774105878e305c3a58013020a274c152412d8046095a094c7491135045e3c9876e821f2c4c1f08a36811739b470a407d8d1a04a401a407186f6167a032c86f0ad501760b38a40808301f4038805d0b0e01043178c2301160c4c0328dcd0a6e00c469481171bb22c2408787e71dd633fc11741178ac615841008ebd10421f9c7278a210f8d019661180410b0e0174038807d1b9a022c2f685f9062600c42ed816308e216bc2698dd906c612ec0038539176a293c032408b9846010402e807d1b9a00c403885870c5e022c6ec8249025a26e2087cb111a522c3c29b81168117017403e8031184601046e685af109901f603e843b0082181403e81c100e2161c3bf8a4f0ade0cc4674407d8862161c09280eb01d207040388041049a01f404580f18e2e1fd2045c07100ba161c020862f18460bcc2fc85ed011605d40f4850717b609a41528a4f01621fcc3a780b706761fb203ec0eb00820934569858700ba049407481c100e21874312862b19b201f40ba81a118c61cac2d282ff149e1f1a038c07103820104301860100ba161c611818b031230ec0a8810f1bf21a94058813505ba1fc2038c0410c0617a42fa860100ba161c611818b174a03c416782d91bce2dfc2b08c931b42364c03889d31bf234d2078c0410c0618040c5805d08e617a42fa85870c16254c26281390b5e03c428f8d0d13e21f0a09cc0410c0601742c38c230262376428f8f370f8504c62f485f509d21e32096c7cd0ef901964f98a77162207dc56d405d808201742fa85e908e60194315860a824f085c10e804300d90196020805d0c0618040c5812719b637e45d2812d03ea161c61180650a96)))) (q (q (ReplayFast.packedGroup 6 0x13d43ca41819dce1fd2094c175030201fc0e0862902521e720ecc07f038a03fc07480eb024a07040ba81a118c632044f084510f3a13ac0ec836303b7017417f87e683b3071407f818102ea010422884c9089a10744d184550205071609280e901d6132c04740ff807207041a489f100fe02c40208b0105ea0fec4fa8d67162501fe05584b71902049407f807f025b09b402e407f824a03a407581c1190227841d3868d0b5210fc318807f025a1fd207fc0ff0d89069e22781a6837b12dc10d41b18c360cd20cdc8110ed9034e01b80d282fb2a9410e417b84a21c7a068c3390681033e15384e480ff08e41ba407b8a2e01fa01fc7cf1026201403d402f807e04cc1b4802312a600ba01fc13301dd00be0dc81f5026600bc1b281d9042e010c0bd801701a2033c4b38d51008205f401f819b1a5a2674445864705e225e43fc419b8082010c01f802f002e033c4b381331aa2076403183fd1a460fd4323861d0c4a30fc4bc417d89d613d46d180d30482066c1fe417b802e06c44b38d5101de01040bd817d038a0e3c26486df13e23b3417a878700c21cec0de41d986ca01220dcc1db03b206e41b4836506ba00c466b813307f60fe40ee87b3195107762868d8083b70da41b2835d037200c402e813303b601ac5bc83890779076639481b906ba00c40e38d3d0ec226042fe891f1d2a00c4099836507f2076462981db94a21f520ecc0310f6636f20e9c8c70eaa081426641af88f606ba0dcc47303a606e43948d4a83730da4281803103a606e464082ff00ba02043f341d3806213e46f541b988e6010c018813d0c5a114c0d381f0835f08146c38e5e834f11542a68f2c834739dc4f9419b8c6a1f4a0bcc9fb132e280c4fc8a07082611746d5870310c105861b48178815f06e40df873c80170bf40cf800b0302069a005ccf901de32040118033072e067c00580ef1902008c1298311001e00342158161005e00cc006819b0d1a09843f1823680170bf400680330cd2094c3f187bd0c5e03bc017800d001604d434680af04c2066e10a81ae832f0104077418d872e31bc1c84183893e2342013c027133626b400d89e682cf0e3c1c880590865059632482ae8107350404181a08227312c35f805c81c32de4467873681bb15fc65840d38a2e145471240bb8c2a02ea065c63b067e1792062c8090eda0bfc3e340bf95360e9a05cc0df0842059c1af409b97022a7c1258a0e812f0e843ec80d31b7d01e62cf83a30a96153406e407788ee166a02ec00100ba060c1b180bf00921c24123405d80020d8c71f400180ba29045a78a8108c2060c51389c3166e00ec00e8001076a243446f83ef0f4a1a3c34b86910376038408986530cca195c328809b012e01e403b80b880bb2d3c000818313862a04513801f00ba2c240b28b2b166e03142c88e1680bb2a040b98b5300ba00cc59583db169a229c66f870e818b2d4c23b885080bb0a3c0004039808201b2000cb4b00ba2d4c00083d9148100060c189c3150206345a788df00ba2d4c5a5868f0196031401c8135169601740c6800116a615040fb8aff04e2256c13d813503ee2bfc1538183144e2d3c540846b0716229c5a88b1b19c2177c16f83cb0b1e0b2c3278509051900e602e818d169e2d4c540846b0306270c58481d30d22195c1048b368003060c5138b4f16a62a0423589c3003e1504486847d0072065c019819b14b22c240e98591044e1a3c28585090c721a6c22481dd0b7e136c1458000833700e423e8b53150211ac00f854115fe237c066868f0ca21a6c062844900e6076c4ad84bd0442096c16d823715c9065e0658b52831b01745a58b5306c6032e1ea8b2a80bb01745a581830e12032c1b182468197060c4e18a81003e1c245848b4f02ca2cac23b8b37031a1bec57f8bf71c2e065c3d2405d9696060c4e1817314820f5c06583d316562d341b18db7169e27f402e8cdf1502289c45786730d1e1a5c3368937070a2d020cbc2b3114506360c189c3003e163470b4173826a05ca0c1c36503060bbc123418386ca0da40b28b2a82e703bc0208d3882cb0d2c4028a8080bb27f406f805d02ca2d346db8b1a821f18041448b9482072de462c81bc810313fc040810f0206167a087c0810456180c30085610a8e152c08183a303561c7c09a812082070e1c02440818c063b0430184ef020613fc277885508ae063404041038046010411584ff0a9a30c408183a303563cbc3d782f705f5040e011822b1862152c0208601070e1fd43598b1d163d04062438522810317a40cb406d8c5e01240198a59026a18bc024847500460204746816d1c1e19541b2867500c625e41a2806d03be24d43fa40818c5e012423a83630066020409a81f6810304d466b8da302e604d403683fd0f1616cc147855880db04d433a83fc80b318bc30386010a0613bc27f84f9071610c40368e8f030601640fa808100c6079c654827705d101660c1806d1d1e01640808c9f15e904060c184ff09de17bc30385fb00da297c1c484f90a0601643b68a5313e202c2040c4b90c6d01b63038103188610c41c58389085613e427f84ef0a0618bc02c85fb0bde180403685b70d8e1a7c3a58081021e0da41d08843057e040415687990ead043e0878843057e20243df8e77055a0aea087c3a90a3a07cc733880680db040c1c5842b0c0201b45a98b2b07aa) (q (ReplayFast.packedGroup 6 0xb416482c71d523ad4036805d0ad203b41b28179014a05f40088e8118e6253407a402d8152008c036838b064e2222011c4f900270174054862f070e008c009826c804718bc0118655010209b2000c05d0c5e02a4011802d012a139c3c1800104d900b63178023015203140808525005a0e1c1c584f900da23340c58087038e0d0c65e803117b634e402187c2810f0314054838b020213e403686e3070e024431780230316368c46684eb08ea023c32487bb0dae144c0438d0d063e054c43c86e105e1021e05484750022021c39a8a2b12763c9c046408f818a02a41c5810109f201b4371818b119a13ac1c383590c5e008c06b8323002a023c16c40d7818a035c0e082d881af024431780231a1a02a408084f9018a0e2c03685690dc60e1c6d18c9701ae0fe42ce830481af02a408084f90ad20e1c31780230a4a00c43fa804381ae05e2016c101018a02a41ac8387071613e40368da305fe325c016803100861d42080c0c5012218bc01180a908ea0e1c02085051d2a05b4036899306b20e2c08087e708460bfc64e8a0a82031edc36540c5812218bc01180a908ea0d641c3838b0202043c06289f1026e343411d8011002a130417f81130fce21542a684c2821f18bc011810101520e2c27c806d09d602441c3810f069a321c118817a821f1f5405484f900da04041c5809102f618bc0118137141504063ea8101012218bc01180a9070e0bfc087890913a6104c00887f51cb2035a087c62f0046040427c8cbd064d0406048862f004602a41c5810f0fce1efc17f841702021b3474a849d12e210a4505410f8c5e008c054810f0c56187c37c8000821f1d0c05440918122043c1ce80a9071601b428b87bb0ad20ebc2ec83df0b09043e1b280a8812318bc054838707521f9c177862f004602a41c383a90fce0e2c06284750826282c04880410f7e109404487650962035a048c3a91d2a0244664842281af03d406b810f14fe29f40c38a70821f03d4054805d047a0e1c571810f06c62ba2087c23d040e14cc57041078a4e1cb2081c57508fe0fb205fcd1503d6011405f40ff884a20a2076cd670175038e25b862f0046043c1b180e301da225c2a580bc81db12dc25c862f00462e542fa874481c712dc25c862f00462e542fa87450c5e008c25b84b906b62e5407f80ed06c6010407181f50c56225c2a680ef0e5e39cc6548e5504c60bac17440ff86c602a207bc0f7024503c674589c88193113422a84c90b3d02e6497807f1bd9029e2d783fc812f12cc25b87dd178e193416c407d8072025412c403986c612ac04a8039012e0da42dd80b9014e00dc1cb839107fa10cc661866908220e041bf810b1cb601f201cc4f9091a00e204bc48d012e13e401cc44b06c600e204bc1c70b760a9c01b848d012d02e62468037054e010466985bb012f025438b8096814f1b7428b82a7006e123404a87170a721cc432280979002202c3a787c1101900e601c80699e3a2aec12c80f080c7356c05e403981520e2c2d9806306c618bc0118a031ac22b6459080b902d6291c01c879a80c72d6c1b389c700ba2ce41c38063168614cc50040638b6207d4098809505090126295805c807f069c31640178002008c009838906f2134408140138046000402483a30742029c28c80131e1a126c1b5801700d232ac0fa806f0742126c31387b7007e259422f403f8742126c31583a3035600fc7368120807f0e8431583a3035606740d2851d1a2a08ac1508501105a347c01f40178c4e187c0dc878d06d5004e1d080630002012402083a30c0e069463f81668003008c23a83870f6e0e8c1d0822b0b3e029c315861f00c605b41ac8017012e041c653800103360d8c1b282ff04321f52000c023070e0d8c1fe804101de0c7430c831d059200040628013022e31ca04bc7b7002e041c04b83fd06c616f204bc3a300820d9448887a1012d018e011806308ea109a031c023009203fc064889700c60dac03781b881ff113c2688059098503f64c7818f081103ae4ec8a0707c227da074c71901b502de24d816481370c540cf407f80fe026c640802304a501fe04d80e901d6070403f80fd02ea067a03fc0b701fe026c127807f1b160e4a07fc1c1013602dc12c84cb154502de04d8c810046224c04d407f826a026c6cf809b1902008c04d830f04aa0fec02085690136054c03f80e901d607041148cb90802198c469886b04720444589850d02e211640a7409b80fe03a407581c11902049407f81350082026c0a983fb10f215a44f080b70252293c39a85550802234c41688b912c104a62b48d6701622c4a05bc30b1a79026e07f812501d203ac0e0809b0342318c2d28a4f01d201fc092813502aa03ac0e0809b0342318c020831f025206040bb81c50ad2359c05b8ad4838b05540208761063d06066818c9e82ef055407480eb00fe04940e0809b0342318c09a8041063e04a43b08c3f1dca0ac20aac07f024a070407480eb0136068463185a5008204d407f8d3d05ea2c0452780b0813704d40ba8d3d00820bd43fa815502ea05dc02080ff0fde026a07fc04100da07640e280ff00fe03a40758125038205d40d08c63008232044f081811d2a3c343ce81da8303071407f807f01d203ac09281c102ea0684631804107f615a40ee866b03021fd47628d9901ad07760e2807f07f63c940ec81810a1a) (ReplayFast.packedGroup 6 0x1ac32184210c12172c07f87ac808b01741fd804101de005c0358643008a376c05280ad81de005c41583e500c1029602283fb07ee168c2dd8363005a1cdc6c08105147d028640a88291dda209a04bc04100d6005c1fd83f7012e297430880ef0baa171c070838506ae01742cf810a80d700fc03585b3043a2132035c06b0c6a0d94050804107ee0fec46d80ef017901ae2b1856110aa1e2c03540a18ac6158405088550f160292050c5eb0c69025e00b84f0803f007c3a3400b8026002a043c0130969020e009894480f7005c661407186c601fc01f813d01ea248402e80b501d5016616b8736808f04040668046803f000402c88e4802f017400f80130216005c0648112803f0254000805900f601c407a8089140227dc1ed801f140d01ee02087ac80e30bf43fa4061822e291a022c013143100e61978099018d00a61b18369000e12dc24f83f90072011400981ed005200d44a2807b14460fd2022c36306d2001c00984ab093e00d45eb83511a46387c2ab84790a2214e4326837f061220cc1c6810f01ee0f3a01cc36306d2001c00983f90956127c25b83f700722f5c6918e1f0a2214e43268dd88073004c0f687310f1100d6641803700c200d402281c7096e004c3bb822b1cca00e4168890500e1018625b87dc806b00dc0098ca50fba06f4030804300e2115425581690026329404187770a2a021c01a872480e312ac0388182810f0b4413c815c8107004c0058536808b004c04b8536801f12ac24f800f096e16ec16c864d00fa02842888e1f178e25141a182d506c60ff4644810d0105003e2dd84b714de0b52005c4b7010e3c6c1b1800b016212dc1b48007093e12cc0568045001e0e5a058c363001612dc1b48007093e12cc43880ad86c606340f84087893e002c25b836906c619343988087000e07b464c8045021221c40fe875a810f0d8c1cb88a700f9003e011875c801712dc09a87dd00fe1cbc25b836906c604d40038485007e04bc04381ef17c2002c007815f034a0e446fd8c7a801f00fc25b836306d204d4003807f025e021c5f0800b001e00341c88bd5072d002e09a868d021e293c00580b10f01021e24284b70e5e03cc26a80b903de02b4069810f010d020e1c883bb010624c43de81e8822f0f0c02e40cd837e0332016c62f0059005e3178016808f18bc02341138c5e1cea073c62f01cd043e3178554821718bc13641018c5e19ea07bc62f039503d6317875281db18bc3b340e38c5e1d8a06bc62f0e810336317873e818b18bc3b540c38c5e1d6205dc62f0ed102de5818a7b040626f2057c0370fad013646f852b0d261a443858657009902a62238880814f15742b88dba813b0cb407b4081870a2a12036ca8714d62a2453d852b19ed01963228dda80c30d8c01b404386d200de0098536805f004c652401f8a0618bc040805d0c5e09b4009c09509d613d4000801f096e14bc1b4853102c2127c0c1803f094a15440098f2d09c607c400880428027000400f853109d6060c29784a5007e13f425b84f502c2127c04a87710aa212cc1b484f9005e18940d8868309f6188c009402f89fa12dc298852f09d613d4000822314be12240e682db15f626e45818b0b18221f7c036401f812a00dc292800106d606e401781f5003e0e2404f806500c228ec51e8975148d01965828b0f12ea2c0a030c06114fa2014593406180c225d41ee8b5a80c3027459881af14f5007e01b800109fa02541b5802f037207d4037801f09f215a441684d91b02173c62b80611b32019405d87ad01121ce200fc09506d606e40fa8037005e000400f80b7071e20142e787a90ba10296317812c812b0d8c000889f06ca2132035c06b00b9015e3f18e38803f0fec05482a7014a2cc4593847b00ba163404e8a7b0a3e125c38087050ca6199404a89bd043a00ec6e3801f0fae0eac02b40958b1a02a45988b2708f6025451d82a70a3e29ec02e862f005e029c59940a9960629ec5988001164e0174599836b006207d4053c37713ed029629b80011606018407780a5147501ae035826c814b0dac1fd80a503ae0a9c2af40a586d616340528b31164e2c0c23d8094814b197c561409581be027c6668a7a8123020c1c1408f855218ac7238487019d02363e384dd0fd501b6066827280d308ac18781c88027004c14f4065940a00040d14063933e0f7c4e3403f80ca0d8c071839700c616bc01f856908e20194034808d0a8e15341b1843119f217dc0778ca90121018e03480650b5e11c4046854d06c6038c1cb839118561f2201fc06500d20d8c07185af007e08e41158b9d1856018a01fc08f08e2019403483630b5e01b401f8f2b074e187c048c1f51dc632b440b406d811e37ac03680650b5e123415382c70082156c416881f015e2fa2047c47100ca01a40468455124e0da46da8363006a042c053408d80e206a2034c06500da12dc0964065875a16bc24f806502620bf4061853109d6103a032c49f06c60da42d7806508aa153403487ff12d6103a034c36300d10196238878b00c9021e4a286d080db32042d784710ad633a41fe854b1c860902021c72f0e6d00b668a826c8047121425b84e3030a00a2009c0290541004603f8c4c8003004401180a9002601041c58001096e368c715805d06ca1fbc2f04023870e02a2008c01309fa000400984b7006e14940548023070e))) (q (ReplayFast.packedGroup 6 0x6c00280030046002c2ad8024800b15a44b040038006005c0088961005a0d8c002801c80230fec2b48017007e3144001877b00160044302830307ba307c1b2805d0112001609e80048023005c38b4003802e04cc0018133026a25040058d27015604fc024804c801b00442d9800d0ec201ac01f800b0472147c00a821d011a013200aca4f002216cc0068edf0b5630fc3b0806b007e08e40d6855f064a0b841728ed30c6a098c093400d802201ac01f85b304721c5c527894107f6343c6f98635004e085c7408037001a005404287d8804f033c131808e802300441fd801a802300443b0802300221d84012800a80231c5c0058239064e004426e8032804b136460f8025004e0f6c0178e0309b21c5a017c4d90605009626c873700b608e4012402d8ef60f8460f402789b22582012c22b1445008e012802306c60012012c023001600c41b3836103ea314402e8025004e070c12d802f049629f40168a6a805f27e44f5802d832222c2013c1e313f5009602e8025049627e44f581151161009602e89e314fa0154535402380ba002c011803f06ca0224628402386c6007200dc785002e010407787ad01ca1dea008c041105d003e22387e4800b0dac000800b00ba00140b985b30022008c05a801b001e14ac0308a8718a2119c0ea85d30d2e2d1433683850e460782007c0b50002002c00781730002002c53e88a514fe0e144d98569008200d2011c0050b6605cc4ec802700ee27fa008c0010016017407889a9132e003e1258bdf0d261c2c6e58568800b0174000800b001e27244cb89a90af626fc4e68005027200b2007c00100ba002c008800f026a278c5438a8b14fa02d4011847b114a29fc1c28025032e00ba008c1b500ba00444f18a0313f2104c011854511bd0046005805d016a00445128a87151629f401188a514fe0f7c040401180ba002c0c48010805b018c1c289c0802710ac302860104b2004c5ce87f4800f001c016404d800e1f5a023c0070fed010e00380d08077001c0854037800e294a01ac00701ad00ce003882a805f001c062402b94c629f2013c02707a62802013c00708ee0ed406f809500160d9401f899700ba280c22d8023070a27ec1ac84bf13f201e401d839b08f6009c0cc868b0bb601cc29f83b90aca131c41f40278a5612fc430893f09bd00962ee855d12a22a1200ec365003a009401380950015009e501805d09b200462e9800500222d141c28b5a804b001c694821d0fae0174011c095004314ac005401d80ba2a1c04a800b0a560d94043401196c60f7c5234003802e002c02e8363007e001401389a9151629ec4f18a7d016a306c01d8ed90d92044433786ad14e2004411c8e010005004653d822b14462b5a007c00f06ca12541098001001600441258c1f1a4e047c4f54011801e0bbc1b282130002002c32c89f716622c9c0128dd500b9003e0008005801e0014007800b08ce004400e89cd00422cd402e8c110d92225433782031a322c4c0b18cf8804327341b18b630312017200ec173000e00fc694821d0fae002c02e817f01e10046003800b140e00fc0b984131406087402487d6801f004401f8363001e2582008c05d0e2e15ec005824b08ce349c209852b010e05cc45389610606177402640058022017400584630a9e075434886570d261c2c0078363070a001429584450f4e282c0544005801e00441c2805d0016118c2a781d50d2e19b43328363006627245ad8a030f1e34645f18163000a0f445ab828f1ca634a4029401180ba003c1b1800b072600442958d948023001c04387f7114e0962007c00b001e26f44fb8bdf0d2e19b460f805d1a32058c4fb89bd00ba05fc67c80b6801f003c00586a30016265c40280110e1d004e1158dfa80231c5c10188a71a49003e1ed83030e1d002e544800b1396003c099803103ea0d94008400b967a2a240058b610fa21f12005cb3d06c62ccc010803f16ca11a41aa86c90d321b04246800b00ba003c5448203162204d4502807512ba124c5758b23168e0214077806900ad003e009800f16c200fc5b28b3307c22922007c01316662a2400788351009004e0078a8906c6273c0498b611492272c00e8bf70d1e1a5c348805d0ca6199432b88e91679003e00783650025003e5248365027a0da45888b61001e1b2454486991cbd004e0188a8903ea00464028b32801f2ccc524802b07c22d9401f8b611e620d52005cb6100762ccc01f8b6508d21f446094007806e004403e800b0306020c1b7800f038e001c009879f0161002e1b4803f00460194005402988f2106c1c2841e8017001c0078011038e011c01f82a709660174009800b00fa0d8c1fc82f3072e01ec4d0884f016a030c05d80e3014e03b2011c4550022003c01a801306c604ac09d8091072100461b1800f00160da4488803f002600d40088c7b14461cda008c083007e002c0b0800f005e016433e400f8026003c25980ae800f00dc1b18013000e00dc007803700e2001e01b8043000e3b5c014802300220ff2032c01300c902c60e38071064d02be01b802907f902b60fd8b82814b07d425640898a56021e10e8d29015d016e43e815b07c2309a022c3fb07ee025c022833906320c5c02e87f501ea02943d680e705e602241f288270f0a22a402d80f90656051405980d8808b011425c83fb0082021c05640a5802e) (q (ReplayFast.packedGroup 5 0xde4414800d0b0e20bc3f785c1000e203c28783fb0f0a0fdc41383b701f2100c08e86ef0de21b9c3558eed001e0d1c389400f904e0fa43c2400d81ea00ec1bc8829103e06fc3fa8041105e1fbc2e08150801703d401d800b06f200341ac8357074221540ac87d8801b005c01d83790721002e01d800b1a2a203c287832f105218f41fc8785001e010441785c1001a346c40a857301d238f2006c58d001a207c0078041105e357400583f90f0a1624086835107320a9c15e82a50faa075c02885970d42082a007c58d0016003440f83f90f0a00ec68a880f013220a43d681b7028e0f940078589021a0d441cc82a7057a0a943ea81d700a2046c33c820a801f346c04e8814801b00ec0058d15101e20a400687ad084a0fe419c80990b1a1e1407783e5057204640fc86890c820bcc10f81d71291003600181bf0b1a003c2c387850c7e1adc38a858d06720ae4414882f0fde17046ae82250a56365a005c003075600ec4148827001606fc2c6800d0b2a1e141db80170472003c3d68425080a101c390836d0cb620bc40d83a90622203c344825d054e200c3ea86a900de1b941d083a3077e0f8c488400f867220a40e0807f0b1631a441787ef082a3574065400d876e15c42c686ef0de21bd437386ab0d7a0fac77683e7008606544018d15068e097c407400b903e209c41480170c7a1634005855b1aba20bc02087470f5a206c21284370a1e001c407400b903e209c2b888290c7a002c020882f03263abc26e809b0fe9002e40f88270ae220a431e87ad084a002c417800d001e1c8421b86ef0a52382a007c82710520edc2c6881f002e206c4548599003e022c1fe803f12ee2e6424787d4801b20a441387ad001620bc1db85710c7a14ac29385930b8a1c7440d86eb1a62028463b8784801710942b8863d0b1a176c0c9856908663abc4c68106800b00e437a4001801607d40dc83650722000400581f500620fec1fc813303720d94002800d072d001639b800516f1000600581f50062017c03383fb07f204cc1b482ff00020d944938d15017e1db41bc81ef0e4e0f1417181d28017002c001c0030fe9002e1b4800b00ba0d9417e800f00422cc2007c239166229ec4ea81cf0d22195c6d580ad1421002e17e8365072e08e4005806f06d219640088a8704721964051809f12ea003c556401185fa0174010836904721202005c05d03720d941b4804d0006002c29584ac800304f4018805d06ca0da4000400f801e1382000c001072e000c10682ef0002002c01580a50a5622c4023870703661a64453809f13aa000c0e8806c801b004c2b44005881636741b984551b09000e00b8003001a) (ReplayFast.packedGroup 4 0xcc02e800b105a00ec00283a907ee203c413832f0a1e0114000882f0c72000c40a800704fe002407d800d076a00fc2578dbf0741003640a88270a3a03ec1da83a306d606941ab8028801303d4005882d007600141fb83a9101e0cbc2878045105e18e40018007104e20542bb86e90dce1aac06d825d0b86087c6e7881a800f209c40a8577105202842e080c08007002c416800500060b04176803a800b002c4168003007603d41d5837d06f2001437786f10dea1b9c355882900760fdc1fd80a1104e1e1416080f902de06ec1db8617001e345440787130072075c702803d0296052406e86d300320022002c03b06f220a41b6800b105a01141fb882f104e1fbc27940038006002c41683fb0009000e00187ad001620b440f803b06da0de441480fd008a20ba002c0f5001620b400183e50f0a001435a86a70d721b9c33b86bb0f5a207c0df832900760ea4407850f01321c4c1fb882701f2311408e81031c8a0354155804f0096341c0a08142800b000c3d6881f001620b44c78c85105e0bcc04b4003801620b407a881f037e001c00183fb0f0a005c1c9842d10520e441ab8359084200ec1d4880f0a3a0fdc1d1882713c20e8407c862702ae206c390814d0009001e005882d01ea207c01d83ab06da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23392 : (runProg 6 (evenMask 217) (s23392,get4 s23392 0) p23392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h70 h82 h88 h90 h99 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4405 u26 26) u48 48) u90 90) u112 112)
  have u81 := (R (R (R (R Z4406 u26 26) u48 48) u90 90) u112 112)
  have u33 := (R (R (R (R Z4407 u26 26) u48 48) u90 90) u112 112)
  have u97 := (R (R (R (R Z4408 u26 26) u48 48) u90 90) u112 112)
  have u42 := (R (R (R (R (R Z5568 u26 26) u48 48) u90 90) u106 106) u112 112)
  have good : Claims4 f s23392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5369 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R (R (R Z6955 u24 24) u70 70) u88 88),Z980,Z980⟩,Z2300,Z3220⟩,⟨⟨(R u65 Z237 65),(R Z6042 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2621 113),Z3455⟩,⟨⟨(R u79 Z544 79),(R (R (R Z6366 u24 24) u88 88) u99 99),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1514,(R (R Z7501 u24 24) u88 88),Z1514,Z1514⟩,(R u102 Z2798 102),Z3793⟩,⟨⟨Z716,Z6663,Z716,Z716⟩,⟨(R u102 Z1906 102),Z7728,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3056 127),(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5540 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,(R (R Z7020 u70 70) u104 104),Z1039,Z1039⟩,Z2348,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z6114 u24 24) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1390,(R (R Z7250 u82 82) u104 104),Z1390,Z1390⟩,Z2680,Z3515⟩,⟨⟨Z593,(R (R Z6392 u24 24) u88 88),Z593,Z593⟩,⟨(R Z1549 u90 90),(R (R Z7519 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z2852 127),Z3866⟩,⟨⟨(R u79 Z746 79),Z6738,(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2024 u99 99) u104 104),Z3101,(R (R Z5084 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5828 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1084,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1084,Z1084⟩,(R u127 (R u79 Z2447 79) 127),(R u63 Z3273 63)⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z6178 u24 24) u82 82) u88 88),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1427,(R (R Z7309 u24 24) u88 88),Z1427,Z1427⟩,(R u49 Z2707 49),Z3632⟩,⟨⟨(R u15 Z619 15),Z6540,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2920 49),Z4765⟩,⟨⟨(R u79 Z785 79),(R (R Z6798 u24 24) u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2125,(R u63 Z3127 63),(R (R Z5187 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5970,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1167,Z7159,Z1167,Z1167⟩,(R u49 Z2545 49),Z3352⟩,⟨⟨(R u42 Z463 42),Z6292,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1478,(R (R (R Z7402 u24 24) u88 88) u99 99),Z1478,Z1478⟩,(R Z2776 u38 38),Z3690⟩,⟨⟨Z669,(R Z6596 u99 99),Z669,Z669⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7564 u24 24) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2992,Z4880⟩,⟨⟨Z949,(R Z6900 u70 70),Z949,Z949⟩,(R u42 Z2156 42),Z3196,(R (R Z5264 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5412 u48 48) u112 112),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z990,(R Z6972 u70 70),Z990,Z990⟩,Z2319,Z3224⟩,⟨⟨Z261,(R Z6064 u70 70),Z261,Z261⟩,⟨Z1343,(R (R (R Z7213 u24 24) u82 82) u88 88),Z1343,Z1343⟩,(R u113 Z2635 113),Z3464⟩,⟨⟨(R u79 Z555 79),(R (R Z6371 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1528,(R (R (R Z7505 u24 24) u88 88) u104 104),Z1528,Z1528⟩,(R u63 Z2808 63),Z3810⟩,⟨⟨(R Z721 u70 70),Z6691,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u102 Z1958 102),(R Z7753 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3063 127),(R (R Z4977 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5577 u26 26) u48 48) u90 90) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1057,(R (R Z7046 u82 82) u104 104),Z1057,Z1057⟩,(R u42 Z2367 42),(R u127 Z3255 127)⟩,⟨⟨(R u79 Z343 79),Z6132,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R Z7255 u82 82),Z1399,Z1399⟩,Z2684,Z3539⟩,⟨⟨(R u108 Z600 108),(R (R Z6398 u24 24) u88 88),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7523 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2865,Z3876⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2029 u99 99),Z3108,(R (R Z5104 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5863 u48 48) u112 112),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1094,(R (R Z7093 u24 24) u88 88),Z1094,Z1094⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u127 Z3295 127)⟩,⟨⟨(R u1 Z414 1),(R Z6204 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1438,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1438,Z1438⟩,(R u113 Z2732 113),Z3641⟩,⟨⟨(R u15 Z631 15),Z6564,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1653 u88 88),(R (R Z7545 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2943 113),(R (R Z4780 u48 48) u112 112)⟩,⟨⟨(R u79 Z792 79),(R (R Z6803 u24 24) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R Z2133 u97 97) u106 106),(R u127 Z3152 127),Z5205⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5999,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1176 u88 88),Z7171,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2549 49),Z3372⟩,⟨⟨Z486,(R Z6314 u99 99),Z486,Z486⟩,⟨Z1494,(R (R Z7408 u24 24) u88 88),Z1494,Z1494⟩,Z2781,Z3721⟩,⟨⟨Z690,Z6608,Z690,Z690⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7633,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R (R Z3014 u90 90) u106 106),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨Z961,(R (R (R Z6910 u70 70) u82 82) u104 104),Z961,Z961⟩,(R Z2211 u44 44),Z3208,(R (R Z5307 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5509 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R (R Z6992 u70 70) u99 99),Z1006,Z1006⟩,Z2330,Z3228⟩,⟨⟨(R Z271 u38 38),(R (R Z6076 u70 70) u104 104),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1371,(R Z7228 u82 82),Z1371,Z1371⟩,(R Z2668 u36 36),Z3489⟩,⟨⟨Z565,(R (R (R Z6375 u24 24) u88 88) u104 104),Z565,Z565⟩,⟨Z1535,(R (R Z7510 u24 24) u88 88),Z1535,Z1535⟩,(R u127 Z2834 127),Z3826⟩,⟨⟨(R u15 Z727 15),Z6712,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z7765,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,Z3086,Z5010⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5585 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u81 81),(R (R Z7054 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u102 Z2394 102),(R u127 Z3260 127)⟩,⟨⟨Z353,(R Z6142 u104 104),Z353,Z353⟩,⟨Z1403,(R (R Z7276 u82 82) u104 104),Z1403,Z1403⟩,(R u100 Z2689 100),Z3579⟩,⟨⟨Z605,Z6448,Z605,Z605⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7528 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2896,Z3882⟩,⟨⟨(R u79 Z755 79),(R (R Z6765 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R Z2053 u36 36) u38 38),Z3112,Z5127⟩⟩,⟨⟨⟨Z158,Z5947,Z158,Z158⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z7112,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,(R u113 Z2530 113),Z3317⟩,⟨⟨(R u65 Z437 65),(R Z6220 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),Z7333,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u113 Z2743 113),Z3649⟩,⟨⟨(R u79 Z646 79),(R (R Z6574 u99 99) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2953 113),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R Z887 u17 17),Z6842,(R Z887 u17 17),(R Z887 u17 17)⟩,(R u42 Z2142 42),(R u127 Z3163 127),(R (R Z5223 u26 26) u90 90)⟩⟩,⟨⟨⟨Z188,Z6008,Z188,Z188⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 Z2569 113),Z3395⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z6350 u24 24) u88 88),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1499,(R Z7437 u104 104),Z1499,Z1499⟩,(R u102 Z2789 102),Z3738⟩,⟨⟨Z696,Z6628,Z696,Z696⟩,⟨(R (R Z1892 u33 33) u38 38),Z7646,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u63 Z3024 63),Z4924⟩,⟨⟨(R Z967 u81 81),(R (R (R Z6932 u24 24) u70 70) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u108 Z2219 108),Z3212,(R (R Z5328 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5521 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z7006 u70 70) u99 99),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2343,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z308 15),(R Z6091 u70 70),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z7232 u82 82),Z1382,Z1382⟩,(R Z2672 u36 36),Z3496⟩,⟨⟨(R Z588 u44 44),(R (R Z6386 u24 24) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1542,(R (R Z7514 u24 24) u88 88),Z1542,Z1542⟩,(R u127 Z2846 127),Z3860⟩,⟨⟨(R u79 Z742 79),(R Z6719 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z7840,Z1977,Z1977⟩,(R Z3096 u44 44),Z5072⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5662,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,(R (R Z7084 u24 24) u88 88),Z1076,Z1076⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3266 63)⟩,⟨⟨(R Z377 u24 24),Z6159,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1413,(R Z7289 u82 82),Z1413,Z1413⟩,(R u100 Z2693 100),Z3616⟩,⟨⟨(R u108 Z609 108),Z6488,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1606,(R (R (R Z7535 u24 24) u88 88) u99 99),Z1606,Z1606⟩,(R (R Z2909 u88 88) u104 104),(R (R Z4737 u26 26) u90 90)⟩,⟨⟨(R u15 Z761 15),(R (R Z6794 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u42 Z2086 42),(R u108 Z3116 108),(R (R Z5144 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5960,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z7133,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,Z2541,Z3325⟩,⟨⟨(R u65 Z450 65),(R Z6232 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1446 u90 90),(R Z7382 u104 104),(R Z1446 u90 90),(R Z1446 u90 90)⟩,Z2753,Z3665⟩,⟨⟨(R u79 Z657 79),(R Z6587 u99 99),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z7556 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,Z2961,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨Z922,(R (R (R Z6887 u24 24) u70 70) u88 88),Z922,Z922⟩,(R u42 Z2146 42),Z3175,(R (R Z5234 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6024,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1277,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1277,Z1277⟩,(R Z2593 u82 82),Z3436⟩,⟨⟨(R u15 Z519 15),(R (R Z6360 u24 24) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R Z7472 u104 104),Z1504,Z1504⟩,(R u102 Z2793 102),Z3763⟩,⟨⟨Z707,(R Z6640 u104 104),Z707,Z707⟩,⟨(R u102 Z1899 102),Z7677,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3045 127),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z973,(R (R (R (R Z6950 u24 24) u70 70) u88 88) u99 99),Z973,Z973⟩,(R u108 (R u100 Z2277 100) 108),Z3216,(R (R Z5339 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5371,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z984,(R (R (R Z6956 u24 24) u70 70) u88 88),Z984,Z984⟩,Z2316,Z3221⟩,⟨⟨(R u65 Z238 65),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2622 113),Z3456⟩,⟨⟨(R u79 Z545 79),(R (R (R Z6367 u24 24) u88 88) u99 99),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1515,(R (R Z7502 u24 24) u88 88),Z1515,Z1515⟩,(R u102 Z2799 102),Z3794⟩,⟨⟨(R Z718 u70 70),Z6667,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1923 u97 97),(R Z7739 u99 99),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3057 127),(R (R Z4968 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5541 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u17 17),(R Z7026 u70 70),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R u42 Z2354 42),(R u127 Z3252 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z6115 u24 24) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1392,(R Z7251 u82 82),Z1392,Z1392⟩,(R u100 Z2681 100),Z3517⟩,⟨⟨Z594,(R (R Z6394 u24 24) u88 88),Z594,Z594⟩,⟨Z1550,(R (R Z7520 u24 24) u88 88),Z1550,Z1550⟩,Z2855,Z3868⟩,⟨⟨(R u79 Z747 79),Z6742,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2025 u99 99) u104 104),(R u108 Z3105 108),Z5086⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5833 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1085,(R (R Z7089 u24 24) u88 88),Z1085,Z1085⟩,(R u49 Z2509 49),(R u127 Z3291 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1428,(R (R Z7310 u24 24) u88 88),Z1428,Z1428⟩,(R u49 Z2719 49),Z3633⟩,⟨⟨(R u15 Z620 15),(R Z6544 u104 104),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1644,(R (R Z7542 u24 24) u88 88),Z1644,Z1644⟩,(R u49 Z2921 49),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2128,(R u63 Z3128 63),(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5974 u24 24) u88 88),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1168,Z7160,Z1168,Z1168⟩,(R u49 Z2546 49),Z3353⟩,⟨⟨(R u42 Z466 42),(R (R Z6294 u24 24) u88 88),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1481,(R (R Z7403 u24 24) u88 88),Z1481,Z1481⟩,(R Z2777 u38 38),Z3691⟩,⟨⟨Z671,(R Z6600 u99 99),Z671,Z671⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7565 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3002,(R (R Z4890 u48 48) u112 112)⟩,⟨⟨Z950,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z950,Z950⟩,(R (R u42 Z2159 42) u44 44),Z3198,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5413 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z995 u24 24),(R Z6979 u70 70),(R Z995 u24 24),(R Z995 u24 24)⟩,Z2326,Z3225⟩,⟨⟨Z268,(R (R Z6067 u70 70) u99 99),Z268,Z268⟩,⟨Z1350,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1350,Z1350⟩,(R Z2645 u99 99),Z3465⟩,⟨⟨(R u79 Z556 79),(R (R Z6372 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,(R (R Z7506 u24 24) u88 88),Z1529,Z1529⟩,(R u63 Z2811 63),Z3813⟩,⟨⟨(R Z722 u70 70),Z6696,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u102 Z1967 102),Z7755,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3068,Z4980⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5581 u26 26) u48 48) u90 90) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z7047 u82 82),Z1058,Z1058⟩,(R u102 Z2382 102),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z344 79),(R Z6135 u99 99),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,(R Z7256 u82 82),Z1400,Z1400⟩,(R u100 Z2685 100),Z3540⟩,⟨⟨(R u108 Z601 108),(R (R Z6399 u24 24) u88 88),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2871,Z3878⟩,⟨⟨(R u79 Z751 79),(R Z6752 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2040,(R u108 Z3109 108),(R (R Z5110 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R Z5865 u48 48) u112 112),Z146,Z146⟩,⟨Z1095,(R (R Z7094 u24 24) u88 88),Z1095,Z1095⟩,(R u113 Z2525 113),(R u127 Z3297 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z6208 u82 82) u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1439,(R (R Z7316 u24 24) u88 88),Z1439,Z1439⟩,(R u113 Z2733 113),Z3642⟩,⟨⟨(R u15 Z633 15),Z6568,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2946 113),Z4782⟩,⟨⟨(R Z810 u112 112),(R (R Z6804 u24 24) u88 88),(R Z810 u112 112),(R Z810 u112 112)⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3153 127),Z5206⟩⟩,⟨⟨⟨(R u100 Z185 100),Z6000,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1177 u88 88),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2550 49),Z3375⟩,⟨⟨Z496,(R Z6322 u104 104),Z496,Z496⟩,⟨Z1495,(R (R Z7409 u24 24) u88 88),Z1495,Z1495⟩,(R u102 Z2782 102),Z3722⟩,⟨⟨Z691,Z6616,Z691,Z691⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),(R Z7643 u99 99),(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,(R (R Z3015 u90 90) u106 106),Z4902⟩,⟨⟨(R Z964 u81 81),(R (R (R Z6918 u24 24) u70 70) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2212 u44 44),Z3209,(R (R Z5309 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5510 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z6995 u70 70),Z1016,Z1016⟩,Z2338,Z3229⟩,⟨⟨(R Z272 u38 38),(R Z6079 u70 70),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1375,(R (R Z7229 u82 82) u99 99),Z1375,Z1375⟩,Z2669,Z3491⟩,⟨⟨Z567,(R (R (R Z6376 u24 24) u88 88) u104 104),Z567,Z567⟩,⟨Z1536,(R (R Z7511 u24 24) u88 88),Z1536,Z1536⟩,(R u127 Z2837 127),Z3830⟩,⟨⟨(R u15 Z731 15),(R Z6713 u70 70),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z7766,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,(R Z3092 u44 44),(R (R Z5059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5606,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u81 81),(R Z7061 u104 104),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R (R Z2397 u106 106) u112 112),(R u127 Z3261 127)⟩,⟨⟨Z360,(R Z6144 u104 104),Z360,Z360⟩,⟨Z1404,(R (R Z7277 u82 82) u104 104),Z1404,Z1404⟩,(R u100 Z2690 100),Z3613⟩,⟨⟨(R u108 Z606 108),Z6456,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7529 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2906 u104 104),Z3883⟩,⟨⟨(R u79 Z757 79),Z6767,(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R (R Z2056 u36 36) u38 38) u48 48),(R u108 Z3113 108),(R (R Z5134 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5955 u70 70),Z162,Z162⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z7117,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,(R u113 Z2531 113),Z3318⟩,⟨⟨(R u65 Z440 65),(R Z6223 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1443 u90 90),Z7340,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u113 Z2744 113),Z3651⟩,⟨⟨(R u79 Z647 79),(R (R Z6576 u99 99) u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R (R Z7551 u24 24) u88 88) u104 104),Z1712,Z1712⟩,(R u113 Z2955 113),(R (R (R (R Z4822 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6847,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,(R u42 Z2143 42),(R u127 Z3164 127),(R (R Z5224 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,Z6015,Z194,Z194⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z7190 u82 82),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2572 113),Z3417⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z6354 u24 24) u88 88),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1500,Z7451,Z1500,Z1500⟩,Z2790,Z3739⟩,⟨⟨Z697,(R Z6630 u104 104),Z697,Z697⟩,⟨(R (R Z1893 u33 33) u38 38),Z7651,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u63 Z3025 63),Z4926⟩,⟨⟨(R Z969 u81 81),(R (R (R Z6947 u24 24) u70 70) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u108 Z2225 108),Z3213,(R (R Z5329 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5528 u26 26) u48 48) u90 90) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u88 88),(R Z7013 u70 70),(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2344,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z309 15),(R Z6095 u70 70),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,(R Z7235 u82 82),Z1387,Z1387⟩,(R Z2673 u36 36),Z3498⟩,⟨⟨(R Z589 u44 44),(R (R Z6388 u24 24) u88 88),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1546,(R (R (R Z7515 u24 24) u88 88) u104 104),Z1546,Z1546⟩,(R u127 Z2847 127),Z3861⟩,⟨⟨(R u79 Z743 79),(R Z6721 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,Z7841,Z1978,Z1978⟩,(R Z3097 u44 44),(R (R Z5074 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5728 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1081,(R (R Z7085 u24 24) u88 88),Z1081,Z1081⟩,(R u63 (R u15 Z2421 15) 63),(R u63 Z3268 63)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z6163,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1414,(R Z7290 u82 82),Z1414,Z1414⟩,Z2695,Z3618⟩,⟨⟨(R u108 Z610 108),Z6496,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1627 u24 24),(R (R (R Z7536 u24 24) u88 88) u99 99),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z2910 u88 88) u104 104),(R (R Z4747 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R Z6795 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2095,(R u108 Z3117 108),Z5146⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5962 u82 82),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1129,Z7134,Z1129,Z1129⟩,(R u49 Z2542 49),Z3326⟩,⟨⟨(R u65 Z452 65),(R (R Z6238 u24 24) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R (R Z7399 u24 24) u88 88),Z1447,Z1447⟩,Z2755,Z3668⟩,⟨⟨(R u79 Z658 79),(R Z6588 u99 99),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7561 u24 24) u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2965,Z4877⟩,⟨⟨(R Z940 u17 17),(R Z6891 u70 70),(R Z940 u17 17),(R Z940 u17 17)⟩,(R u42 Z2153 42),Z3177,Z5236⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6028,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1280,Z1280⟩,(R u49 Z2597 49),Z3437⟩,⟨⟨(R u15 Z531 15),(R (R Z6362 u24 24) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,(R (R Z7489 u24 24) u88 88),Z1508,Z1508⟩,Z2794,Z3765⟩,⟨⟨Z709,(R Z6648 u104 104),Z709,Z709⟩,⟨(R u102 Z1900 102),Z7686,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3049 127),Z4941⟩,⟨⟨Z974,(R (R (R Z6951 u24 24) u70 70) u88 88),Z974,Z974⟩,(R u108 (R u100 Z2288 100) 108),Z3217,(R (R Z5348 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5405,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,(R (R (R Z6957 u24 24) u70 70) u88 88),Z985,Z985⟩,Z2317,Z3222⟩,⟨⟨(R u65 Z239 65),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1287 u81 81),(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2624 113),Z3462⟩,⟨⟨(R u79 Z550 79),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R (R (R Z7503 u24 24) u88 88) u99 99),Z1516,Z1516⟩,Z2801,Z3799⟩,⟨⟨(R Z719 u70 70),Z6668,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 Z1955 102),(R Z7750 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3061 127),(R (R (R (R Z4975 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5562 u26 26) u48 48) u90 90) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1051,Z1051⟩,(R u42 Z2355 42),(R u127 Z3253 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z6116 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R Z7253 u82 82),Z1393,Z1393⟩,Z2682,Z3524⟩,⟨⟨(R u108 Z595 108),(R (R Z6395 u24 24) u88 88),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1551 u90 90),(R (R Z7521 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,Z2859,Z3874⟩,⟨⟨(R u79 Z748 79),Z6747,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2027 u104 104),Z3106,(R (R Z5102 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5834 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R (R Z7091 u24 24) u88 88),Z1086,Z1086⟩,(R u49 Z2510 49),(R u127 Z3292 127)⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z6196 u82 82),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1429,(R (R (R Z7311 u24 24) u88 88) u99 99),Z1429,Z1429⟩,(R u113 Z2727 113),Z3635⟩,⟨⟨(R u15 Z621 15),Z6548,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1645,(R (R Z7543 u24 24) u88 88),Z1645,Z1645⟩,(R u49 Z2932 49),Z4771⟩,⟨⟨(R u79 Z787 79),(R (R Z6800 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R Z2130 u97 97) u106 106),(R u63 Z3140 63),Z5197⟩⟩,⟨⟨⟨Z181,(R (R Z5976 u24 24) u88 88),Z181,Z181⟩,⟨Z1171,Z7162,Z1171,Z1171⟩,(R u49 Z2547 49),Z3357⟩,⟨⟨(R u42 Z472 42),(R (R Z6296 u24 24) u88 88),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1482,(R (R (R Z7404 u24 24) u88 88) u104 104),Z1482,Z1482⟩,(R Z2778 u38 38),Z3710⟩,⟨⟨Z688,(R Z6602 u104 104),Z688,Z688⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z7566 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R Z3012 u106 106),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨Z951,(R (R Z6905 u70 70) u82 82),Z951,Z951⟩,Z2189,Z3200,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5414 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z6985 u70 70) u104 104),Z1004,Z1004⟩,Z2327,Z3226⟩,⟨⟨(R Z269 u38 38),(R (R Z6068 u70 70) u99 99),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1366,(R Z7215 u82 82),Z1366,Z1366⟩,Z2647,Z3467⟩,⟨⟨(R u79 Z557 79),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,(R (R Z7508 u24 24) u88 88),Z1530,Z1530⟩,(R u63 Z2814 63),Z3817⟩,⟨⟨(R Z723 u70 70),Z6697,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R u102 Z1971 102) u104 104),Z7756,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z3071,Z4989⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5582 u26 26) u48 48) u90 90) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,(R Z7049 u82 82),Z1063,Z1063⟩,(R u102 Z2383 102),(R u127 Z3258 127)⟩,⟨⟨(R u79 Z346 79),(R Z6136 u99 99),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R (R Z7263 u82 82) u99 99),Z1401,Z1401⟩,Z2686,Z3553⟩,⟨⟨Z602,Z6412,Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7525 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2883 u24 24),Z3880⟩,⟨⟨(R u79 Z753 79),(R Z6754 u82 82),(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R (R Z2051 u36 36) u38 38) u48 48),Z3110,(R (R (R (R Z5111 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨Z147,(R (R Z5869 u48 48) u112 112),Z147,Z147⟩,⟨Z1096,Z7107,Z1096,Z1096⟩,(R u113 Z2526 113),(R u127 Z3299 127)⟩,⟨⟨(R u1 Z426 1),(R Z6212 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1440,(R (R Z7317 u24 24) u88 88),Z1440,Z1440⟩,(R u113 Z2738 113),Z3644⟩,⟨⟨(R u15 Z634 15),(R Z6571 u99 99),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,(R (R (R Z7548 u24 24) u88 88) u104 104),Z1655,Z1655⟩,(R u113 Z2947 113),(R (R Z4785 u26 26) u90 90)⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z6805 u24 24) u88 88),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,(R Z2135 u97 97),(R u127 Z3154 127),(R (R Z5208 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z6004 u104 104),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1179 u88 88),(R Z7176 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2551 49),Z3378⟩,⟨⟨(R Z506 u90 90),Z6343,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1496,(R (R Z7410 u24 24) u88 88),Z1496,Z1496⟩,Z2783,Z3735⟩,⟨⟨Z694,Z6619,Z694,Z694⟩,⟨Z1871,Z7644,Z1871,Z1871⟩,(R (R Z3016 u90 90) u106 106),Z4921⟩,⟨⟨(R Z965 u81 81),(R Z6920 u70 70),(R Z965 u81 81),(R Z965 u81 81)⟩,(R Z2214 u44 44),Z3210,(R (R Z5323 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5517 u26 26) u48 48) u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6999 u70 70),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2339,(R u63 Z3233 63)⟩,⟨⟨(R Z273 u38 38),(R Z6080 u70 70),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1376,(R Z7230 u82 82),Z1376,Z1376⟩,(R Z2670 u36 36),Z3493⟩,⟨⟨Z579,(R (R Z6378 u24 24) u88 88),Z579,Z579⟩,⟨Z1540,(R (R Z7512 u24 24) u88 88),Z1540,Z1540⟩,(R u127 Z2840 127),Z3847⟩,⟨⟨(R u15 Z735 15),(R (R Z6714 u70 70) u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z7767,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R Z3094 u44 44),Z5062⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5659 u48 48) u112 112),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1074 u81 81),(R (R Z7068 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2401,(R u127 Z3263 127)⟩,⟨⟨Z366,Z6148,Z366,Z366⟩,⟨Z1411,(R Z7279 u82 82),Z1411,Z1411⟩,Z2691,Z3614⟩,⟨⟨(R u108 Z607 108),Z6472,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7530 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2907 u88 88),Z3885⟩,⟨⟨(R u15 Z759 15),Z6776,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2083,(R u108 Z3114 108),Z5136⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5956 u70 70),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z7121 u104 104),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,(R u113 Z2534 113),Z3319⟩,⟨⟨(R u65 Z441 65),(R Z6227 u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1444 u90 90),Z7342,(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u113 Z2745 113),Z3661⟩,⟨⟨(R u79 Z648 79),(R Z6579 u99 99),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7553 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u113 Z2956 113),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z6873,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,(R u42 Z2144 42),(R u127 Z3165 127),(R (R (R (R Z5231 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6016,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,(R (R Z7195 u82 82) u104 104),Z1273,Z1273⟩,(R u113 Z2573 113),Z3418⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z6356 u24 24) u88 88),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1502,(R Z7458 u99 99),Z1502,Z1502⟩,(R u102 Z2791 102),Z3741⟩,⟨⟨Z703,(R Z6632 u104 104),Z703,Z703⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7669 u104 104),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u63 Z3035 63),(R (R Z4933 u48 48) u112 112)⟩,⟨⟨Z970,(R (R (R Z6948 u24 24) u70 70) u88 88),Z970,Z970⟩,(R Z2241 u99 99),Z3214,(R (R (R (R Z5336 u26 26) u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5531 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z7018 u70 70) u104 104),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2345,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z328 79),(R Z6096 u70 70),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R (R Z7241 u82 82) u104 104),Z1388,Z1388⟩,Z2678,Z3505⟩,⟨⟨(R Z590 u44 44),(R (R Z6390 u24 24) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1547 u90 90),(R (R Z7516 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z2849 127),Z3863⟩,⟨⟨(R u79 Z744 79),(R Z6731 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2001,Z3099,Z5076⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5747 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,(R (R (R Z7086 u24 24) u88 88) u99 99),Z1082,Z1082⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3269 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6164,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1425,(R (R Z7293 u24 24) u88 88),Z1425,Z1425⟩,Z2700,Z3619⟩,⟨⟨(R u108 Z611 108),Z6512,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1629,(R (R (R Z7537 u24 24) u88 88) u99 99),Z1629,Z1629⟩,(R (R Z2911 u88 88) u104 104),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u15 Z764 15),(R (R Z6796 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2121,Z3119,Z5147⟩⟩,⟨⟨⟨Z175,(R Z5963 u82 82),Z175,Z175⟩,⟨(R Z1153 u24 24),Z7136,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2543 49),Z3327⟩,⟨⟨Z455,Z6256,Z455,Z455⟩,⟨Z1452,(R (R Z7400 u24 24) u88 88),Z1452,Z1452⟩,Z2768,Z3684⟩,⟨⟨(R u79 Z659 79),(R Z6591 u99 99),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7562 u24 24) u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u42 Z2977 42),Z4878⟩,⟨⟨(R Z941 u17 17),(R (R Z6894 u70 70) u104 104),(R Z941 u17 17),(R Z941 u17 17)⟩,(R u42 Z2154 42),Z3194,(R (R Z5243 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6035 u70 70) u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R (R Z7206 u24 24) u82 82) u88 88) u99 99),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2598 49),Z3452⟩,⟨⟨(R u79 Z539 79),(R (R Z6363 u24 24) u88 88),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1509,(R (R Z7491 u24 24) u88 88),Z1509,Z1509⟩,(R u102 Z2795 102),Z3773⟩,⟨⟨Z710,(R Z6652 u104 104),Z710,Z710⟩,⟨(R u102 Z1901 102),(R Z7690 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3050 127),(R (R Z4948 u48 48) u112 112)⟩,⟨⟨Z978,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z978,Z978⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3218,Z5352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5409,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,(R (R (R Z6958 u24 24) u70 70) u88 88),Z986,Z986⟩,Z2318,Z3223⟩,⟨⟨(R Z244 u70 70),(R (R (R Z6048 u24 24) u70 70) u88 88),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1341,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1341,Z1341⟩,(R u113 Z2633 113),Z3463⟩,⟨⟨(R u79 Z551 79),(R (R Z6370 u24 24) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,(R (R Z7504 u24 24) u88 88),Z1520,Z1520⟩,Z2806,Z3800⟩,⟨⟨Z720,Z6672,Z720,Z720⟩,⟨(R u102 Z1956 102),(R Z7751 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3062 127),(R (R Z4976 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5573 u26 26) u48 48) u90 90) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1052,(R Z7043 u82 82),Z1052,Z1052⟩,Z2358,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z341 79),Z6124,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R Z7254 u82 82),Z1394,Z1394⟩,(R u100 Z2683 100),Z3536⟩,⟨⟨Z599,(R (R Z6396 u24 24) u88 88),Z599,Z599⟩,⟨(R Z1552 u90 90),(R (R (R Z7522 u24 24) u88 88) u99 99),(R Z1552 u90 90),(R Z1552 u90 90)⟩,Z2862,Z3875⟩,⟨⟨(R u79 Z749 79),(R Z6748 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2028 u99 99) u104 104),(R u108 Z3107 108),(R (R Z5103 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5857 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R (R Z7092 u24 24) u88 88),Z1093,Z1093⟩,(R u49 Z2514 49),(R u127 Z3294 127)⟩,⟨⟨Z406,(R (R Z6199 u82 82) u99 99),Z406,Z406⟩,⟨Z1437,(R (R Z7312 u24 24) u88 88),Z1437,Z1437⟩,(R u113 Z2731 113),Z3639⟩,⟨⟨(R u15 Z622 15),Z6556,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1651,(R (R Z7544 u24 24) u88 88),Z1651,Z1651⟩,(R u113 Z2940 113),Z4773⟩,⟨⟨(R u79 Z790 79),(R (R Z6802 u24 24) u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3151 127),(R (R Z5204 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5992,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1174,Z7169,Z1174,Z1174⟩,(R u49 Z2548 49),Z3359⟩,⟨⟨(R Z480 u26 26),Z6312,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1483,(R (R Z7407 u24 24) u88 88),Z1483,Z1483⟩,(R Z2779 u38 38),Z3719⟩,⟨⟨Z689,(R Z6604 u104 104),Z689,Z689⟩,⟨(R u100 Z1860 100),Z7568,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z3013 u90 90),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨Z952,(R (R Z6907 u70 70) u82 82),Z952,Z952⟩,(R Z2210 u44 44),Z3201,(R (R Z5288 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5427 u26 26) u48 48) u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R Z6988 u70 70),Z1005,Z1005⟩,Z2328,Z3227⟩,⟨⟨(R Z270 u38 38),(R Z6071 u70 70),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1369,(R Z7227 u82 82),Z1369,Z1369⟩,Z2665,Z3488⟩,⟨⟨Z562,(R (R (R Z6374 u24 24) u88 88) u104 104),Z562,Z562⟩,⟨Z1534,(R (R Z7509 u24 24) u88 88),Z1534,Z1534⟩,(R u63 Z2815 63),Z3823⟩,⟨⟨(R u15 Z726 15),Z6700,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z7758,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,Z3082,(R (R Z5008 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5583 u26 26) u48 48) u90 90) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u81 81),(R Z7052 u82 82),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2384,(R u127 Z3259 127)⟩,⟨⟨Z349,Z6140,Z349,Z349⟩,⟨Z1402,(R (R Z7274 u82 82) u104 104),Z1402,Z1402⟩,(R u100 Z2687 100),Z3560⟩,⟨⟨(R u108 Z604 108),Z6444,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7527 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2886,Z3881⟩,⟨⟨(R u79 Z754 79),(R Z6761 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R (R Z2052 u36 36) u38 38) u48 48),(R u108 Z3111 108),(R (R Z5114 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R Z5870 u48 48) u112 112),Z152,Z152⟩,⟨Z1111,Z7108,Z1111,Z1111⟩,(R u113 Z2527 113),(R Z3316 u112 112)⟩,⟨⟨(R u65 Z434 65),(R Z6219 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1441 u90 90),(R (R Z7319 u24 24) u88 88),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u113 Z2739 113),Z3645⟩,⟨⟨(R u79 Z645 79),(R Z6572 u99 99),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2952 113),(R (R Z4795 u48 48) u112 112)⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z6826,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,(R u42 Z2141 42),(R u127 Z3162 127),(R (R Z5222 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z6007,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1180 u88 88),(R Z7185 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2568 113),Z3380⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6344,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1497,Z7424,Z1497,Z1497⟩,(R u102 Z2787 102),Z3737⟩,⟨⟨Z695,Z6623,Z695,Z695⟩,⟨Z1887,(R Z7645 u104 104),Z1887,Z1887⟩,(R (R Z3017 u90 90) u106 106),(R (R Z4923 u26 26) u90 90)⟩,⟨⟨(R Z966 u81 81),(R Z6929 u70 70),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u108 Z2218 108),Z3211,(R (R Z5327 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5519 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z7000 u70 70),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2342,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z302 15),(R Z6088 u70 70),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1381,(R (R Z7231 u82 82) u104 104),Z1381,Z1381⟩,(R Z2671 u36 36),Z3495⟩,⟨⟨(R Z587 u44 44),(R (R Z6380 u24 24) u88 88),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1541,(R (R (R Z7513 u24 24) u88 88) u99 99),Z1541,Z1541⟩,(R u127 Z2841 127),Z3854⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z7839,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,(R Z3095 u44 44),(R (R Z5069 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,Z5661,Z88,Z88⟩,⟨(R Z1075 u81 81),(R (R Z7083 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u63 (R u15 Z2417 15) 63),(R u63 Z3265 63)⟩,⟨⟨(R Z374 u24 24),Z6156,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1412,(R Z7282 u82 82),Z1412,Z1412⟩,(R u100 Z2692 100),Z3615⟩,⟨⟨Z608,Z6480,Z608,Z608⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2908 u88 88) u104 104),Z3886⟩,⟨⟨(R u15 Z760 15),(R (R Z6779 u24 24) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u42 Z2084 42),Z3115,Z5137⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5959,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1127 u70 70) u82 82),Z7131,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3320⟩,⟨⟨(R u65 Z447 65),(R Z6228 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,(R Z7355 u104 104),Z1445,Z1445⟩,Z2750,Z3663⟩,⟨⟨(R u79 Z656 79),(R Z6580 u99 99),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z7554 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u113 Z2958 113),(R (R Z4834 u48 48) u112 112)⟩,⟨⟨Z917,(R (R Z6884 u70 70) u82 82),Z917,Z917⟩,(R u42 Z2145 42),(R u127 Z3166 127),(R (R Z5232 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6023,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1274,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1274,Z1274⟩,(R u113 Z2575 113),Z3434⟩,⟨⟨(R u15 Z518 15),(R (R Z6358 u24 24) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z7465,Z1503,Z1503⟩,Z2792,Z3756⟩,⟨⟨Z704,(R Z6638 u104 104),Z704,Z704⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7672 u104 104),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u63 Z3037 63),Z4935⟩,⟨⟨Z972,(R (R (R Z6949 u24 24) u70 70) u88 88),Z972,Z972⟩,(R u108 (R u100 Z2276 100) 108),Z3215,(R (R Z5337 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5538 u26 26) u48 48) u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z7019 u70 70) u104 104),Z1023,Z1023⟩,Z2347,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z331 79),(R Z6100 u70 70),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R Z7244 u82 82),Z1389,Z1389⟩,(R u100 Z2679 100),Z3512⟩,⟨⟨(R Z591 u44 44),(R (R Z6391 u24 24) u88 88),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1548 u90 90),(R (R Z7518 u24 24) u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u127 Z2850 127),Z3864⟩,⟨⟨(R u79 Z745 79),(R (R Z6734 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2019,(R u108 Z3100 108),Z5083⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,(R (R Z7087 u24 24) u88 88),Z1083,Z1083⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3271 63)⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z6168,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1426,(R (R Z7308 u24 24) u88 88),Z1426,Z1426⟩,(R u49 Z2706 49),Z3620⟩,⟨⟨Z612,(R Z6536 u99 99),Z612,Z612⟩,⟨(R Z1630 u24 24),(R (R (R Z7538 u24 24) u88 88) u99 99),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2912,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6797 u24 24) u88 88) u99 99),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2122,(R u63 Z3126 63),(R (R Z5168 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5964 u82 82),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1154 u24 24),(R Z7154 u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2544 49),Z3351⟩,⟨⟨Z459,Z6288,Z459,Z459⟩,⟨Z1454,(R (R Z7401 u24 24) u88 88),Z1454,Z1454⟩,(R Z2774 u38 38),Z3689⟩,⟨⟨(R u79 Z660 79),(R Z6595 u99 99),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7563 u24 24) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R Z2987 u26 26),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨Z948,(R Z6895 u70 70),Z948,Z948⟩,(R u42 Z2155 42),Z3195,Z5245⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6036 u70 70) u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z7207 u24 24) u82 82) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u49 Z2610 49),Z3454⟩,⟨⟨(R u79 Z543 79),(R (R Z6364 u24 24) u88 88),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R (R (R Z7494 u24 24) u88 88) u104 104),Z1510,Z1510⟩,(R u102 Z2796 102),Z3774⟩,⟨⟨Z713,Z6660,Z713,Z713⟩,⟨(R u102 Z1905 102),(R Z7714 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3051 127),Z4950⟩,⟨⟨Z979,(R (R (R Z6953 u24 24) u70 70) u88 88),Z979,Z979⟩,Z2295,Z3219,Z5361⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23392 ok23392)
