import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34482 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 8707628889501600137224) (lf 57349)) (node (lf 1564833) (lf 1135009371618508858) (lf 972878686527619122) (lf 1564833)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 981902372954128470) (lf 1941733) (lf 1941733))) (node (node (lf 900799099506311300) (lf 3506497) (lf 8707664920497642422284) (lf 900799099506311300)) (node (lf 102815948431499) (lf 702640711002193936) (lf 972892981386952772) (lf 102815948431499)) (node (lf 14564270217) (lf 837765192497971246) (lf 14564270217) (lf 14564270217)) (node (lf 1135037413930598572) (lf 1062926485121916940) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18143082815497) (lf 3482023) (lf 1098959680723976212) (lf 18143082815497)) (node (lf 133603213631667) (lf 810743593928343576) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 98963563479092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 1062940778773078054) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759301653) (lf 85768349704220) (lf 1098987168514752548) (lf 31337759301653)) (node (lf 35737953558553) (lf 138546787385368) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 138546787221568) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 1062957271447494724) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335435) (lf 3473689) (lf 118756383096840) (lf 1335435)) (node (lf 2214797329) (lf 10939662400) (lf 9003001997752602951730) (lf 2214797329)) (node (lf 1630403) (lf 7896017206044386557996) (lf 1630403) (lf 1630403)) (node (lf 1892519) (lf 666607518017028104) (lf 1892519) (lf 1892519))) (node (node (lf 11476885643) (lf 3195211) (lf 8117450174931155845132) (lf 11476885643)) (node (lf 59926403964941) (lf 9297969740255699828752) (lf 990910679370924114) (lf 59926403964941)) (node (lf 1053962173196812426) (lf 95663954690094) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 118757188689940) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570207763) (lf 3391869) (lf 8707854076080038838292) (lf 5570207763)) (node (lf 64324987412501) (lf 1135006070465789976) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672326) (lf 1116992771199598646) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259515448) (lf 118760075051058) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 107213927055404) (lf 801731997163995174) (lf 14698127515)) (node (lf 12416630964) (lf 810733699129049116) (lf 12416630964) (lf 12416630964)) (node (lf 105181121531399715726983196) (lf 119854284357696) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056887) (lf 990907379560972370) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 1098997065461956616) (lf 9463472261)) (node (lf 3557138469) (lf 113260637192270) (lf 8707755016679445807160) (lf 3557138469)) (node (lf 47834057990151) (lf 94563637657644) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960491) (lf 1004418174752014344) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136398098436) (lf 3408215) (lf 747678904554389524) (lf 81000834017453136398098436)) (node (lf 11142328850567594852390) (lf 9298059812248247402512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695823) (lf 837768492375031860) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 108864469516324) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 89619861864464) (lf 1062942977795899428) (lf 46731190509587)) (node (lf 134152768102578) (lf 1135009369000722456) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564376776) (lf 102262098100282) (lf 14564376776) (lf 14564376776)) (node (lf 136905641107641) (lf 118759604609080) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280084) (lf 107214061273134) (lf 7748515307749944885286) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 9150422815860589019164) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 981894676372734024) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 630578718649188360) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 118756651335692) (lf 11208351879)) (node (lf 3825524745) (lf 774698303697911824) (lf 990899676335603772) (lf 3825524745)) (node (lf 40136939708425) (lf 1135001672419541036) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722662989) (lf 860288693293219852) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1140973575) (lf 3514795) (lf 6789167512429386874900) (lf 1140973575)) (node (lf 1425552) (lf 85767007469592) (lf 1425552) (lf 1425552)) (node (lf 1638544) (lf 98962489573428) (lf 1638544) (lf 1638544)) (node (lf 112434676557187076642734132) (lf 134155384815652) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966516703378) (lf 13086851096) (lf 1098979471933243428) (lf 98966516703378)) (node (lf 135802102669491) (lf 113254932774936) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1135009369001033786) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 14967046204) (lf 16846250203) (lf 16846250203))) (node (node (lf 990879889489035404) (lf 837769597188259894) (lf 7748461266753439596586) (lf 990879889489035404)) (node (lf 35738221977645) (lf 981870486714155036) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 138546787385420) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 828737101985251336) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 9002812823478508863496) (lf 155659)) (node (lf 1564827) (lf 5100822592) (lf 990889780730888242) (lf 1564827)) (node (lf 1564855) (lf 1116978477548830748) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 1135026961187078234) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3227973) (lf 7453313345080875483148) (lf 1138699)) (node (lf 129204361715851) (lf 9297861653864642740240) (lf 1062968272469459012) (lf 129204361715851)) (node (lf 50033081294923) (lf 9297996778346138517550) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 122605478903828) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971768328) (lf 3228021) (lf 8117450179329202356244) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 1116988373152940056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 1135006070466281524) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 909820589593149482) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 1116982328255512604) (lf 990907372917112868) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 6641602571436743295004) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767885) (lf 113257214492736) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067180253) (lf 118760544919622) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 7453367386077380771848) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 138549404860480) (lf 945857082320977976) (lf 6509830161)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 122604673597448) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3391821) (lf 8707754992490189996044) (lf 1155085)) (node (lf 59927477723149) (lf 837748701165731856) (lf 9003002015344788996178) (lf 59927477723149)) (node (lf 42336231399437) (lf 1135002771931267118) (lf 42336231399437) (lf 42336231399437)) (node (lf 202318730371180) (lf 105014500835364) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 10403094675) (lf 3359103) (lf 882796790993436708) (lf 10403094675)) (node (lf 31339638464533) (lf 100060658843672) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 927841585239539766) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693423836756607032) (lf 1099000916571226162) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 14698111115) (lf 981879287706239020) (lf 8707664934791293583398) (lf 14698111115)) (node (lf 16644513974) (lf 810733702350274588) (lf 16644513974) (lf 16644513974)) (node (lf 14832844956) (lf 136347495694400) (lf 14832844956) (lf 14832844956)) (node (lf 1007735) (lf 120960776134748) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 7453151215494289850380) (lf 13221601413)) (node (lf 30239724199943) (lf 13087014996) (lf 8707773031077955321912) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 1116987273641459756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 1062924286098661384) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3391835) (lf 882786895388770324) (lf 86321394720901)) (node (lf 11745452175) (lf 79171280338960) (lf 11745452175) (lf 11745452175)) (node (lf 13893198023) (lf 98961147297844) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056519836713138) (lf 111057050353700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074117) (lf 89620666875928) (lf 891810587452260388) (lf 46730922074117)) (node (lf 134152768102548) (lf 5637668888) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398278219) (lf 927843783054819386) (lf 51133398278219) (lf 51133398278219)) (node (lf 16711884985) (lf 1098979471933562936) (lf 16711884985) (lf 16711884985))) (node (node (lf 86322065875085) (lf 95668451147822) (lf 7748542329347709157414) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 85767544635420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 113256140750924) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 8117197971152999383048) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 747674507984289804) (lf 13356032135)) (node (lf 162731479302152) (lf 837748699420622864) (lf 1062960569982206012) (lf 162731479302152)) (node (lf 14564270279) (lf 1116987273641721900) (lf 14564270279) (lf 14564270279)) (node (lf 68726792233005) (lf 882782499154460684) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239495) (lf 3309923) (lf 972875385979420692) (lf 3154239495)) (node (lf 32439284424723) (lf 85769423388696) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033483997203) (lf 927840484922605620) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028069) (lf 105014501015590) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 10939662360) (lf 14496006180) (lf 1237015)) (node (lf 135801968320663) (lf 7516815384) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 109956800512064) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 129749620613180) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 927841589735833654) (lf 990885382684377130) (lf 778273)) (node (lf 68723839311917) (lf 1134992876326453276) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 981897974907617358) (lf 1925315) (lf 1925315)) (node (lf 17249042680) (lf 118756382900232) (lf 17249042680) (lf 17249042680))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 7748461248061741924360) (lf 1204357)) (node (lf 1826967) (lf 5637668899) (lf 7748515314347014651954) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 6862972516317008347180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927719) (lf 1135043453861691488) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3162439) (lf 882782497342455820) (lf 5033287691)) (node (lf 8633913990596238000266) (lf 6641611572038928285712) (lf 9003074065242245660740) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 95663149285422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 105013293056020) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3252619) (lf 8707773011286746021908) (lf 9731940489)) (node (lf 31339638579237) (lf 98960341893144) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 9150422830154240180278) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 860288695843356722) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 810742501865848876) (lf 134154915053604) (lf 1269787)) (node (lf 3825639449) (lf 774704904257503260) (lf 3825639449) (lf 3825639449)) (node (lf 53332555702301) (lf 119852807913536) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664527069) (lf 945866978798223434) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 8707745983091911983112) (lf 2483101701)) (node (lf 1335331) (lf 10939433036) (lf 1098979471933276216) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 837764092986343468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16644882660) (lf 860288693024784392) (lf 16644882660) (lf 16644882660))) (node (node (lf 24740957921293) (lf 3490127) (lf 9002920912068589207564) (lf 24740957921293)) (node (lf 15906218155) (lf 981863889644290064) (lf 15906218155) (lf 15906218155)) (node (lf 59929625468997) (lf 819754093865517108) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 122607492284452) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3539327) (lf 1062940778772611108) (lf 14161207443)) (node (lf 64325524299813) (lf 100063074762776) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211661586583) (lf 1135007169977679926) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130777) (lf 882806688410271800) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537051025421) (lf 107213927350316) (lf 8117396146029278461990) (lf 33537051025421)) (node (lf 67624059232299) (lf 819740899189112860) (lf 67624059232299) (lf 67624059232299)) (node (lf 778331) (lf 1135043453861691456) (lf 778331) (lf 778331)) (node (lf 974943) (lf 134154915668084) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 9002677717688710758412) (lf 2617319431)) (node (lf 100617059360903) (lf 119859854442586) (lf 990910677626093624) (lf 100617059360903)) (node (lf 118210990497927) (lf 94563637755948) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 860268902083624972) (lf 16040943787) (lf 16040943787))) (node (node (lf 6346382602072256233604) (lf 3277149) (lf 6789149498030877360148) (lf 6346382602072256233604)) (node (lf 16040452239) (lf 9298140877041540218896) (lf 16040452239) (lf 16040452239)) (node (lf 13893165199) (lf 98962489475124) (lf 13893165199) (lf 13893165199)) (node (lf 66528306045013) (lf 14496292900) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 83418980840616371656237074) (lf 100066497314840) (lf 101159096746020) (lf 83418980840616371656237074)) (node (lf 65424767508519) (lf 7516717080) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 1116994970222952506) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 108864469516348) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 1135002774548742190) (lf 1062968270456193062) (lf 121506840682645)) (node (lf 35738222026781) (lf 85769423683612) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 136347495596108) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 6789068426640514777096) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1140924421) (lf 3277117) (lf 765688906493804556) (lf 1140924421)) (node (lf 58827831894059) (lf 79170474541072) (lf 134154915053628) (lf 58827831894059)) (node (lf 13490512009) (lf 810743594733699118) (lf 13490512009) (lf 13490512009)) (node (lf 110016824868412175078228012) (lf 945860934504169484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745239183) (lf 3244397) (lf 7305739396888977145876) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 819749693805658136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 98962489638964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 909832139229970470) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 810737553593761820) (lf 909834881834975268) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 119852807913496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1135017065582231616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492541) (lf 909834883244310596) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 188431) (lf 100066497790006) (lf 8707755008982864412714) (lf 188431)) (node (lf 68723570810909) (lf 963856087936303132) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 981902372551442516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 747672308961034248) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 9002839845076273135624) (lf 1204359)) (node (lf 2214830105) (lf 119857706909760) (lf 9002893911361545863218) (lf 2214830105)) (node (lf 581699) (lf 7379508371979579588652) (lf 581699) (lf 581699)) (node (lf 13208400242012120989734) (lf 105014501302310) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 11476770955) (lf 3293511) (lf 1062926485121630220) (lf 11476770955)) (node (lf 24741897609229) (lf 810727102864588816) (lf 990910678834053194) (lf 24741897609229)) (node (lf 120410416439435) (lf 95665028333614) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 891794096455729172) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187977) (lf 3506553) (lf 9002956945263654748180) (lf 1187977)) (node (lf 33538661834773) (lf 981883680853491736) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 927841584031465526) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 882803389875388466) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 107213926957100) (lf 765703200144965670) (lf 6107389979)) (node (lf 8120705081) (lf 783712101364776988) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 138546787287104) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606910172) (lf 1062960569982378058) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 972892977360420872) (lf 4630618117)) (node (lf 417827) (lf 10939662412) (lf 8117450199120411656248) (lf 417827)) (node (lf 1026930679425286276) (lf 9297996777246626889772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16644866248) (lf 1004410478170505224) (lf 16644866248) (lf 16644866248))) (node (node (lf 80999653353768227677749252) (lf 3293523) (lf 1062968268711362572) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1134986279256588304) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 9150404814656219037748) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846332147) (lf 14965768228) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 734172510832263184) (lf 882798990016725028) (lf 1220629)) (node (lf 134702591025331) (lf 900822184887795736) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 102259682181178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 945860937456959544) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 118758396362790) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 7600896313666168111132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1135017065582264392) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 1098999268176199772) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 76969840771084) (lf 9597689991)) (node (lf 1035923583015338118) (lf 13087146080) (lf 9003002001051137835064) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 1135001672419475500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 860280996711710732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 3408225) (lf 972868788909555732) (lf 774704907278172292)) (node (lf 11678351504) (lf 810733698323546136) (lf 11678351504) (lf 11678351504)) (node (lf 1687752) (lf 900818887158333492) (lf 1687752) (lf 1687752)) (node (lf 112434676557187077582389300) (lf 129755190755364) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626131) (lf 4496818200) (lf 945857082320945188) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 109956800512024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 102261024522298) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 115461539381308) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 98966985867316) (lf 7231925411090868355114) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 900805693824106524) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 119853210615884) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 972858892499451912) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4899086345) (lf 3375425) (lf 972870987395973132) (lf 4899086345)) (node (lf 90068884532266470469812234) (lf 1116971880478343184) (lf 972888583340376132) (lf 90068884532266470469812234)) (node (lf 14564270277) (lf 810743596881182766) (lf 14564270277) (lf 14564270277)) (node (lf 138554371817700) (lf 122610043158540) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222791) (lf 3375473) (lf 8117396136133673811988) (lf 11745222791)) (node (lf 133602945179827) (lf 94564442800152) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361377491) (lf 9298122882434240004148) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 122610043371558) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 107212853215260) (lf 1062957271447273508) (lf 12282159239)) (node (lf 3825655861) (lf 138546787287064) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057755) (lf 119852807848000) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 118760409915460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 102265520750650) (lf 8707854088174666743850) (lf 86441664369572614215221262)) (node (lf 95509714816837451367415836) (lf 1116978477548601372) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693605) (lf 7516979284) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 9002758780282980319240) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 6789203534629336137736) (lf 90117)) (node (lf 1826977) (lf 109964249595968) (lf 9002839868166017318962) (lf 1826977)) (node (lf 516151) (lf 85769423945756) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 117655261151318) (lf 2007269) (lf 2007269))) (node (node (lf 109960357789828) (lf 3522881) (lf 828739301277106188) (lf 109960357789828)) (node (lf 129205167038635) (lf 702640711807500304) (lf 8117513256112264724548) (lf 129205167038635)) (node (lf 1646729) (lf 837765193303277614) (lf 1646729) (lf 1646729)) (node (lf 138554371768492) (lf 1098983321835044876) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1224988445433233416) (lf 3506545) (lf 7453367392674450538516) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 95661806960664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 1116991671688233012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 1098983323579875366) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 89620667432988) (lf 990902974870536228) (lf 31337759285257)) (node (lf 66524816023607) (lf 136347495825432) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 113255335444544) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792886373586534460) (lf 1098986074036666436) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1597579) (lf 3490073) (lf 990866690986704904) (lf 1597579)) (node (lf 4362346521) (lf 13087146048) (lf 882806686598266936) (lf 4362346521)) (node (lf 1663171) (lf 8043591158634331406380) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1004384089891045384) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3244363) (lf 8707745985290935238668) (lf 13624369291)) (node (lf 33538124849165) (lf 837748699823554576) (lf 1062968273408983122) (lf 33538124849165)) (node (lf 8634058124478159274122) (lf 95663954755630) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713644) (lf 122610043224084) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3422773267) (lf 3416479) (lf 9003001981259928535060) (lf 3422773267)) (node (lf 33538930286629) (lf 837769590141796376) (lf 33538930286629) (lf 33538930286629)) (node (lf 12617996332616565440534) (lf 1135007169977516086) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515448) (lf 118759201955890) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 927836092177694764) (lf 7231925408891845099558) (lf 12550627475)) (node (lf 136351858475188) (lf 810733699934355484) (lf 136351858475188) (lf 136351858475188)) (node (lf 105181121531399715726917660) (lf 1117012562409111616) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1056879) (lf 990907373118521426) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8707854069482969071624) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 113262784675918) (lf 9002902921859335503928) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 981879282807078956) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266859) (lf 118756383383560) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720907) (lf 3424599) (lf 801722100888141844) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 79170474967056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 43435743043599) (lf 837768493180338228) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 108858027065380) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496389) (lf 89619862126608) (lf 828760191729549348) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 109955995140120) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16644776150) (lf 1116994970222854202) (lf 16644776150) (lf 16644776150)) (node (lf 17249018073) (lf 122610043519032) (lf 17249018073) (lf 17249018073))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 972885282792177702) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 9297996768450533867548) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450695200) (lf 109958679756872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 7231754255613330292744) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 990868890009763852) (lf 13355835527)) (node (lf 3825508361) (lf 783705503086870544) (lf 1062957271447273532) (lf 3825508361)) (node (lf 180324806475784) (lf 963864884700430380) (lf 180324806475784) (lf 180324806475784)) (node (lf 68727060930637) (lf 105012756185100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154255887) (lf 3539297) (lf 6789203541226405904404) (lf 3154255887)) (node (lf 1409168) (lf 927827290380009496) (lf 1409168) (lf 1409168)) (node (lf 1728595) (lf 98963563315252) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 860280998456541222) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966046916740) (lf 113262784528408) (lf 107756703416356) (lf 98966046916740)) (node (lf 101717107859607) (lf 5637767192) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1135009369001164858) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 120959097602108) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 100066497396790) (lf 972878685990748202) (lf 270363)) (node (lf 35738221977629) (lf 85768350040092) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 138546787516492) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 74770817515528) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 828737102253850632) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 13086851136) (lf 1098976173398392882) (lf 1826971)) (node (lf 1564847) (lf 1134992876326748188) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1135026961187209306) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3260741) (lf 972878683977482252) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 6641602564839673528336) (lf 1098997069488488516) (lf 6862972516324592599178)) (node (lf 50032947060747) (lf 900815587818078254) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 860278798225293332) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3277173) (lf 8707745989688981749780) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 1135002771930857496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 837769590544482358) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 118760074985514) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 1134996726765027356) (lf 1098993765584617508) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 6862963500321660567580) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 1117005965339246656) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 118760544133190) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3522845) (lf 7748515291257270468616) (lf 1089541)) (node (lf 6510092321) (lf 138551552344128) (lf 118759604322360) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 6863008545114027376684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999689) (lf 860278797419986952) (lf 16711999689) (lf 16711999689))) (node (node (lf 15944059559947) (lf 3359055) (lf 972888579582279692) (lf 15944059559947)) (node (lf 11068532865973856059428) (lf 9297996761853464100880) (lf 1062970472834891868) (lf 11068532865973856059428)) (node (lf 59929625469003) (lf 6863008549512073887796) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 91265840758820) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3383707) (lf 909818389160312868) (lf 12013707411)) (node (lf 64325255864357) (lf 927841584031383576) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 963870381587464246) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130805) (lf 105015708975160) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373275) (lf 94568939520044) (lf 828753594928267302) (lf 14698373275)) (node (lf 16644513972) (lf 9297969746852769595420) (lf 16644513972) (lf 16644513972)) (node (lf 138553297944732) (lf 138546787385408) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 120960775348316) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 7748299120674179547148) (lf 13221666949)) (node (lf 56628540203047) (lf 13087146068) (lf 972892980581646392) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1135001672419377196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1098983321566609416) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 3490139) (lf 945837291111481364) (lf 95117487743109)) (node (lf 16040452267) (lf 1134986279256752144) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 927840484519837748) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 115461539381284) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 95668450738200) (lf 118759201587236) (lf 46732801155093)) (node (lf 1499191) (lf 117653516058648) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 102260219150394) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812229816) (lf 1099000916973879352) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230805) (lf 107214061436974) (lf 8707773021182350671910) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 963856087936139292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 119852807913548) (lf 827459) (lf 827459)) (node (lf 1958111) (lf 8707493781512778776584) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 972868788372684812) (lf 7305658333200028598407)) (node (lf 1400875) (lf 79169132363792) (lf 118761349333052) (lf 1400875)) (node (lf 1646791) (lf 1135001672419639340) (lf 1646791) (lf 1646791)) (node (lf 110016824881924623630630956) (lf 891789698409218060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 3342691) (lf 9002812830075578630164) (lf 5301985295)) (node (lf 63225878470707) (lf 1116978477548142616) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 927840485727911988) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028021) (lf 882810541465698342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1677910035) (lf 13087146008) (lf 120952453562404) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 136347495530520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 109957605818432) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 134153237332028) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221207) (lf 981884785264377910) (lf 1062942977796046890) (lf 221207)) (node (lf 68723839311901) (lf 927827291588378652) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 113257214640206) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 990866690986508296) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 972878683709046792) (lf 1335429)) (node (lf 1564815) (lf 5637693504) (lf 972885283597484082) (lf 1564815)) (node (lf 11806492703664705601568) (lf 6715425585324827770924) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986798663) (lf 1135043453861691504) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033517067) (lf 3211591) (lf 909804095509331980) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 6862999522521609830416) (lf 972892981521170502) (lf 8633913991695749628042)) (node (lf 99740291233316286277107722) (lf 963865983540789294) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 81370236289044) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715085) (lf 3375481) (lf 972892978165727252) (lf 10805715085)) (node (lf 31339638579221) (lf 900818886352863256) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 9297996782744185028662) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 105015306321970) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 819749701120606252) (lf 1062970465587003428) (lf 3959660571)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 6443139136) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 118760813355082) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 9002893888271801679880) (lf 4630585349)) (node (lf 303139) (lf 117658683621452) (lf 7453367412465659838520) (lf 303139)) (node (lf 125357748953282) (lf 837764093791649836) (lf 125357748953282) (lf 125357748953282)) (node (lf 15436906696) (lf 1004403881100640264) (lf 15436906696) (lf 15436906696))) (node (node (lf 42333143965709) (lf 3162451) (lf 972892977628856332) (lf 42333143965709)) (node (lf 130303739125901) (lf 79171280175120) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 8043600170231632674868) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332403) (lf 105015708942372) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 10939367491) (lf 1098969576328445988) (lf 12013756563)) (node (lf 64325524299797) (lf 1116992771199516696) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061571270) (lf 981884780768084022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130745) (lf 1004410481391730744) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537319477269) (lf 1135001675037114412) (lf 8707691956389057855526) (lf 33537319477269)) (node (lf 32439015923739) (lf 9150404801462079504412) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 109956800544840) (lf 778327) (lf 778327)) (node (lf 909407) (lf 134154915053663) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 747674506507878412) (lf 4764803079)) (node (lf 127005875364007) (lf 119857707090010) (lf 1062968271664152632) (lf 127005875364007)) (node (lf 127008023109831) (lf 94564443062316) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 105012755988492) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3342685) (lf 747678906030800916) (lf 702640716170477700)) (node (lf 131403384971431) (lf 1134986279256850448) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040714383) (lf 98963563216948) (lf 16040714383) (lf 16040714383)) (node (lf 66528305913909) (lf 14967046180) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840614172431630340) (lf 107214597963800) (lf 882806686598234148) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 136347495432216) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 1135009369000869946) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 108858027065404) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 837768497676632116) (lf 1098997067475222566) (lf 121506840682637)) (node (lf 68723839311931) (lf 1116978477548437532) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 138546787287116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 666607515668217864) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677795333) (lf 3309885) (lf 7231889365801174908940) (lf 1677795333)) (node (lf 90067113590792198824411146) (lf 981863889643962384) (lf 1062970465587003452) (lf 90067113590792198824411146)) (node (lf 14564270277) (lf 810743595539005486) (lf 14564270277) (lf 14564270277)) (node (lf 110016824881924623227781164) (lf 945832893937762316) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13892722831) (lf 3260781) (lf 7453313349478921994260) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 94562295316504) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 98963563380788) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513076) (lf 945860936248999974) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 819744752848519196) (lf 945863679390810148) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 6443139096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 113254932774976) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 945863686705791044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 1135007172595253302) (lf 8707773023381373927466) (lf 778263)) (node (lf 68723570745373) (lf 981870486714220572) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 117654187327572) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 7231871349203642138632) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 882780298319200264) (lf 1335431)) (node (lf 2214830097) (lf 119859854393408) (lf 972886383109128242) (lf 2214830097)) (node (lf 614467) (lf 810742496027377708) (lf 614467) (lf 614467)) (node (lf 1958119) (lf 14497079391) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 3342663) (lf 7453367388276404027404) (lf 13624254603)) (node (lf 59926403964965) (lf 810727103401459728) (lf 1062968272872112202) (lf 59926403964965)) (node (lf 1053962173398212802) (lf 1116988373153087534) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 909808494965243924) (lf 16040714415) (lf 16040714415))) (node (node (lf 1319057) (lf 3539321) (lf 990910675210174484) (lf 1319057)) (node (lf 64325524299827) (lf 98962489376792) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 100061195796534) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1004410480989077554) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 900814494413422636) (lf 7453250308979743342630) (lf 10537361555)) (node (lf 66524816023577) (lf 783712102170083356) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718491165) (lf 117654187327552) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054703836) (lf 118761350226002) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 9002956938666584981512) (lf 2483200005)) (node (lf 1368227) (lf 13087146060) (lf 8707746009480191049784) (lf 1368227)) (node (lf 125357547602052) (lf 900814488306450476) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 909801897895477256) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3342675) (lf 1098997065730392076) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 900799095412162576) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 9297978767246163886132) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662547) (lf 107764957872164) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 878296495001272336) (lf 891806189405683748) (lf 15944596496403)) (node (lf 134702322573461) (lf 102259682131992) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 927843783054721082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 1004418177973239864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 95668450885678) (lf 990883183661121574) (lf 51131384569877)) (node (lf 94905178124557991190806554) (lf 837755298235498524) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 927851480844189768) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 630578717038575624) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 882782497342259212) (lf 10134560903)) (node (lf 1035927981061849222) (lf 138549404860512) (lf 9003074058645175894072) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 927836087681400876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 765688908842614796) (lf 1941613) (lf 1941613))) (node (node (lf 774704907479523460) (lf 3440993) (lf 8117315071340380995604) (lf 774704907479523460)) (node (lf 1425580) (lf 837755296490422296) (lf 1425580) (lf 1425580)) (node (lf 13826064528) (lf 900818887963639860) (lf 13826064528) (lf 13826064528)) (node (lf 112434676557187077582258228) (lf 129749620613156) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99516339626117) (lf 13086752792) (lf 118759604289572) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 109957605818392) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 1135009369000935482) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 115455096930364) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 98961684193332) (lf 8707664936990316838954) (lf 990879889489084564)) (node (lf 33539064438813) (lf 900805694897848348) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 1135026961187029068) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 9002677715489687502856) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4899151881) (lf 3408193) (lf 8117333081340843999244) (lf 4899151881)) (node (lf 102816082665643) (lf 1134986279256260624) (lf 8117477227315245695044) (lf 102816082665643)) (node (lf 119310502109321) (lf 9297969756748374245422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598572) (lf 990896930777956364) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13892706439) (lf 3408241) (lf 8707691946493453205524) (lf 13892706439)) (node (lf 102816485367955) (lf 94565516541976) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 981883681256456244) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748852) (lf 990896932522786854) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642887) (lf 89620667269148) (lf 1098986069003108388) (lf 14429642887)) (node (lf 31339772813337) (lf 119853210615832) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 6443073600) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 122610043617348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 102265520816186) (lf 828760191998033970) (lf 1319067)) (node (lf 95509714830349899516968988) (lf 1134992876326518812) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852564549) (lf 136347495694420) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 6789167505832317108232) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 7231925392399170682888) (lf 155653)) (node (lf 1269911) (lf 5100797987) (lf 882803388063383602) (lf 1269911)) (node (lf 516143) (lf 1116978477548699676) (lf 516143) (lf 516143)) (node (lf 1876165) (lf 119854284406874) (lf 1876165) (lf 1876165))) (node (node (lf 109960827576454) (lf 3547567) (lf 7231952416195958210572) (lf 109960827576454)) (node (lf 129204227498123) (lf 702640712344371216) (lf 9002956971651933814852) (lf 129204227498123)) (node (lf 14564270217) (lf 837765193840148526) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 105013292859412) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784716) (lf 3539313) (lf 7748515297854340235284) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 95662612267032) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 1135006070466150452) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 105014769451050) (lf 8121147447) (lf 8121147447))) (node (node (lf 84626873552489231146975240) (lf 107212853477404) (lf 1062960569982205988) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 138546787516440) (lf 3825655833) (lf 3825655833)) (node (lf 51133398229021) (lf 981897974504865856) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245805) (lf 909835982755938374) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1062924286098374664) (lf 1335443)) (node (lf 6509830169) (lf 136347495432227) (lf 891813885987225656) (lf 6509830169)) (node (lf 1728707) (lf 810742497369554988) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 105012487553032) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3293515) (lf 9002893890470824935436) (lf 13624500363)) (node (lf 59927477723173) (lf 7379535378184181071888) (lf 1098997070428012626) (lf 59927477723173)) (node (lf 51132458688581) (lf 95665028595758) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 990873288258060308) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570453523) (lf 3506557) (lf 765703198936973348) (lf 5570453523)) (node (lf 33538930286613) (lf 100059853537304) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672278) (lf 100061195894838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583224) (lf 122610043469874) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14698111123) (lf 927848737165393964) (lf 7453286337776762372134) (lf 14698111123)) (node (lf 136351858475188) (lf 810733700471226396) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103053766813) (lf 1135026961187029056) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 1062964968028889170) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 6789068428839538032652) (lf 13221568645)) (node (lf 1368103) (lf 119857706909780) (lf 972888582535069752) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 94564442964012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 122610043125768) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743115) (lf 3490135) (lf 828743699055018004) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 79171280273424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339945998) (lf 9297996781644673400884) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 122608834625572) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 107212048171024) (lf 97860561813540) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 5100797976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16644776136) (lf 1135009369000771642) (lf 16644776136) (lf 16644776136)) (node (lf 17249018041) (lf 1062954527768805432) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663780156267462668) (lf 95668451049518) (lf 8707745999584586399782) (lf 85837127663780156267462668)) (node (lf 1126004372998078634) (lf 85767007764508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585337444088922144) (lf 1135017065582428232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 7453115184498247565320) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 1062926485121433612) (lf 11208417415)) (node (lf 162731479318564) (lf 810727101253746704) (lf 1098986069003108412) (lf 162731479318564)) (node (lf 13490512069) (lf 981879283209945132) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 76972189777932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 3162467) (lf 801722101559345172) (lf 5301739535)) (node (lf 1466419) (lf 85767544340504) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 1116991671688069172) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 860285396503117862) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 810733704834072708) (lf 10939531288) (lf 111055640952868) (lf 810733704834072708)) (node (lf 135802102669479) (lf 119852807847960) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 9298276008120105762874) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 120952655151164) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 107214598045750) (lf 8707691958588081111082) (lf 270359)) (node (lf 68723839311925) (lf 85769423781916) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 113256140800078) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 882780298319003656) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 7231952413996934955016) (lf 1106053)) (node (lf 1237135) (lf 113260637044800) (lf 7305793456577180106802) (lf 1237135)) (node (lf 11806208975238779568160) (lf 9298275991627431346204) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 136347495825504) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3293509) (lf 8117396131735627300876) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 774698305040252944) (lf 8707854102468317904964) (lf 8633913991695816810658)) (node (lf 99740291233317385855918146) (lf 95662612414510) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 828743701672427540) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187983) (lf 3309941) (lf 9002893894868871446548) (lf 1187983)) (node (lf 1482805) (lf 819754091852234776) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 837769591349788726) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 990896932791222314) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598984) (lf 783720904101576748) (lf 120960775323684) (lf 10330428900450345598984)) (node (lf 35737953542169) (lf 774704902110019612) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555767837) (lf 1135020364117164096) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 990900776048754758) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3359007) (lf 972885280778911752) (lf 872488965)) (node (lf 10805813393) (lf 109964249792584) (lf 990893079265771576) (lf 10805813393)) (node (lf 97926681079912863791333380) (lf 819749694476828716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711983305) (lf 747672311309844488) (lf 16711983305) (lf 16711983305))) (node (node (lf 42332338626571) (lf 3408207) (lf 8117477196528920117260) (lf 42332338626571)) (node (lf 11068532865973856059404) (lf 79169937997840) (lf 1098999269853921372) (lf 11068532865973856059404)) (node (lf 51132458688525) (lf 819754092523339828) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 105014769303588) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3441023) (lf 118758396182564) (lf 14161191059)) (node (lf 64325255864341) (lf 100061195714584) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 100062001266742) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 122607895019576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618171440365453450) (lf 107213927219244) (lf 7231952430489609371686) (lf 8043618171440365453450)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 16913244316) (lf 136347495825472) (lf 16913244316) (lf 16913244316)) (node (lf 1007711) (lf 129756869156972) (lf 1007711) (lf 1007711)))) (node (node (node (lf 882786900221427845) (lf 3391789) (lf 972858892767887372) (lf 882786900221427845)) (node (lf 56628540137479) (lf 138549404860500) (lf 8117513249515194957880) (lf 56628540137479)) (node (lf 118211393167559) (lf 900814489917128748) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 1098953083654496264) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293082253) (lf 3178845) (lf 118757188206612) (lf 95118293082253)) (node (lf 11745419407) (lf 963849491537641488) (lf 11745419407) (lf 11745419407)) (node (lf 13893197967) (lf 98961684168756) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159701) (lf 122609640030244) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46732801187861) (lf 107214061027352) (lf 990889780730806308) (lf 46732801187861)) (node (lf 31339772796967) (lf 119852807749656) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 102261024456762) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 107764957872188) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 95668451278894) (lf 9002956955159259398182) (lf 121506572230797)) (node (lf 35738222026805) (lf 981870486714056732) (lf 35738222026805) (lf 35738222026805)) (node (lf 876647) (lf 6443139148) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 666607514057605128) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122313) (lf 3522875) (lf 8707610877302113878028) (lf 1122313)) (node (lf 32438747504683) (lf 79169937670160) (lf 120960775323708) (lf 32438747504683)) (node (lf 13490512009) (lf 6715425586424339398702) (lf 13490512009) (lf 13490512009)) (node (lf 110016382146554406048989228) (lf 909832137485139980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956875) (lf 3539303) (lf 828743699323617300) (lf 9731956875)) (node (lf 92484965266054652776169490) (lf 1134992876326060056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 63228026183699) (lf 963869282075836468) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641205941) (lf 882796792805621798) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1677910023) (lf 774708756574732316) (lf 129749620326436) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 138546787221528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 109958679560256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 134155384815676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 100066497658934) (lf 7453367404769078444074) (lf 221199)) (node (lf 33538661785629) (lf 9150512887853136592924) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 1117005965339394126) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1062924286098178056) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 8117396129536604045320) (lf 1597573)) (node (lf 1826959) (lf 13086916672) (lf 8117450195821876772914) (lf 1826959)) (node (lf 11806492703664705568800) (lf 6862999537914772619308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 105012488036360) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3227975) (lf 118756651532300) (lf 9597722763)) (node (lf 1417261) (lf 810727102059282448) (lf 1062968272603676742) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 981880382318706734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 882810540257738772) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3424633) (lf 8117513229723985657876) (lf 10805715085)) (node (lf 64325255864371) (lf 98961147199512) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 900819985864589366) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 122607492366386) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 837764099630121004) (lf 1098999263142838308) (lf 6107144219)) (node (lf 66524279119897) (lf 6641611578635998052380) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556749) (lf 7516880960) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975724) (lf 118760812568650) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 972888579313844232) (lf 1409392645)) (node (lf 319523) (lf 10939531340) (lf 7748515317645549535288) (lf 319523)) (node (lf 109964384813188) (lf 837764094328520748) (lf 109964384813188) (lf 109964384813188)) (node (lf 136354878750920) (lf 882810539452432392) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 42334217707533) (lf 3195219) (lf 9002956940865608237068) (lf 42334217707533)) (node (lf 15906218125) (lf 79172353916944) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 819754094670823476) (lf 59928551661581) (lf 59928551661581)) (node (lf 7718199347) (lf 122607894986788) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 10939531331) (lf 828755793682972708) (lf 14161240211)) (node (lf 64324987297813) (lf 1135007169977434136) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191327264458147414166) (lf 100063075106870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 1004411580903374904) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477261) (lf 810743601377476654) (lf 9002839861568947552294) (lf 33537319477261)) (node (lf 67623924949035) (lf 837755296893321244) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 981894675969966152) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 134155385634932) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617368583) (lf 3522863) (lf 765688905285795852) (lf 2617368583)) (node (lf 127005338427527) (lf 1135026963804553306) (lf 1098997068683182136) (lf 127005338427527)) (node (lf 118211393151111) (lf 94565516804140) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 76972189581324) (lf 16846250155) (lf 16846250155))) (node (node (lf 774698310208405636) (lf 3318163) (lf 7231871355800711905300) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 774704900767711256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1116991671687970868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 120959097602084) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 4295254040) (lf 891813885987192868) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 138546787123224) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 927843784262795322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 111063492804668) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 98966985769012) (lf 9003001991155533185062) (lf 121506572181645)) (node (lf 33539064504365) (lf 1134992876326354972) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 981902372551442508) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 7231790284410349322248) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677860873) (lf 3326269) (lf 7305676342096147333132) (lf 1677860873)) (node (lf 90068884532267570048622626) (lf 79171279847440) (lf 1098999263142838332) (lf 90068884532267570048622626)) (node (lf 1646789) (lf 810743596075876398) (lf 1646789) (lf 1646789)) (node (lf 139104127639725) (lf 118760074739724) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3342701) (lf 7748461254658811691028) (lf 11745222795)) (node (lf 102816619602099) (lf 94563100622872) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020455122562727954) (lf 1116991671688134708) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863540) (lf 118760074952742) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 118760409694244) (lf 12282159251)) (node (lf 1515577) (lf 7516880920) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 5637767232) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 945863680263340100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 516111) (lf 102265520652346) (lf 990910676686569514) (lf 516111)) (node (lf 95507501207548606221221916) (lf 85768350105628) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852630117) (lf 1135024762163740756) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 972868788104249352) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 909801896486076424) (lf 1597575)) (node (lf 4362346525) (lf 10939531328) (lf 990910677223440434) (lf 4362346525)) (node (lf 680003) (lf 7600869300864496861228) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 630578720997998600) (lf 2023655) (lf 2023655))) (node (node (lf 11476787339) (lf 3424585) (lf 7748515293456293724172) (lf 11476787339)) (node (lf 33538124898317) (lf 810727104206766096) (lf 8707854105766852788298) (lf 33538124898317)) (node (lf 981897982089117834) (lf 1135002771931004974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1076488969238724782) (lf 945837291984273428) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 3187075) (lf 1062968269248233492) (lf 1204243)) (node (lf 29140480991253) (lf 98963563118616) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509764628) (lf 100062001102902) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2039929) (lf 909824987639660594) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 900827139401121836) (lf 8117333095634495160358) (lf 10537361547)) (node (lf 8120639513) (lf 6715425576528734748700) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715726983244) (lf 117655261069376) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609204256988) (lf 118761349439570) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 990910674404868104) (lf 4630683653)) (node (lf 1400995) (lf 136350381572172) (lf 9002893914660080746552) (lf 1400995)) (node (lf 1630279) (lf 94563100786732) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 945860934235734024) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136398098442) (lf 3424597) (lf 8707854071681992327180) (lf 81000834017453136398098442)) (node (lf 61026049810471) (lf 900799095949033488) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601153036) (lf 837768491032854580) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 107758515421220) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 878297594512916496) (lf 118758664650788) (lf 46730922074131)) (node (lf 134702591025301) (lf 102260219002904) (lf 134702591025301) (lf 134702591025301)) (node (lf 136903762043081) (lf 102260219052090) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114393) (lf 118759604346936) (lf 16712114393) (lf 16712114393))) (node (node (lf 51131384569869) (lf 107214061174830) (lf 1062940778772791334) (lf 51131384569869)) (node (lf 102816351084699) (lf 837755299040804892) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922204) (lf 109957605916744) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 6272523563778688778248) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 891789696731217932) (lf 11208302727)) (node (lf 3825524773) (lf 138551552344160) (lf 909834881834975292) (lf 3825524773)) (node (lf 8486466154191170060422) (lf 94564443127852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 860285394758287372) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3473761) (lf 8707610881700160389140) (lf 1171471)) (node (lf 11678351504) (lf 85766202163224) (lf 11678351504) (lf 11678351504)) (node (lf 13826064528) (lf 98961684267060) (lf 13826064528) (lf 13826064528)) (node (lf 112434528969722038816768052) (lf 134153237332004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 109964249595928) (lf 990893079265738788) (lf 810733704834072708)) (node (lf 101717107957927) (lf 109958679560216) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 981886979791339578) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 14497079356) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084556) (lf 98966986162228) (lf 828755793951522858) (lf 990879889489084556)) (node (lf 68723570860077) (lf 85767544733724) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 7516979276) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 765686706262540296) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79174032212100) (lf 3440961) (lf 8707628891700623392780) (lf 79174032212100)) (node (lf 96218878664843) (lf 6641530507245635469328) (lf 8707773037675025088580) (lf 96218878664843)) (node (lf 13490495625) (lf 6863008546213539004462) (lf 13490495625) (lf 13490495625)) (node (lf 130307833233580) (lf 990868890211549196) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892968591) (lf 3441009) (lf 9002839851673342902292) (lf 13892968591)) (node (lf 133603213615283) (lf 1116987273641295896) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605092909203) (lf 981883682330198068) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 990883183862710310) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 89620667334684) (lf 118760543928356) (lf 14429905047)) (node (lf 66524279136309) (lf 7516979224) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294605) (lf 7516815424) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 990899676537126980) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 102265520914490) (lf 7231952437086679138354) (lf 1319063)) (node (lf 1564735) (lf 963856088607408156) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 138546787385428) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 765686707470549000) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 972875385174114312) (lf 90119)) (node (lf 1269903) (lf 10939367488) (lf 118759201669170) (lf 1269903)) (node (lf 1564859) (lf 1134992876326617116) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 1117012562409160794) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960827576452) (lf 3178821) (lf 7305739392490930634764) (lf 109960827576452)) (node (lf 102816082649227) (lf 702640713149677584) (lf 990910678431400004) (lf 102816082649227)) (node (lf 1663051) (lf 9150422825756193669166) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 81370236092436) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971784712) (lf 3178869) (lf 972885281584218132) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 95663149137944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 1116991671688364084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 882798991828877354) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330320810210796666888) (lf 89620667564060) (lf 118761349333028) (lf 10330320810210796666888)) (node (lf 8120639543) (lf 1135043453861691416) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 113256140750912) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 945864779774967878) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1098953083654209544) (lf 1597587)) (node (lf 4362346513) (lf 136347495456832) (lf 909828284765143096) (lf 4362346513)) (node (lf 1613893) (lf 810742498443296812) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 74773166325768) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 972886380558991372) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 837748700628860944) (lf 8707854110164899299410) (lf 59926403915789)) (node (lf 59928551710789) (lf 1116988373153349678) (lf 59928551710789) (lf 59928551710789)) (node (lf 202318730371182) (lf 1062930883168428052) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 10134659219) (lf 3539325) (lf 91263491948580) (lf 10134659219)) (node (lf 64325524332597) (lf 900819985864507416) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104422856248573974) (lf 100062001201206) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693423836756623416) (lf 1062947375842844722) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12550627467) (lf 94568939421740) (lf 8117369124431514189862) (lf 12550627467)) (node (lf 136351858475188) (lf 810733701276532764) (lf 136351858475188) (lf 136351858475188)) (node (lf 16913244378) (lf 7516979264) (lf 16913244378) (lf 16913244378)) (node (lf 1056831) (lf 1098993770618060882) (lf 1056831) (lf 1056831)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 7231790286609372577804) (lf 10000375941)) (node (lf 3691372583) (lf 10939531348) (lf 8117477220718175928376) (lf 3691372583)) (node (lf 98531217785703672605851654) (lf 94565516705836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 990866691188293640) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 3359067) (lf 81367887282196) (lf 95118293049483)) (node (lf 11745452199) (lf 1134986279256686608) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339913230) (lf 900818886352961588) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 111063492804644) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 1134996725959720976) (lf 882803388063301668) (lf 46731190542357)) (node (lf 134152566751380) (lf 113254932676632) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 900822185156345914) (lf 1794139) (lf 1794139)) (node (lf 141303956054201) (lf 1098983324787834936) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736230924) (lf 981880387217866798) (lf 9002893904764476096550) (lf 85837127663781805736230924)) (node (lf 1126004372998078618) (lf 927827290380304412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 1135017065582559304) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 972854494452875272) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 6789149493632830849036) (lf 13355901063)) (node (lf 162731479318536) (lf 819734300642705424) (lf 990902974870536252) (lf 162731479318536)) (node (lf 13490512069) (lf 94565516967980) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 882810539720867852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3154239499) (lf 3260771) (lf 7231925398996240449556) (lf 3154239499)) (node (lf 32439284441139) (lf 85768349646872) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026200147) (lf 1135006070465986612) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664576181) (lf 860288695038050342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966516703364) (lf 13087014936) (lf 115454224334884) (lf 98966516703364)) (node (lf 100617327796375) (lf 6443073560) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 109956263641152) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 129755190755388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 100066497495094) (lf 118758664798250) (lf 270351)) (node (lf 35738221912093) (lf 1116978477548535836) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 963883576398102606) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 945830694041714696) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 7453313342881852227592) (lf 1138821)) (node (lf 1564823) (lf 113262784528448) (lf 7453367409167124955186) (lf 1564823)) (node (lf 11806492703664705601592) (lf 6641611587432091074604) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927751) (lf 138546787516512) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885804043) (lf 3342661) (lf 8707691942095406694412) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 774698307187736592) (lf 9003002007648207601732) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 927837185984954414) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 1004403881905946644) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3342709) (lf 972886381095862292) (lf 9731940489)) (node (lf 33538930286643) (lf 837768490630152216) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 837769591886659638) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1062942977796333610) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345582600) (lf 878297596391964716) (lf 129756868476964) (lf 10330428900450345582600)) (node (lf 66524816023605) (lf 774704902915325980) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057741) (lf 117653516222528) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224653533) (lf 1062958370959122502) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 8117450172732132589576) (lf 1409359877)) (node (lf 10805805200) (lf 113262784528460) (lf 1062950674377441336) (lf 10805805200)) (node (lf 97926681115941660810297348) (lf 819749696624312364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136354878750920) (lf 801715506838388744) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 42332338626565) (lf 3457359) (lf 8707773006888699510796) (lf 42332338626565)) (node (lf 11611234445) (lf 79170474868752) (lf 1099008065946943596) (lf 11611234445)) (node (lf 59928551710733) (lf 819754093328646196) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 105015306240036) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3506559) (lf 990883183660941348) (lf 12013723795)) (node (lf 33538661720085) (lf 100062001020952) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1116992771199762486) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 882810542673657912) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 94568939651116) (lf 972878685722312742) (lf 1286173)) (node (lf 33539064487979) (lf 819740898383806492) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 138546787516480) (lf 794719) (lf 794719)) (node (lf 974959) (lf 129756868477023) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3359023) (lf 8707529812508821061644) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 117660831187030) (lf 9002956965054864048184) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 927836086473424940) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1099000913752653832) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 3244381) (lf 1098959680723779604) (lf 95118293049477)) (node (lf 16040452263) (lf 981863890047156240) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 981883680853590068) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 14497079332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83417800140907063963435012) (lf 98966985670680) (lf 1098976173398310948) (lf 83417800140907063963435012)) (node (lf 65424767508531) (lf 6442975256) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961290) (lf 102262098198586) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 107758515421244) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 1116988376039227438) (lf 990910676418134054) (lf 88521223348365)) (node (lf 35738222026797) (lf 85768349941788) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 7516880972) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 6124985639985762959368) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1140924423) (lf 3178813) (lf 6789167508031340363788) (lf 1140924423)) (node (lf 32438747488267) (lf 927820693310210064) (lf 129756868476988) (lf 32438747488267)) (node (lf 14564270279) (lf 6862999539014284247086) (lf 14564270279) (lf 14564270279)) (node (lf 110016824881924623630434348) (lf 909804096918732812) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9731956871) (lf 3178861) (lf 7231952420594004721684) (lf 9731956871)) (node (lf 92487031319406406334308386) (lf 810742494416699416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222141603906) (lf 981883680853753908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461493) (lf 891817740720455718) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 134148203708452) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 113256140750872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1117002666804314176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 891820484734795844) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 778267) (lf 107214598307894) (lf 8707746001783609655338) (lf 778267)) (node (lf 68723570810925) (lf 9298086840443081441308) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 1135020364117311566) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 1098953083654012936) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 8707691939896383438856) (lf 1138823)) (node (lf 8191210140627507527822) (lf 117660831105088) (lf 8707746006181656166450) (lf 8191210140627507527822)) (node (lf 565315) (lf 810742495222071340) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 105012756471820) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3260743) (lf 990868890009960460) (lf 10403029131)) (node (lf 33538124898341) (lf 7379508356586416799760) (lf 1098997069622706246) (lf 33538124898341)) (node (lf 129207314800843) (lf 95663954591790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 882786897200971796) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 3449251) (lf 8707809040083765051412) (lf 1187981)) (node (lf 33538661834789) (lf 98961684070424) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 100060658925622) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 882810542271004722) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127827) (lf 94568939257900) (lf 1099008059235991588) (lf 6107127827)) (node (lf 4362543129) (lf 6862972507520915324956) (lf 4362543129) (lf 4362543129)) (node (lf 51132995575837) (lf 136347495596096) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606975708) (lf 990902975072010314) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8707773004689676255240) (lf 2483134469)) (node (lf 352291) (lf 13087014988) (lf 972885284000137272) (lf 352291)) (node (lf 1026930679425286276) (lf 837764095133827116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16644882632) (lf 882780300131205128) (lf 16644882632) (lf 16644882632))) (node (node (lf 42334217805837) (lf 3277139) (lf 990910674673303564) (lf 42334217805837)) (node (lf 129753983303820) (lf 1116971880478670864) (lf 129753983303820) (lf 129753983303820)) (node (lf 59929625468941) (lf 819754095744565300) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577896691) (lf 12818284580) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 107212047581200) (lf 93462515236900) (lf 14161436819)) (node (lf 101716973740181) (lf 102258876825624) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 900822184887844922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018101) (lf 909832140437930040) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537050976269) (lf 819750800632234030) (lf 882796790993616934) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 837755297698627612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 109957605851208) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 1062970465587028060) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 828739301008506892) (lf 4765048839)) (node (lf 1035927981531652258) (lf 10939662432) (lf 8707854095871248138296) (lf 1035927981531652258)) (node (lf 8486466157489772093634) (lf 1116987273641558060) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 860278797688422412) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907479523466) (lf 3375457) (lf 7748380189865518874644) (lf 774704907479523466)) (node (lf 11745468561) (lf 783712100156669976) (lf 11745468561) (lf 11745468561)) (node (lf 13893181585) (lf 1135006070465888308) (lf 13893181585) (lf 13893181585)) (node (lf 112434676557187077582389332) (lf 120952655151140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371656237060) (lf 10939269144) (lf 909828284765110308) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 109956263641112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 9298086856935755857978) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 111057050353724) (lf 16980599019) (lf 16980599019))) (node (node (lf 720662262378037388) (lf 107214463828020) (lf 6789203553321033809962) (lf 720662262378037388)) (node (lf 33539064504349) (lf 900805692481929244) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 117654187327564) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 7748299118475156291592) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 7453250294686092181516) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 79172353589264) (lf 972886384317087812) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 8043591159733843034158) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 118756651819020) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706443) (lf 3285391) (lf 972878684514353172) (lf 13892706443)) (node (lf 100617462112403) (lf 94563637493784) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222074355730) (lf 1135006070466052148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 118758396649510) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429642899) (lf 89620667170844) (lf 990899676335603748) (lf 14429642899)) (node (lf 35737953558581) (lf 136347495596056) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 117653516156992) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 118760410701892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778255) (lf 107214866481210) (lf 1062968270724628522) (lf 778255)) (node (lf 95509714830349899919687724) (lf 85769423847452) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7315693637) (lf 119853210615892) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8707610875103090622472) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 945830694041911304) (lf 1204363)) (node (lf 6509830173) (lf 13087014976) (lf 1098997068280528946) (lf 6509830173)) (node (lf 1614019) (lf 810742496564248620) (lf 1614019) (lf 1614019)) (node (lf 1892551) (lf 860268901815189512) (lf 1892551) (lf 1892551))) (node (node (lf 13624270987) (lf 3162443) (lf 972885281047347212) (lf 13624270987)) (node (lf 59927477723179) (lf 810727105280507920) (lf 9003074068540780544074) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 95663149383726) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 118760074805268) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422724115) (lf 3375485) (lf 1098997066267262996) (lf 3422724115)) (node (lf 64324987412517) (lf 1116991671687872536) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 100063074844726) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623476) (lf 1004418177570586674) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12550643867) (lf 94568939356204) (lf 8707628905994274553894) (lf 12550643867)) (node (lf 136901614297269) (lf 6862999529118679597084) (lf 136901614297269) (lf 136901614297269)) (node (lf 105180088500219139439820828) (lf 119853210615872) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1056891) (lf 122610043732050) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 1062968268442927112) (lf 4630814725)) (node (lf 1466531) (lf 138549404860492) (lf 972886383511781432) (lf 1466531)) (node (lf 47834058006599) (lf 927836086473326636) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 945830694914506760) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 9003074034455920082956) (lf 81000834017453136196747268)) (node (lf 61026049810447) (lf 900799096754339856) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285601103884) (lf 837768491838160948) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 122608700391460) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 837759150552727568) (lf 990885382684229668) (lf 29139004465171)) (node (lf 101167217918100) (lf 1116994970222805016) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354006221000) (lf 102261024358458) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712114361) (lf 118760075100216) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127537679366701088780) (lf 95668450983982) (lf 1098969576328626214) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 837755300114546716) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348640) (lf 963880277863219272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105535) (lf 6789032397843495747592) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 909804095509135372) (lf 13355786375)) (node (lf 2617548809) (lf 702640708586242064) (lf 118760409694268) (lf 2617548809)) (node (lf 1646665) (lf 94565516869676) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 801717705861644300) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973579) (lf 3490145) (lf 9002758786880050085908) (lf 1140973579)) (node (lf 11678351504) (lf 900805692213133336) (lf 11678351504) (lf 11678351504)) (node (lf 1687696) (lf 981883680853688372) (lf 1687696) (lf 1687696)) (node (lf 112434676543674628493180980) (lf 134148203995172) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85771907383428) (lf 10939367448) (lf 1062950674377408548) (lf 85771907383428)) (node (lf 101717107957911) (lf 1135017065582231576) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 102262098362426) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 14496292924) (lf 16846315707) (lf 16846315707))) (node (node (lf 990878240020267148) (lf 1135006070465912884) (lf 7231952432688632627242) (lf 990878240020267148)) (node (lf 68723570860061) (lf 963856087936237596) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 136347495694412) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 801715503818375176) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 900799099506311300) (lf 3473729) (lf 7231925394598193938444) (lf 900799099506311300)) (node (lf 129204361732267) (lf 6862891436130552741904) (lf 9002920942854914785348) (lf 129204361732267)) (node (lf 1777865) (lf 819750793988456494) (lf 1777865) (lf 1777865)) (node (lf 138554371817644) (lf 1062954524816015372) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1187857) (lf 3457393) (lf 118757188403220) (lf 1187857)) (node (lf 102816619585683) (lf 1135001672419213336) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 9298140896832749518900) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147507) (lf 1062954526560845862) (lf 8121147507) (lf 8121147507))) (node (node (lf 963870385950048390) (lf 981874339434151964) (lf 1062958370958917668) (lf 963870385950048390)) (node (lf 4362543159) (lf 136347495694360) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605909) (lf 136347495530560) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 1062957277017636932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 102265521045562) (lf 7305739413381651562546) (lf 1319055)) (node (lf 532543) (lf 981870487116922908) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1135043453861691476) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 972870987127537672) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p34482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4282127c23500a2093a139c237011609ca856c6990d2a17c2215c4170855428611b808b04f1426e84d90ad2142129c85e50ada13642b425290a2a15b12ac84dd0af215a12c484d4cb9a5ee1ffa1bec37d278a4f1c656839b19714f1e1c0838919a94f161be8b1f161a0e0c58853c38faa1dfa452c41b0c8a22949df528d895a12a494653c180724ef29dfc237012609e29dec5f70861223646a888ca61f048401d83350a264c549878152902f235440b53bb873a1b7240cc87710314ee625884b31f954b2e31492caa76f05340e053b58c0218849be53b38f8a1f0c3e0825306e6083416a53b18d1a101407182c2a75f1f543a786630b061e049d6c6a52757248449188faa7531f6420853a78b5e1f842e1479d819a031c3ce806100511fee2fa80310ff54e962fa87750ce14e8e2fc863f046e022c9a4827725ee20d29d0d37d0fce1f3a9cfc7330e8a1f3a42bc91d10ad4e769ce86650cce37829cecc530cc631aa8d6d1ad04c6098489451ada35a097c8a9539ba73617f42fc9290a73745e42fa917aa73317c43718678a72f04dc283435788060d5a9afc3ff26bd4e56019842c84b308ec03482cf04b14e4e1ae92caa723026c24e538f8342067424e538d8b721a0c014819b042d4e2e43c93899256213a9c3c5af0b8606fc9c2c8d92707248c413535d8e0a4d729c0c6a726ff4bec455537d8eae1d542f840db8c9e1a7206bc0d7001e036a9bdc23b04b14de604d849ea59708ec96553778ca6127c24d80210eba17c29bac6030e7e18c29b9c7590b4a1e629b8c1950aa94dbe34686a6a6db1a3412382c4a6d7026c25053698b4a1e6a9b3c6010c9619f29b2c5af04564d7c2e193639102237e47088dea6c3100c1bf935f845610529aec403048e1a3416281f106b14d6e3a98199076d4d362db84070eca1f3a21bc04b086d4cce3638137060d078635b85f10e1a1bda0efc1df03f60782996c5d3269a19c2992c3210a36047c0aa48f1872e0e1468b44498c2e015c22447f38be6456c30092530c0649543029237007e1fcc91587fb84661fde19882a504851fce915883b0ff6223441c87f7121620dc3f988f10c0a48dc20b915b007e180c92a860124a617cc3ba82a5265a10c433893250c7a4912996c60324aa181491b860124a6456c2f985db0bae129c99684b1248a494499284a12666155c356924aa6b304440695329a2b64ca492a5357822e03529aac1af0a8e1da42d55353a66e20da992c51b0a2a143c87b9251249604b499253518fda221a9a7c29724554c962ed85d90a1e4c929a6c8ef123a23929a5c7730a321b7a9a4c233006e0a9c12153478c7a19b29a2d08b0952491299ec04126794d0e1198331052e090a9a0c11900f94cfe088807c81a303440e481cf042d4cf608880d4a67710b4338933991124cde48888f0a66b4c0c922533386624cc63ba86dea65f494c152922aa65b129c25a92450136422a98ec04126394cae3fb890b0dbd4ca6198922aa64f1c6c0be836ea64b492c2ab8504913f227c48e8886a647005c0078080a643227c48e8834a63f005c007931d822201fa98dc1d502bd4c662fd803d0a3610c298bc5130242055298ac5fd066a090a989c71b02fa14da988c155261f20e440ac8f710294c3644f891d0ffd4c2e39587370f9d244e0b88703031a1c9c430c82311c224620b3c40302de1c141ac872710c224ac48941618eb215b2043c16700220582042c087001a0212984c47f0c5e4c1e39887430f9d4c0e21193028ce718841b1806504b519be33985c70cdd4c16974815ca607195c052849ea6031d8c1e252ff81320b1c14752e98252049c10b52b98b761a6c26a479d8392073c0638217024e4ae23cdc79b0f6e1e7295cc23b01a600a40e481cf25714b1611f833b2589226646a8898886b107c21a4843a5d2210a97ec7b50d4e24a497dc92b11f1224648e889e8fdb1fb444852f98256058a97bc91d10854bd600f81648877182421d443588e610d245bc7f7116d4bce096815e9127007c0af485b8fee216a3f7c7ef11254bc620f8434a5df107c21c52ed88d618ca452c491114a212296ec033006200b401592dd25c6416a975c671113e4ba648e88eea5cf1f5435352e58c0a4b8e20f8475086d4b8620f860b08754b7e0958164914b1fec45252dd8c0a416a41fc91d107d4b6e42c88459222211296cc12d02c94b5e11285af00ea170c96ac10925a72374406c90110191a0e0bb817b005119fe34185d70cfd4b460bc817500514b3e3ac81a10ad94b3633480b509794b2e034825a83eb07d40f6875107721e04433892b123d104e1ff8412a593027416482928df70cdc09583068deb1bec2ec86f486fb4b24965839506fa2c92965d2c91a420dec5a952c9871e0ddc1c68b32a58f48dc284924aa58b04ac35e8306a48f07f410281dc8603067c18083c2a46748cc91c84a9248d48ce25684b324654b0e0ce81a1094149269619249096a48ca961c4af095248ea960c4b524b91ef63df87bd0396074410b52bf83fe081c0ee52bda4b20cc48ae52bb8a2a14249275143a2864aec95e916f0622482a8a1d143064e0c3c191914ea57b0c541959144a5774aec8a1d2bd06360cc48a152bda2c20c5c90152bba2a247ec18f9230a573019410b52b7809210ea95ac04702c94ace95990b909664aaa959c4b5096242da958c22b0821) (ReplayFast.packedGroup 6 0x4e1a98ac38726b917063ee85c082cf0e240b3530f8bea4d2a97fc3ff26c94ac6203941ca51b16dca034b338b624fea498c4af251924be25a93c0914b024c452492d880a4f2a495d3f1166524a611d93b492470ffc9d4492184664c3a48ec4172779245e15393a29223105c9ca490b8b624dc2480c03b262923fe2fe934291c31f949b048d588464dda465c03d2649125611e92fe85db08e4176441587fe1052161c405058509d611b827484f308dc13c4277846e09da201c41b09290c06204830086b3100c1ac42c5880a0b12248c41b09210d6e201835a8583101416042438466090a179c23905e50bbe11c82ee910b0ffc958441187fe1042207c3ff081d10361ff840c885b105c2164431882e10c2279c41d09e5111620c8444888f1064223444b8832112a277c41d09dd13de20e84f689e3107427845518b6215422aac5b10aa913162da84c48a9f16c42a74827910a209a441c885110521b6442886c90ab221442a4811910a20420fcc8e103f120a6470882891632384458487791c2232a407c8e1101d208e4708822801721dc005487590ee21d241ec8771079201643b880490bf21dc42f47f991aa1fe2401c8d5100522e646a88b891ef240447f48af920222ba428c90110a122f648b88bc9187245c461489d922e2272476c9231241232649188c89153248c4544869924621a2426c9231099239649588e48ffb24ac3fe48c79256231a45fc92b117d22ae49588aa90cf24ac43348eb91ee242a468c8f711a121c647b8870919f244446748a39222228a400c911100120ce48e88328fd724743f548b3923a22ca3dac9310f6923a649787b491cf24b43da48e592521ed230cc8ed0c31174e47385d2906723942e9483191d6174a417c8e90ba507e641881f8905b20bc0fc4827906607e23fec82d03f1002e3fe800a8ff31fe400547f58fea002a3f8c7f100151fae3f5800a8b87087c2d785c311b2248c4138193038224843a8877f11ae24ac4338321076d1fde11985f50fed100602592e2877710041dd43b788020eda1dcc4010771154e2d885528a4316cc29045258b661492291c5b30a45149e2d98526898f16d4263448f8836123a249c41b0925123620d848c89eb107427a54318b5e17022dec5af0b7916fe2d785be8877107c21d54118b6e50428e0c22b23814fe620393f88873107c21c41618b6e058295bc41f256d4f4e20393d2a7c710949f153938c524e4aa17c229274d4d7e3f2935ea77f19149df538f88464e3a9c8c42327214e5e3639396a6d7108c9b55319882e4c629a4c5f926914d6e200935aa6f3108c9bc44498832112221bc41f086d4c062039300a59f16949674435809610d216ac40b05a913562dd84d4851708f4145428f847a0a3a146c23d051915a62db85688867107c21944a38846128a24ec4230939126e211849a8df708fc37d436d88120db21b8c40906e10dce204837289ff109427f43cb880e0f2a1e2c40707890f0e20383c284b708ec12d42578476095a148c23d05214b2611e92c8860708fc1814307847e0c1a283c4250a0d1406212850088bb108422e453b8b7214ea29cc5b90a7114de2dc853686d710241b5436f88120dba185c23f06150c1611f8304861308fc1844293847a0a4a22dc42108b5115e210845688b3108422c449f8846127a250c4230941141621285048a6716e429945358b7214d22b8c5b70ae115b62db856c8ad716dc2b5456f8b6e15ba961c42325854f6621293d8a78b08f49e253138b724c4a999c23f26654c9e2049326a85b01249724673847619caa15c04b25c150a602193df02b9509e0c4942591b6207e48b881ea847454c28d9160a3a7188412d42598c52096286bd0d723a550862c593fca83f00f42174841922e2102462c8e11189218e48b8862a83b09ec1e1541b833e075aa0cc6dd282f10bc86fc88d1219435686a90dea82b02d496b5413902e2432a08c1a902c1503e07c80f5005110be20b842ea38316bc3f285c09a2b3454289850f220d3456889851b25012c9e68a8397164d43663ac85a50f2d34565a183851a29140e2128502a1af470c28d90d8a1ab435486b851b23814356289850f21a950361f3858d27f9502e10e83d12813064c0e052838a264a0aa03c1a901da085aa02c6010c69500e3ee94018b1a4fcc9ffc21f11c60704415c88510554ff611593e6a7f706643a984e50aa54fe63ad83c48b8b16bc2e24439808a10e29fbc6210c694fd646d8915922e24529f9c5af043e16342e053f1873a0e1c1cc8b24a7df03340ef53e58c4218c2954c2cf05b542c625384b521614a3e891928f0a224aa2281c6c70a052cce9f28b32a7db067406381d6a39b16e438b844f0a71437e86f91cd0a22471a281c1370a054fae9f58c050b122f9a9f5c58d0b2e377a9f4c3d1167d4f9e2d787e50b824d8c20943c7880e0f1a425c87710954f961cb83851a412cce599837f16a54f8e0968504a7c3005400e807ca7bf006403e53dd8b72150a9edc1a707914f662db85b909fd4f5e31386250f9d0bc611c82f0a7ab10940968502a7a71d6c1e34d519afe2f9c1e88d50a7a310942814b27964e0dfc5a1496192c20e5c50553cf8086020a9e6c42108de187c22d52fb8476188412b484fa5f6213a9e5c0e305890f2620383c8a793101c3ad83c8a78f067c0ee53c58cae02941484cb99972)) (q (ReplayFast.packedGroup 6 0x562e35d87910df156260eb81b72b0f2e845cf83d31755561604c828aab071c741d255718a524f52ab7c52908de55b630f845caad71ad409284f2aad3182c23dc47b087131b620384092ada3aa4ab78ee5060a4ccca8495690d7a3bcc7458cad18da3c0c14a8921072e55aaab7cea92ada1024ab78f03063e32b4ab88ee7072e2c32ac0c2430dba55f64758838aadf3aa4204956f18da180cabe4c6d8812102cab68c6d080e32ac7548c1304da3b8c146828b0c9a0264abfceff054e395aabed56d1dd2102465684071956080410483af07a23b8c5ce82b1055e075c77f8e57080232bc25a8eeaaaf70ebc771556d88120e84ab655738c0a1002ab6d56d2ae63b9aabcce2b2aef102c08c82e0aaeb1aec9f1557386fe0e14588557188120e82ab7c3112ad555b6ab48ee51d520c5c774556b87423b9aab4c40708120c14a8486bd1d163c0c19a8ea8aacf1a3435254858fc6089ca42556589fa14ea360c6c50d81558e3a88780aac302cc10d81c2a98703aca61555f896a441aaaec2252ab7062440f88db0b8903b607680ef0051518ea318414aab3064caabc751076d55563eb85792861554e11485c4aaa31c240b98358aa9f164c0e1554d82e21c0c292554b85ca55263658346aa8f17fc217554591b6237448a88f70e4e1ebc34f5543a5a200a417b836eaa830b941dd553f8d161a92a9dd53b273a319aa9ec38902de1c141ac553ba73a383c3348ddcaa7319943c1553782fa14eaa9ac74f283954ce112818caa631c0c391529d8336075a93dd09b126249ec25a929c826b04d40988216aa5f4a6c85c84a9251153cea79858f0b262b82a79cb6d0b222bb2959d2b3250d11de23b94f2aa5b120c31b552b8b1e16442c48bfaaa531f74a52c2252949549e11183e50fb20e3420855258fb21d3c2c194acaa47101c0cf8216aa43067c1e4550382e6540a1dcc3b910d321a443d551f81321934147545d845651723a9c7530332219c1dc551d8ea651ea9b8c19f27a54d9635e86f68c73166c33187d5043e4dc49b2941c8c6f18dc2ea8638a99f1f842c694ceaa374dc4969d2d3020953660cf94d8a93708a4a4d8106aa2354440d28302aa3301dc0c65511a66654441825517828a08640e05515843e4dc2a89c74f0f015446362856caa1f010c03f550d82ea0daa457c8af11b9542e173935aaa1304ac181550782fa14e248fc58b123d07d613681f4a83b1f5ca0e5505884a108c2b555038e120d5aa80c829038150f6a1e8106923f199448f536591ba1eac9b254ff90561dfa2e1c5930b8553f6402888e8093012421d54fb80864f2c01454f9a4e243fc28d925e80fb4f2c03e5407a80e50c2a7bc0eb04d60b0aa7ad0232376097c8b554f3808a4bc2a78c81f10fa105266ac21f028e33549f954ef8bae179c37b54ed8c061bda0dfc147037d53ae46488d8a9d321dc2aa54e78442539603a8106a9c7104c0e194e190522202a6fc0e502095376a4e842ea9b722fc46b85c4a9b309ec9e454b3832652caa6bc68d26da213c35254d58336067401454b387be52caa69c16f031950de12283709a0f23244564d0380f250da67ac19f279133962e28cd5a84a063a58fcd031a0e1f8466a8ce5163e33d497f54d18f721f043cc48f5900a23d2a67d4b7285d53363ad8798a9971f641e99484a99304b40b154c78e261f3aa62c48929871a4426246c18d821f3a161c6910585530601c80bea97f195414954bd83260f440e1547387d651caa5dc0e3020952e63eb9430a96f237447b936ea96b0faca4754b38ea20ee2a58c64d051952be3ec94ad88261e04a55c8ed10f552a603b8106a94f512435254a58b8a50940c654a380924bc2a41c7e32905528640f880aa93f07b4a42549d907a223aa4dd2d30b8952669c48806a92f1d4c2448554a92b09fc32c5493a88e0632a48d2d106e1523e10e859327cd52363b28570a917032c0628028a91305cc293545b8d16516aa43c04701a5521620994630209520ea349481a8961a92415c82b124d51fe0cc8753077151f683c82a723ed51ee0cc8554963f0e5c58f54798c424deaa3bc609086551d60b8818ca8e71f642095471834215baa37c68b098951b60ca858728d71d3c2aa54658bf24d4e153934926a619c248fc7d528ca50ba0fac7510f0207d448f938905851e8e0d587650add1aa60a381c08d471aa43d186a2a8d30874a33546591b2237447688f728c9519e3f18412a8cb1e043d586a4a8c7203c4404cf58b1233d2a30c22b0fca104ca2fc88111be1712a2ec7e50825516e07284c4a8b3203408354578d165156a2486a6a8a7180c31a545191ee1a9aa27c193038551363ac856ea897220c4825449a87e1712a23c823110110fe21f8462a88b06543a7944389ca154aa20c68b0d4d50fe46f8902a7474e8c083543d9156201aa1dc119010950e634882c4a86f041c9d186a6a86b22dc44554338e9e154aa0ed43128331e04a03c8ed11b14feea1792d3020d4fc646f9430a797016402d8216a7831fe441753bd8c0218c296ad2d5285d4ed60fc88e8a753041435293a3902224129ccc5fb28314e5630093e4a70f113429c537781ca041a9b8c7d70b2650c29b2c8f70d4921b643688e2a6c304dc3638308a6bb003400c8164a6971dfc2fa87808f3b011c3ce40d1808e03429a1c60727314cee20b933aa3a708ec8e95325843e) (q (ReplayFast.packedGroup 6 0x3bd441c88eb0f8a1f2435587f91e061b2409681671de2155c2d387690db21c742a247f9841e1f2435d873d0a7614fa21ccef5087211ac160447b8c0618ca21cc7c504123bd423d93cd09923bc42b8843888f711ac77a87c50412005c23d85710d67132426c447b88723bc4264849c8873569c0158e8b1d5231b418684350b523bac0d781d50bfe00fc72b82430952023441d8803017d0feea6e824282cf00ac74584a91cae011c98d402b82ce00acad88f0286b3155c9b5402b82ce00ac77d85171dd63bd4305847b2b7d00ae1fd816725b63aa401d802b18da0c34ad38439106a20ec42b8817029e3bd4359835906721d047748ee507a20fac17985c90d561fe437846b3a5b631b418683fb1d5200ec21c883b102e053c0d786ef0b590d667738167027231b4359835891cf024c32284928d673bd4754847b04c638aa1fdc3fb1de91ac604680be87f70fec204874107510fee0b3813918da3b9c0c18e2b1dea55a41acceeb0a223bccad2833e858314a42a041679dd24d6496d8439106a215c41c88eb18da0c34754803b1076205c0aa815302ce0b0478183fb1dfe34ec41b93372b4e00ac70c840707fa102c1e883eb0cd61f8cabf8ee706723b9417686b30d6205bc1ac8863190a1a34473557fa5b610e4636830d1d5200ec41d881702a600ac20384090702343a9acd2db087220d442b883911d631b41868ea9007620ec40b815502a6059c1608f03035e00ac20384091dd20f440db82f31cae3b9419c86bd1dce0c2c0c18011003e4d6471542c1805631b418682c10dbe0fac77443fb9d5200ec96d8c6d061a0fec77d84391076205c0aa802b080e1e447748ee387a20fac6ad4439ab4e3aa401d823318da0c3412189010be617fc7818eeb087256fa1fdcea90466102c7718f0307f655fc48043fb9d524b6c01d8c6d061a0fea771cee32b7d0fee1fd883aab7f38ac754840904c63b9c39f83a8aa7b569c1214ee39d5200ec636830d081656fc77585ff2b8220ec12182952a7a3b8c14c82d9021e395aae0cea925b600ec636830d07f7205c1fd8154ab7f182c21c55bd8aae169aaddc4070816193421d800f052556e630592b6ab6f20e447586d8ab4f0d3c774402b881600acabfc29505b554f614a8ea92b0a52c4abf402b82ce00aa1fdc1bb1dd1059e75485ff1dd617cc073c475086500ae754802b007631b41868243107620e443881671e06180cad380e72b6e1fe41fd8ee88ff33aa4636830d0076090c41b9337035e3ba40db81bb1cae3bec3c892b71dfe3bac69d8671094e14447788ef30aae16a2073c81725b63aa401d823318da0c3470c840707fa1024205815302aa08646cc8d3d1922346c50986eb032605bc6cb953d10ca07e407480e70ff1569e3b495a72b6f3bd401581671e0656dc77586032b6556de30185111dea3bcc39e95b58d761bc2ad9c4790865569e7548c6d061a00ac01d82431076205c96d8155080e34f41ef8ee885831abc1608ee4a5b7048408f8ef32b4a3b920b3cea918da0c34015803b048620e447592db02ce3b9435795a72b63146c77a8eeb2b5f11e4ad5c6050865569e636830d08121b74490c71d0751059e7548c6d061a00ac01d8243107223ac41d8817080e102416095a51dd23bcc98b851312421b7c36e876f07be059c68555a5880e1024acec1370d8e0c2aaccc64b0cf110e623a8438a5b731b4365802b08fb04e41a442c1880e102435586ad061604dc779402b9d163aa4636830d080e1024774834f05823b9419b833b02563b9c781830b0bfa1aac96d95930056090c41c88eb2b32567436e402b9d5200ac018803f1c5611f47755593880e1024095830b0d8e3bcc636833b2b263c0aacec4090d9e346c1c48b48ab33101c204812b06161b1c77986ab1d5231b419d8f030bfa0c3436f95938a1e55ee77a84351dd54b6e1608ee518da0cec19b95a49a7718fcacc8ee29a6f565405d42c19dd20d3cabb82c088fb180423e92ee8ee3000c002827925b60bca1a7cea9052a0a9414b95a685833aa471580311dd231b418682c12af60abc15a8ee31dfe0ebc2fc863f048620d441c92f710ae21c49df827907ea0fdc7788009035e1da43bc82f31df61ad477985570b550b067158ee91d5231b41868e19080e0ff4204840b1cae56ac6188d0b190234dc77f82b726925664ace826b107220dcac98871266e0fdc9d2876b0ee23c0c160833d069e3b9a69bc40b080e320432d8d410d1a34dc551892d109e1a8a69bc40b080e32042048d0b1c560ff435188f927124db40758d3b166e135c03d8d36ab573aa40188ee9075e3b8c3da80ff2b563bfcad6c2b1296156ae7548c6d061a17e49a49599107620dc40193372b3a03041ef8670ab3b12d477586052b39564e7548c6d061a4d2441b93370bf219ac3368775096a564c78147b588160b82160c68d058221543da557b880e30c4ac2957aab53043c16c5585880e102cac255a79dfe3b8ca58c407081652c29ddc3830702569a1c3c6af023e0e1c178885d10ae205c48393bb02a50e1e1c283872b4f054ca0986dcab4b3ba47738f030f8a1efc2048eff0f2a1dd4ad1cd23070a2d52ad0c6bd0609567e1e88cc4ab3b12d42008eeaab37022c05f5599880e102c31d863d052602947785597875e18fc8505595900220daac9d42b1dd55646204958f8e820e92ac6c1d52569) (ReplayFast.packedGroup 6 0x2440288ebb1ca63b2c238830d01b23b7419d86bd1c7a3a14185814f0a22004400f801908723a147598eb72b9e3ab401e8ed90c7e0a7c2e984a71d8e20bc40a888b085e117c08b890901023892484c45f08c22424760482f82aa054c0d7818301a6044471245d3807a101c218888f1112206499b81550ce20fac2e5c3df1a79036604895a500a2394c238830d1d76172cabc8e85080e10241858011023a007c00c8ecb0a1e1ab406c8eff0db9036601e850f0d5a105c483890d11d622cc40b888d09e60554217851f035e117c06c85d3105e1b5e15a8ed88ba700ac11a863b0bbe174c22e86171d81172e2e58ed90bce176415a867c8b97179c7758ead0bb21784ad28ecb0a1e1ab41868417005608d431f85cb000a3adc3ba86df0dae241c4468833086210bc30b84a708be3b0476381171213132426e45cb8bce3bac756863f0bb21784ad28ecb0a1e1ab41868eb70eea0a7c36f86d7121222e499b84f50b964e92417c6ad1c2d11c6ad2840708120c0ca8483050022047400f86bd08e11b5e20b802b046a243441786d70c2e1c74760846b0c5d385e28888b9111a13d498c85cb8a8e129c9b58ec688e33b747658ebb1d0a144401e86ab1d6e0ccc2e584711f723b622e5c7c50f7e1da43ca86df056a243406c8817035e4c5a238c51b007a101c19987752662331466b890d07a23a2a028c09100a217ec75d40518122569420384091d763b7435e830b060a0cec08e8ecb1d0a144401e85f70be617242e5802b046a101c20486bd06160c1400c830d1d6e394c76c95c91d5a385c40988b309e613d428f854702ce3b1c04987eb00a2015c7128ec10c3e11c422e4e1782aa06ec7678e171da90246172802b012217fc2fe8eee812302443da44db8082136a70fc011003e034a048c02b04ba02420a7c11d2b4d02460a78f0d0121385e3c8873d0de13856204874907510246015825f012239440878e1e812300ac01f95a5046a385470b8e711cc23a5471e8e83066a02444804e3d880e10247254e158056097c71e83351c2938f60878e3c9c971af419c83049c7b10247188e4b0e7e0ce41d14e158056097c01f95a51d2a090c0878e15012238f274ac2951c6b102c16d414f9e1a0b940158e671d2a3dcc0a7825f1c690246356851302421074015823507fa20d441d88391166205c47584f309ea4c5c0a986dd0dbe1c0c0b8874f0b0e065410c87d30e4e244c48c805110ee07e43f580910aa93bbe7778f8306723e9a71ac10f1c693dce18683351ddd053e7b98f7f029e3d327b9c40b2b95053e01d95a51ee60b942038409054a090c41d8839102e23ac9988eef1f061af419c830b1e5e004400f8019029e06bc069414f8242053c0c18f7726b238d2998c5130d5a4cc2786c02b080e1024a8483371e1a3e9e12e8f2e9f43092c13888329e1b10242039509066e0c34015840b007e3c34487883d04860974aea82952b523982786c409080e542419b802b1e1a09747304f0d8812101ca848337061a55e42f386ab02564b14ad282e5008e3e847d38eeb2b821b7caec8f050eee4c6c78655d98e3a1024aec892b1e55576638e803f11fe20ec446842f08be575e2ec95d38bc218d27dcc5d90bce3ee2ae0c02b04ba5702775c40708163baa7d3c02b04ba574a7d0c0471f4e011c287851526363e827dcc2b50d013e9e7d3850926363ee2ae9c409080e542419b830d2af21aac17295c12ba61b72aeac02b04ba097c71855d38812101ca8483372b4a0b94ae08f398a1e3ce2ae8c50f0db9573e1579584ab9b045c06955cb856a0b7aae4c4070816193477555c7822e1ed23b8c3af0ee139b672c8ea91cd9571602e93cc9dff1c7477f55c38d764f42ae0c4091e8e4b14788402b8a7e00aaadfc5e7052556c639e862eab4f048420384092b4a0c2c35e8fa6ab43177c3405593966e0dfc59155918bbe19e2abfc3492af20d02abdc6070de2179c33c5579880e1024ab4c12b061554f608893cd80864d66240807ea5ff21840c452db8eee1b7a78bc64b26f13c0e30387910de13bfe204892b07523aca77dc1af0b591bce2f386f29deb56447674ef3861e3ada778c00d0032058a777c40708123e0cad08f169dd702641494ee98bbe18349bc84c1088d3b9e04580ba9dcb045c1704ea9880e102c474c657014a0a4a462c8c511d13a2e40b81549caf10244954e2b8c8a124270cc30d074134ee2ef849e98db1f942bb92fe8ff316d407581f88a7f102420592fa82cf192c9b5402b80563a2c0b3957a89b701fc1a7c01701a5059e0b38efb069e12c42598eff1cae10e620582b5022e0b7a1a7cea9007e17fc0b38efb00563a2c636830d0872142428a8ef51de63c0c35d8ee92ae20d3c77782431076223421684612af110e6754803f0bfe31b41868431111e20f4a9e4167ab4e00ac7458ea918da0c3410787c92ae63bac2ff803f048620ec44684391dea11fc26d84310a8214ecad28d3b02cd136e0158e8b18da10e477a847f2b26136c3fc85450e920d0226dc02b1d1655cc77584392b4e3aa4636830d007e17fc121883b111a3bd423f853f025a3bbc40187cd0426059c9f1842d0aae118426a8e2b09b6010c07f811102be395c0d780c08a7f083c3e48ef30a76143c29f873d1e05059e0158e8b025a4f8c0b385571de134ee0158e8b2ae63bacad38ea918da0c3401f85ff0486)))) (q (q (ReplayFast.packedGroup 6 0x14447ac86bb1eba145c7b182ed1ece00fc2ff8f13063a211441b9337106a1fb414d863f08921da45d6886f067d1126015834d0ce23d542148557272213fc264851f08923d425d6c51b1ed614447ac86bb061f180c37c42ed807e17fc7898e91063a211441a84172b923c1417688590a22145c28d8f591ec60c3c7b5491b8f22181c37c4859805608d42038409081632c46608c7505d63e82176c409067e0d1c1d482758e823d7206cc08100a2080410495c71cce397472881d7007e17fc18b811f05da090c41a883b107220dc41e8857102e21c499b80d9067e0d1c42c82f30d5609d473f891b0e8239d248dc6071e061bc473d876903760fe213ac857023e0bcc35592f704ea39b41a687691cea21be3a08b2290b3047c20b840908160ebc72c8e6d10de055428885171ce239ec73a86bb0e823c0c73f834d07a62e6442c8bae90df0ebc7368e59023e105c204840b03760f7c1e88e7b069a39fc3c88d23193a21661758248869b129c31e8670849300ac11a84070816092206cc11f082e00ac5ce834d1cc2216406c83af10de396206cc02b080e0362437c02b046a101c20582eb07a231c4124c24b049220c43f5863b01120a4a42cc40911963a0cac78e7485db0a5414b82a51cb252c473f4275823e00ac1d7863f04ea0bb2004c00905e509d61238274908b3a54121447187a6305a187c6072b15023e441891a8103014475d8e530102023c75b8eb31d5e0c3c18d8ef51db90c3e2038eb700a23abc75d8e530102023cae78ead075e1024655802b01b3102c1238c6e811f3adc7598eaf061a023c742833d1dba17ec357830f01b23ab475495852b923bac76382951db218ec2538775274a1b7c47588f281b33acc19e8edd061e17ec023830d1d6e1f1420387bf075e036408e847102be07543cb8d5a88e3101c3bb8ed503aa2eec1f58d3c81b30ebc35782f310ba216442b88b9108a241c06c430f808e143c28a8ecb1daa04b498d40d98dbe1da43ba87771db23b540ea830f277e3b1c0b385470aae13d4765408f861a3adc7598eaf0402082409c8347011e06bc0ed8ecf0e82036414a95851d5a0a7c76c879110dd036606c87691c7a0ebc2388b238c061bc2439c2f310be20c2238c03d023e11c2437c03d023e57243038ead0de20ebc238c6ab0d760bcc765885d0a223a2a06cc11f01b23b64ae486070f223ab437883af0d560fe40d9c2f310ae21ba06cc1b301b218ec31f8470836700ac2538ec71d52150c2a28ead0a3e117c23483af1d820fe4224889910e503662fb803d1645023e365803d1d6e3acc04785110a2e3b2c76a8ecf0d761d0406c829503663ab475495c91dd63b1c76c863b0bae129c2fb86f10ed22c8e99d845f0a8906ce01584070812102c1d781b3172e1b5e1238bac83670ebc01584070812102c0a381b30dae31f46408c8706aa24263ef882f8e46246c44184148daf101c2048b23048e00aa2e9c7df0829036601584070812102cac28ead075e036421ccc2b048e304206cc29f061e1e4476c408f9d6e101c04795851d5a0ebc06c8bbb07ce34f2187c407061e2f0c1f48bb4861f101c1f383f31a8903662038c34811f047c186808f0ba2172435586b51d961b5c75b82950ba612c42538ed51d8e045c2ab8e1f0a09023e75b830d023e0a5406c8ead075e00f420b802b046a101c204840b05e6217442c885f102e21140478155277e3b2c0dd8ec71daa155c0b3936b1a1e321476c863b049617dc41840d99d5257247758ec71db218ec25385f70ba5023e3e287bf111e22ec27a8547011e03642d4879881b3151c3c881671daa1524763408f8dae247425885ab1da9015611a808f00aa002a040ce5301020364757802b069a0dd420384091d6e0c3c19f95cf1d5a0ebc6858d131a620fa40ea8c2b1daa0ad43bc8ed881b30364757802b069a0dd420384091d6e0c3c19f834108721bac7658d111a4214241e88ed503aa2eca187c30f00560d342038409195632b41d783cf1d5a0abc60944399d6e3abc2038409067e0d043758d111a1a0ebcae48eac81b33abc77980d90e3a3abc015834d06ea101c204890908720e6c1be8d0b105e348c3678edd1a1a3b2c75b850907be3b540ea8bae905f3b6475787691d6e0d041d78d0d1d5a3b2c69786b5024a23bc42b82f088731c74484804701b23abc015834d06ea20bc76c8d0d1d961ad4092850905e23b5442c81d5266e10e475b8d31075e38f67568eeb1c2f175c2f386f09a63101c2048d0b1a260fac5d64439880e10243b48eb71a5e10e47564d2f8bee3aa4ac28eeb1d8e0a5431d84a70ce12e762038409195632b41e88b9c9a1b3b643e287bf041204b435d85051a1a3b542b78ea91d5a1e6420384091d6e1de41d78d129a1b1aec09685051db207542ab8ec7094e3adc203840917632ec468b83d11a192426757802b069a0dd420384091d0a144428d8ecb1dba1aec75b833f19561bdc1d785d708e33bac75640d99d5e03642388eae905f3b7428785151d963b540ea834125b111c6015834d2b923ab420384091d6e10e61d78b2281b35724756802b069a101c204839b1a160ebc75b40819d5e00ac1a6840708123bcc0408cb11a36343c1cd8d2f01b21bac75b83d31a6103667578ef3081200ac1a68cb106ea0d02040c02b069a0202048c0e3044e532a040c4091659014620384092b4a) (ReplayFast.packedGroup 6 0x4216563996a20e546d65637873a2d42b1ac06504b558ce8bc906509524612060c7dd018158c63328d80ac5f06ac1e5562d80d24deab15c0670a5e11721abc2250e0a05bc3ee85c511b6207c431891506ae06241908722ac53199c05b904eac4f1f4c382816f276958963ee82250b8945568a991551fc13dfe1158f7eaaa321f44319550a3033fbc2309180a2fb3fa48ba846122f945562309154ac4700bc7f256219852198c60d561f82960622b0ec12b060d47068e0936311093dfe3f2945f110903067bf85c4817b030400180bcac370cdc0eb561989060212169c2d30d3930e6b0c83e5079a30e2b0ccc3107b2312ab0bd093094e4242b0ad61522e212bc82d5615896a129c82f56138952426294fc09901a94a4662c8c3307a630f285fd291253e12a485f5611845a075a9bcc4cb26f1583e02f845aac0b17642ea835d1a1e0064185479d84761e72a74c7d929d1147e35a851e908f0c644234387865a0e1a672c22519c94cee2fb933aabef1c4cb0255cb8aea572aa28c08b28a14cc61999330917300dc45c490d8bea2432a9ac5792a6954e63ea9538aa9f087caa745c387b2170aaf5c61b2bed578610f95eaab8308a4af04f518bfe3d42acbc57b2b813d6601c8f589d0b08cc7424e7b806a39ea789c0391e250d362fb834c8ff310143fc54c5853e565aa4bc0eb298906660cc9496a977089ca5d53e784524f9aa22c581288917062d785c0a6db10149b6560d8bfe5832b04c2a12c1155961f39468982300fc60855598e265592a8fc3df2ab151ce10e9472925f105c49749018466240224ac2af092922163f2888485670acca8f52cf8b6e4b3ab06c03f085944a6894960d14020f444c5560d87a60fac4ba512993ea28a41ef8976a18344cc860851b2251582e2ff85171ea13c362898f0cac13022c31f8276ac0f155c25056058bde17b4341802908a214e2a83c71b2a0d580e30d861d0f9d1bde35e83390ded394e3108e5286af1c141ab560184f63a52263d431115e131aaffc01f002204540e980d2abfb06842b655fb80f60e14a9955f9840a07f40ec44a38c9e128aafbc6470c0217c2afac063042d57ce1cf8256abe31b0418455ef8b7603cc10b55ed84460622af5c57b286157a6af495eb199a05145a455eb829a051c58855e995ba2e840a58bc8abcf0f341e88ba6abcb195c05285a50941578e34985f0abc3038c969942eabbf19943ea86a4abbb039434584c69ea300fc7a855db81320a42aecc7bb0f861e4aa92c577285d53a62c1874f2a26549449281e329d157563458ef2ab830654ae055cb966653ac2df55c9843e0702ae0c21f038552f610e94bcab530e0c1c08b7eab4f1f74a984f0d80760cd478655a18d5e0bc2a6dc7dd044a536caa6559b86463d82756cead17e9399e00c8e669133226441d43a386ba0e8aac7c5130db9562e02e953780824cfaa7ec35d060e006468752f9866e4be2a71c337299704ac0238162a95b026414747418e824f72736c509094a39b296ac22925a9527e1c68189288e1042a28c29d037a02faa09c0a9056d4e5e21894fd017d4d964488caa9e2b0cc478a491b8d7a0cec48d535984561f9420a936323814caea7e842c89db1fac2768832a63716e42a044eb890250ea220c4eb08821faa041c04300ba020a98bc12b06113c5618f8f14a6231f842df92eba87e1a9296cc03704853ee635e812b06760c2261ac5ff18693e9eacd94fd12393c363568f0d262d1fd645b87f49f4316e423985409f0708943ee94311eff4fd43934f7382e208943eb94272861244e1ce89129ed74cac4454f678baa56827b1c60908013d6625484309eab0ae407f82d89ea310c4a4e8c349e9b1af41844f2f8b7216dc7604f13896610c2786d4130dbd0b0e07582c29e0b087c77fceef28613bee3f1868b044e3bd676e84149de71f84a178eefa87e1a9a400c0bb0fe320043f84eeb8fc6103a76ed45110fd3b66a55877e9dab017402193408a0f04b42834ecb8b7216dc763c12d0a013b0621293969d6f192c24d47838fae1e0a757c59b0166086c3ea83eb293e538a756cbfb0af22fca74ac76503560f22748c3eb07be2cda745c7d90e9e52b2742c2a712013a0e14c90009cc7187c22d48b98546398a42ec8b910b939fe19882a3048539ee19981b7262d39c63ac85689cdb15246e54e678bc2096a731c32f036e4c441214e5d8c96127a72cc6570941394e163937a9a5f16a42d687591a5e1e52728c08d095e02ea725c5a7034216b271ec5a70b5a38560d085709a63151438785409a5f1f9c2a24d218fbe4ed2689c7691df532ae046863d195534460d785aa892318f4248490d86664cc40db890d102e4c5a687c35d04b534363ad8794995712bc2484c87896a10b2642c6ef0f2931f638d953698eb175c2ea84c908b631be00b849e986b00fc1214c2b811a18f425792eb0921304601b80311f85216e14081a70785147e092831705e6147c121484780760ebc08f8279108e4bdc42d883505e617241214bb386764d925d6c6bb10df155c9f1451f90ae20d2224c02b04ba385479742ed843a538a13ac11701ad036609286b509e90206040805101b23c4c7a68e911cc6105c01f85ff063a211441a883b111a0bb47b38449123a10bc253845f1eaa3aa47828859067e0d1c13a85451eb9112622495cf1e091126748851b1ed6)) (q (ReplayFast.packedGroup 6 0xa7482d5751a12a45a414c91e6ae9f458c2549164a823504472e574d82fa150a8dac26304be46d2899c26122655d1e3049612a9bb30d42ff803f29b95836ba383a8a1eb43bc87e850f21e9527661a949d2c195d2e1a4971306815d261a4974786ba0d1aba2c50f2731493e0199398a0771ab49cc502b8cee063a7ebcfd70a3614449274fd7a47a144c91a4fd5a0563f547eb850f1fb540ae815851b0a2240ea815d0330a2640aa8c5c51123155d0e02392f2ae831ab436f5173a2e64324289917a8c6b1bac31a573f83564f4ab9ec61b2e77180431951afa026456c12f91aeadb70f44b6d4eff8fc23bfab9ccd67072e2d5a7decfbd05363eea741cfcb1d063fb2a3ec29b28f95cde3dd87c72b515cd6866818322b55cce14b926eae634a24b97d2af0a1e4a8ab96c03d0a364e62b7bc6c72ded5cae01d8fd4ae5317dc9cd57279ff60a6c7f0570f8ca21a72b6ad70f2da95c963e187bb0f315c8e3f08eee915f22bca6157218af6372ab6dc19305d95ad60a3821907130e24b5a56d5adb65b528f5d09923d60a648b6571f87a20f9c6194aa38fbe2a8c20a571d87b634e288ac22b12cb088c4b25109a22a143c884571b832a15ecae457198fc61052b8bd6632e2b50fc351545fa8be4d7ab89c12b02bd5c463f094a6837f08640df46a18fc61a82ad4c6eb0e9520be3f186a12896519a382c7df0e3a1c14ad4882eae1f5b6c111821d15cd5c36b8683d307d62ef2b86cd6107a2301ab85c27b2a4152ce3a781950b0e154a93ec8a911b121b6a8a886d296535961e68d64978349f41e983eb178149f660683d11ac949ee53f8ab8a137118484f47cd8c9e132c24d47cb8f9a1f2c32882932dd2027410b4931a13649ec49884b7096649f2b84c3d91a712a8e047872495034d8463e46a98b321aa253fca7f15020f7c55157078cc6558ab82c3d707b22f52b81c3e507b2350a3e9c7df0fa529fe1e983eb14fd5c063238678adff15e45e656fd84561712b7dc6770be15be6476877aadef04dc282564da032118491e405780ae593203fc04100fd5bd622a806aade7118494b56f18ef20fe21a7c00d069d5bbe0ac81d6ad0b1f0c3e396848fa71f4c6d554078b26501ab0dc19f2c360f1ab76c281014d5bae3f18410add30284b6c56e7979e34fc1ef8daaadcb0f4c5db4d5787a2355ab71c4a922155b8635e8306adbf1f743ef8da6adbb198c6bf56db8456087c1128adcadb319441495639ac72334a077c0ef02f201aab69c5d52da55b5e18c9202ad7b36bc5e883df1a8147ee91890ed064247eab49cbd50af63692826d69320992f0e1e683e307ca2f0a491d6bd12455b565a78219179d5b4e2eb869cada3053488456cf8b36161c6ec40978c9e127a04ac097012a085ab66c651051d5b2e0508216ad932b9c0a68b1aad8f0bd49e9820506dd5b160b78d1aac7f1f7c1cd963ead43051c2cc87d72d415b0e2c69678ad831944146563f87ce051c2cb963ead2f0e54b4b56bf8cca199c673540386ea0db24ced42703d6051ca01499b933a266c2f856bd91622202b5dc61b0c655ae6095958c8d9313e436456b78bc2179c34e563f8432104443e8881103e20a4b1f56b582de1c1497f56b3871a2c7ab58c1930ff12e2e5c58b8907a230525c5c3e3079a2e2ab57c36f06da05e49bd56a9ad520dca415c59910555ab6234853aad57198c3bd53b783260f5c9db56a9840a0f2ab53c19f2d4b0bd41e356a3847608fc1b654ad8ca252b2b50c2192862236c46c881f270658feb1f8188ad3f1f0c3dd8794ad3b186c31856138c8e19f2af1c6972bc549a62c681470b7e50940c35263a4d2584c931510fa20e443c2308fd8ad370fc45c6486190c257b2b4cd253246e12d4845569782961b4c97f5695808e057ab49c425084214cab48c23f084a1b1c2f849ad935626b42f8568f85f20dbaaafc3332321556e190914aa84f08940a3942727e554c60338372a9b705c4a6d95310a26556a826c6830a711ca688e955f20991c9639487a10e495a2e3eb968aad1b02dca5e568b8b1e16f2b44c5890b163162b43c4b7213d59b629c966d0a65341e04e828e833306646839496ad0b15c4102853aabf705bcafd5683844a05bcb3c482b8efe20ac0e05407a80e558ab2fc0b72cbd5a06b40839b071e2bbab40caf3072a305ab3fc3eb172159f62ca8429097d071605b83ed028a16440e2567b8b4a51c23f8c7f1017d4bfe97f8722acf3509c2df567785ea4c9ab3ac17d06e52fdea03878282e705cc2924ba9acea2fdc5d45675828a051c6794bf782962fda9ffd3ff286159ce17a8346ace3139429255ef845a57bab37c59307d64702b36c1770a0959ae0f59324acd308141b9544f843e0f6ca2745698ade15a40d293d09eff0f847bf5667a88e57b2293c7030a4d59963f085c4acc71f842de566187da2f42b2fc1450389597601f8430acb74ba40bf56598f9a1f2c3e3837318c30ef410b4c5198c2163c62856578266085ab2ac7e12949594e1c6838118255946924908f210a129c844564f8ef21dd492c564d8c2e112ab25c4a7123959260d581a30a09591e0be8370ac8b006403f5643843a0fac4915641919221ea94ad03f190b4a24230929483cb1d2431b41c7828a06120e2c1c503c6071a0c7c7c30f7632120c5c18f03ca062ab1fc1eb038158f619a851b1ea1170e3eb85c2ac77) (q (ReplayFast.packedGroup 6 0x1cfc69486bb0be22ecc6f786eb19d6021c1c88e8c9a5316cc2d785b51bce4c4c69483851e812ecea7f83f307be316c6aa82831d2906a62da85af1bca37b42d98de70d961ec40f481f30f4a051cc118375070a3a846948bb3264d06960d481a4afd30104bf45823828e4bfac0dd81b0ef93a4e7b28f4f0a2e3a4ac10c14519e1607e3038678b03b06ac3b283c6b037249c4418412b0333e942888f80b02f1c3c29e93868e43023c39058158bba17bc37854ff8b3253fc35444338c1610cabfdc4230c0e5fea0d2c1a50051604ebfe8faaa9c33de428785151f3a155c7d54411a9c21042bd5d7ab0be1604602192f2b01f083429d580d8eb215c2a46c1ab2919602e3ae87610be160262948e98a86b17eca1a4893801e224ac03c61d0e2617c2c02c5b50b5e3792c01c2c726f1600616b9378800716d42d88002afff14547d557fd8a323a82bfdc64b0be15fe601c97df113e10b2bfbc3311ea15fd62da85b10126191420157f38bbe19f2bedd7e12fb65f9abf8d6f71e455fbe2948f90afdb00640af53a58ff63d3a451c2a52749225661586d52691123e0d780d6800722543f688a3110e123c001842cafbf16d42d897deafcf16c42d797e6a86b143c21794352fd716c42d986ad09dd5fa604d8028afcb16c42d9850f0d5a5f9448e57e78ee61672bf2d43509dd5f8e3f68444afc316d42d8863d09195f7e046848e885700f4288842b286a5f762d885b3024213c2bedc89111995f660968028afaf014c22242f18d6a0bc2beac5091ea1214e0758852afa71b8c37495e2afa3102438887ce9227088403a8912af431f8cbd04e59814a3962be5c0692f955f3e009802101a95f365898075152d5f2e314845a94cb01ec03c8a64ab031c5c29c4b578bfa560235fc6c30d7e1f3a55dcb5700ea2aeabe4c6b90d6e1f3abe3c21b07e602c40e157c587d2104abe1c3970fc6518aa1cc15902b6503a7a1c0eb28713cfe7a18f3f042d517e3f2945eaf831f8ca2f470d8e1a1c2c2f856fb8cea5beabdfc7030e4d5ef6728930d1955518e113807528c6041a391c1710e061f7c20a887d103e230c48a95ed2a9a144c391452782e2149abddd44926dd54661109518af73511cb8c57b58c565ed2aa9c7e12aa55ede24c84d4af6b18b49be57b38fce1e4a38fc7db2aa6236c46e891511ee1c7cbd8c7af0d4d5ebe1cd935eaf5b19bc47a80bcaf57008425057a98b124d62bd3c0a901015e96298806708b95e8e38785389f4f12d47d357a18d1a038c681579f81d6213ab79d6030c5d593694596f32081490eb269242af3b08ec16a579b844e20babccc517223d5e5e1ec83e51a795e561138412909f1a34352884f05895e4e3ed86a690a71a44a61885305895e46345815688e330542388c28af1f0e64551578d83fe081c06696112dde056c076404b80964bc2bc5c65309355e26324867aaf0f1c9448c88df2c4951563ed9454af0b1bac3cd54818fbe517e115945e91630b0ca6188539162214a0abc7e32902103a0a8c157000a0542bc1c6010bbe19249cf86309e0b1f8478244c589121a2c3ea86630b061d3c34f890310ee22c42aa81ed09895e06090811f242156c630d95b0aeff392cb0885acae87132c9814b2f872e0dfc597570d87a6302ab73d70d2dcd5ca63f087d71b5d5b7e28d94dc9e1b17f478653318bea4cc2486c03512194f6e14093da85a71944169568f83aa5d0ab3dc65b2e511f4e3ee87d2ac8f1f6cb6f562d8e2a5a3aaacc7592cf54eee38d9646a6f318a4b1649db8c9e4de2439c1772ab113b620e84ec88830ddc9dd44198832110211cc23910e521664ed8858a9af1014a6b46358f861eec30d973d0c6a1e52bbec69b05b55dee1cb8c3caef305f42a046358dde18d2b91d7232cc92dde1cb839916ed5c7ebbc971f1afd5de61cc839d16895dde1539134aebf4a1c85b84a925315c7e1cb8b6aa3d741548f556d9adb20ada89cc61b0c0a18ca838d071054e0a8489c5071a0e60a6c82d426784ce353e420887c97cb35f46a783d117c9415682a9070971f30f4b8f8b8ea0ab0aa414f82a520a941c6baf9059053641c2bafc2a72ebd1a7630d869c88771134a834045808a10eabbad44708195dce2ce88cf919e2222ba9c5850b2237da84ec5132139462eba98297054641ca1fdc03f07f5432e865918b219d432e287851b2195505e2fd803d0a36505c370575d946e4d64505547da8fa5d72bb8c39916fd598e10e9754a5d71f849759662aedf0f446a65737ae6e5dbc0c796baaedf5cdcb9e576d844a256ab9bd737031e1f0c3dd87950dd65a72312c0eb26d9095e3128256aed734741c28b4eaecf347c1c28b50ae6f5cdc16b86470c365d9a8dcd1b92042097c8b45769a356402c12f9150aeab5d54b8c576789ae1a72169c62505a55cde16d869b2e6e1362bb2c07b16a15d8e151907cae6f5d8cbac91b3031e5a728d9c47f2e6d3fde7fb915f2eca3fb27fbd1b32eca09747fb51b3a02e097c8d9576584c6098489851e5a2be423c14c91e4aec75d643e187bb0c364dd43ca56c3843e051cb61575f85420aa489b4fbdaebe3ef2bb0c25f20c151f6a3e913d054241828e8d03f23a2097c8c7575f85420a9c7ee575da3ee42e414c918e8c47188c267869cacf30894b3c575b80f60632bacc6012c255d5e620935918b95d56a2586a09c57024c7155753a272) (ReplayFast.packedGroup 6 0x1abc18f8e1b00560ff404583af05de428413993bf05e60d4c1aa86410c860aec7c981230ede61a468842f18c0219e20b3c5151e25054e7678e751eba01547d6840b05663c2c0288f210d5e0c7c01f85ff052e23fc1d788351072147c97b88eb1f364efc7c9864b02ce0d64c3492db1f51053e76780511e420c7c02a8fad080e102c0a781531cea0acc7858f5d052e0ebc15a8c1482a73d740a9850f1f3604b40288f21063e00fc02a8fad080e102c1518109106a20ec97b885710060bc478588e90c9a0a4c7c9800f011212a40b281af017d0bc601583af05de091c139415380a23c8418f803f0bfe3d7415181091ea220d42548f931d522164785414f9d9e014479085ff084e3a7c040851b023e054a028c4070812053c7d88051061a0cd4a848e9e80a356947cd814f1f621ab4287842700a200fc2ff820f080e084c10082090812102c1789509060a0c0c74f85e7023a007c6588ccd052611047858f3f05323aea178d5a51f36053c7d8850f084e01442ff80551f5a1efc3e482f12af20cdc2f0874b1eba0a8c1fd845f28090bc6ad28f9b029e3ec4287842700a217fc74f812102a5053ead28f9b084e01442ff84070d963ee474f814f0a22054e45c8f5c80ab109c203840900aa3ec40a98f212b4a01447dc86bd1d9e3e6c25a8e9f060a0a9c288830d1ea1054e76782f125ee20d40a98f0b0bee00fc14d841904850bc676782f10152054c78585f7084e00fc14d80810832090c41c88710a4e06bc0ea8f5d1f520ebcb78452782a63c2c14d85f7007e10641218837266e0bc405484270102011c02a8fb10a4e0d347c9809b2b99149e14d8f5d075e1de428f93bf1f523e6c5d68f9288330c5c7ae42f182a63c2c73a8ecf1eba0936a62831725ee20d49a4415382a600fc76741539eba102c20388e91f26129c02a8fb10bee054cae78e751d9e092e04682a90c7a0c5c9a49353106a20ec4488803092602fc2a383df2aea147c7cd41539eba102c20388e91f26109c74f83192f4e129c2fb8e75055202340db80bf100620ec1218ece80ab3d74767803f00aa143c7cd95a51e42054c35786cb0bee196c20b802b046a1f1420387bf08161dd415287f70f2a20d441b8857266e0d347c98ea91e1618fc1d782ef1066092c644415386363d7202ac5f7082e101c20580551e1623a47c9863d094e0bc473a8039125e0234443888f1116224440c88eb092632ac30a8e9f02a60ccc7ae4153916618f401582351c360ff41268f212b4a3e6c356812109e65d042a5841910661b740a987030a4e1db430888c4849b215c11a86af023e20cc3f5824d2b41185641e8ecf080e10249a4830d063e61aa178d585052a3d74bfb8ece80ab0154c3684b5094e12c473a8f931f5208e6023809b03aa573202ac055096a61b202ace9f0c7e17dc21384171c3600ac1fe8e7500a23c84357811f0642015498c84a7096208e47cd82f1120e4cc47ae42f1846a215c459883305e20bcc06c956b0c2e18541da947b1182522202ac321023e1abc01e8417046a221c447888b10ae20cc40c805511d6568417986111196054c36e86df03260ed410c962684730c8408f86af0c7e17dc20b802b094e12c47c98fa90136155c24e84c91f12185c11c83af1eb961b6767840708120a6c7a8830d066a0c7c74f986baa123c82c34c50f0a2a3e6c2ab8fa8a98f16e4a6358678d820c2abecc5d90cf139fe166937a821317f473f404380865f62081c10303ce0422c32c7db10fa21fc48a88f72f635ec43935863840a0f1ac30c7d9032a161c176543d81ca50f4aee4555a86253ac2aa43b987a251a40c983b8b0bf11a426a585d9ece4ef2b83c7d52e0d616e2ea85e10df1616607594d6ad975c54a17537fa6fe525a9f8c7e127e15266145809d2d9524b612380e30d1a24b4a4c810685df1abc1d782eeb0af1a3487ac7e11dde554a7ebcfd721e961562ef85e706125abac29c391073a2c7ac28d6f718f9613e19b83aab09b282c5038028b097612cb598b6ab0970e3c1cd8b14b093062ca78c22329e1611e09282f0b08b5b4cb8058438c961282391c2230e4561065a28d1706f63322b2dd65b042d60fe2f585dd0d0141f6832829720f960f61549056986760f462c83d3186560f61f483cf1aa560eeb7b95750681565601b82432b2a02e2c1cc601252619e2925d2372496144487b5637873258dac1bcb83072e36b2c1ac3972ea953a624494e8b0670e5c5c352938bbe175c3185277a52649dabcec5e50bba18c2b2bc5eb0bba19e2ac1c5df0bae18ba9dac23d2f3945e6a8393792775428e20481752cae41c6388836e90c31f7c0b888612f7d3dde83891ef22f20a64851476f87f202e41fa876f044e4ed275dc5132b062d5a224cebb08923dda36bc02b080e102436b5831806a06dc05f582f87be34e2c16c40708120cdc18154538e7a514a951d11d25121444951582b8446089c53a5829adf61e52c13c63f0ce160965ee8dd30b263732c11c23701161faaa7fc73d0a89532e3109374a52f180433d4bf78fae2fda949d2970a1e4a4a9b1c12109eb144c35684f49e83554c9b197189d1b4dc40cf93c72996076a6f6c70f0a651e863d0879f09ca14942a988c19192230234cc40b0d321f3a694c22d019a07725d9c61f08ad06a62da85af1bca2fac5218a410b6237a436587ad03de07a43d281470352))))) (q (q (q (ReplayFast.packedGroup 6 0x17c236ccb5507b22cda36bcb1d06ee2d42321c3f11a8919060bb8536874f1c3c38d83a68c2f32dc598838d1a3d185688e851b255d171e859850f217513f632a83c68177023405d444f8842113c0bb853709fa17c213cc0c7112500261d7800904f115463c895988a971e44c0f452789ca1e842a894eb0b7913d633384cd8b224c42231c7f30c611106b3288db113a118a21cc7e12f7510669d6877a87fb1c6cb3a42738aae5bda05cc2830ec60f2a041c083096a014405c40db8996036a05cc47f2425020e25a8051096e4854257920f0106439c05c91a30c4218cc2eb8273228e0a9c480883525ee22cc1fe84a12c0e151cbc084f524210ff625784b500a2483c00b80a526f6476415c960887f7194c2ae84a087f31324be540b9896a0144a1d80b886ab1afc28240b9a00a09848fe81e52425020e04180b8813f027c266849c8173014425a91a308923c6c25b9215095e483c05c855d046a18dc9839212846b132c26c40b98172014425a8545242502e625b84b500a248542d3865b0fce02e43e0872b0f2902e625a8051095e483c25b92151e3611243e685a70fce0d54908841d1cb2476431f808b054216a40d782350f9e194c3c3978b0942486426480170bea1ab4906861709c220cc07f93cf0ffe401401680b886ab1afc43743538aba5e2a041c051096a020c8028637096a01448a392130e92098c8fe42f38c4218ca177cc7509924bbc006800f1a76116a159c6bb051b155c28242738c06181490c424d863e0cc419a90e48497092c18e832f2415092e880831721d509262c6935884270f44a3441b587025d520a9c29f0ce2210c9df414f83260f7c0e140e795024c9a040c5d70bce1be202ac38129a501260248f5c80a31814073404980a21124100820901023a7c024814f00aa06dcadc8e74829f56e40eb405580aa053c5ce802b0816091c5ca414f81023a7c1978ece8247561c5e19705176901260408e9f00aa101c204840b1f620ccc767803b0bfa054c4228835107220f447580491f5a1dd49988cc513be32ec63d8f9b2b4a3c8408f86af075e048a024c0811d3e3ec419981530092053a0a9c05108921f143df87950c124adc3e287bf0f2a1da476780811d3e3ec4199805500a211242038201041239d40eb81b7173e3c347cd95a51e4256ec1d78f0a829f020474f8055080e080410495891ce902067678051089250ac20380550812542479083170f8a1efc7d880811f521e5c3bb8cf71a0a1624673408180a211240408f9b025a3ec42fe840700aa1024a848f210d5e0c5c3e287bf08163d8cac68fad0f2a39d43ba8cc5006e042412689df197631ec1748835107a048e1248f0a81033ec4203805508125424790831700a2112410787c50f7e1f2420584e30a6e3d8c7d687950eea0a946628cd719ee33e461483d109ca053c5d58cff11d2385202acf5d02463ec402a8f212b4a3e6c1868051089206d47d6877502a63a7c76786ad0a2602020dac1b5009301440248448836b048c7d880551e4256947cd8051089239d40da8fad1ec63a7c01a8e7b102a20e40848ece836b048c7d880551e4256947cd80510892243474f8153aaf21764200412380aa3c840288449080e102435e830b00224b82040c5fd00761b7cabe884480ab3b3c7ae82e500a21124040829502463c2c02a814f1d3e0d1c01d95b91cea022c0a985c7108d053e02884491ec650b415b4055829e3ea41008f5d02463c2c1d784070412102c74f81db037601520a7c051089250ac0a7803102723ea43df8f5d02463c2c1d782e50f8a101c7d883410f2e1ddc1ba8d451ac22d043f29848829f3ea410087bf1eba048c78583af01020a54186802b041e1f1420382130412097479f833d1f621e5c35788ff0bfa1ddc41c8d6111d621c436f858d07f1048e0408123006e0abc73a41238816101c4748f93029e048c7d6414f85620202091c081052a3d74172830d00a211242fc82431076200c0919573068d048e2fc8051089256e473a808d095e60c41258e9e81033d7418680510892101c20580811e1652c4474828d2b0a0a2c7d68f930c7639d400785f9095e4d4c3ba92e11f6102067ae80810056101c204840b075e10e2040c2a5052e3eb4a588f0a80ab1b5c5cb405182463b3c0288f21007e17fc02a8fad1eba02040a7841902a70c5c1518243106a215c97b808b075e09e428f93bf0ba23e6c7c982f30d76155c08e85048103054c76780511e423d7402a8fad0246181c01f85ff084e00ac1078213040208242058e7501020acc78583af052e147c12e8f9b1e7e1aec19e86f882a73b3c0288f211eba0c5c091803f0bfe01547d684270056083c10982010412102c3b48791029e39d404082b3108a3c2c41c83af052e21c428f825d07f23e6c79f81af025a0cf495a414f9f523b3c0288f21062e048c01f85ff0f8a082415184b304865f54b05883b1f363a7c401957528a215bc7548f0a82473b3c0288f21007e17fc02a8fad1c3600ac1fe8fb1063e1abc0a781531eba0d041518109106a20e497b885711d621c41fd87690db2106435783af05de428413982f307f20fdc1a983550c82190c15d8123036a34821fdc03f0546014479086af063e10241fd892116ad0fee02a8fad07f61066ad68f0a87f717fc01f8109107622340b38fa9107221c4401883510ae4bdc15180511e42) (ReplayFast.packedGroup 6 0x3b3e38883709c370b5c26f4d1588fe1362658d23321192efe3e08796973b42fc858927f095e4292599d091094a424a52ec2232e310e0e1c1935e94a30514b8d4a2fa84a1702515d24706e5288e1f6965e943f05c4af64a1b9db251ca50bc2f5067d28561ef9408941f5be446c4a0ba7e2240a501c3eb30c127de1f593fc93cb13644ebc4e101e703cc26a49c38fc61a9a4e0c68b0d1a290c69089ca937b1a2c988492d844201d449648c1832a23024d8c0b32b81269610e8195038126863a787d90efd21a6434951e9333082c3e7498f854e45a24bcc5c7213d217e2fd86af308e217c48795d092c31c441b6495b833e0f0a27bc5b30b6213da201c00b114e100a49ec331065e447a49dcbbf173920b6a97882d24f212bc84f48c9aebe232493c84ad213d2416900831f24a920b6253882c802b241408c8014920b4f8400a48c9894a12cc855482d896a42aa3d3c63d094e19b23cfc2f506da0dac3e098628b7b470c12f9174802b00542ed85e30c65108e2bc8f72883f1f043db874a80471f9cad44015803a005452c87e52dfa238c441935f072e25aa00ac0150046107c21182d7003a272c3f1936f120a220c4b3854d84460e5cb8c4423883e108c21289450b7a1e7c3d287a70fc61f5470d8a5d1396038c4b394e700ea27bc4069039206a20b40c8854d215e29423cfc41f128a1e7c4a282e11a42290c07297c312cd1e7e70d89cb0d1a038c3538903101e539c4b345bd8442259a20fc7e1083e5bf400e441f8fc2005401188dd101a23dc35386a30d0a1a34345841f09ae0b5c4e1441f883e108421184df1a4213544e0893d01ba19843318229020a30ac25a9278851f1f843cf9552804726c42f685db0bd2178c0118d211c3626943f1868b0d4e240c46f96fd1359008e4d085db0bd219f44d885ed083e178c211898f0d1a008c08b89ad12621f842b98f128047263c2ed85e9136217b42f1893b30ae26b200ac5db004617a400a82950b7a19f4464828f26ae51f2464c2951c3634842ed85e90cfa107c21182e3022e24c45178a37147622c611587e528ad1e7e3458eee8b7b0a542de841f1f2651f401185e9051e386c1638573084647443cf86672c2a296415293fc8f3f2584bae45bd804600549ab41659a2a4a2c88f85112549009e3e08794803b009c00e8023002a613450f85bd12f2087c3cf90b3196228ac70d89bd004e107c00a8421084616442df88d7115622c450d9497141e03cc26a973713ae28542d4816508525b42458ca1f0f3e16f44bc821f0b2216fc46c938308be42cc6588a2b0842108c212948d215e27dc50a8207276e275cb9b84d509b116f650f8cb11456386c4de84232ab2286c5118a0b0d1a15dc2de89990cce4baa2deccb1145642cc0668e1b1162283c079842108461354b9b88c913ee556450d8a1f141615dc51187e10b7a235c46387c7004e00542128a151666285c29d890b840a058cb0848c9845a009c01185e9002a33d414780cd02c6506a458c79f08be130426c48ad8aee06623cfd0b3004e007401180151406135cc268a1f0b5e32c45158e1b137a10142128a0f01d61e7c50d92cf1d9e42bc4bc85730322087c2df88d70ffa279450b817112b51e7e5078a1f196228ac70d89bd0aee1224a4b8199115a22ac4fb88c911ae1e7c4bc8cf504d622c23cfc90b0f3e5782859ce1b05c142be2118425301942861148104996332c4013801d004600545118663309932c66588a229f63038c7d6c2291f534b4ca1841f587ba07d2658ca1f196215cc70d89bd1e371a349754cb1943e5db450f8f1b12f232c450d85791c3626f47cdc68d26212796210842518fa27940b7895a9f13164c10f87d7288a53aca184f1b9446287c10f8a0b0b36386c4de868d17e5386e78d89791a42283c50f821f1c362664505859114461a2c33393109c370b5c70d4f1b9c360b5c7c48a2b144634845078423084a3c6ca468a1b098a282a78dc9991456288c3ea868b13ee0f7450595df275e23ec50d88ed196215cc78d4f899c36108caac8a1b133234845078a231f263e2450582c70cce12248c291f3022e0a648574f938bb617a433e4f898846556450d81191416199c24491cb230a097c81b4f5d849a092a785cf0b03ad3c8640688dd2861293e1b2825a93df1084212816f02e227bc63e8a4e9e371994ab14f139dde16f2785c19f0615244e3ed89129d9f108c2128e709d771a2cb884e9f8166053a73dc2f5068139d61ef95629c37348426f4d6381664b52690c69b0842108c07e84d49a2308140fe81da99ff4a84943850f255933e663e854099771cf4a764cb183425412644c0fd257131ee17a907098eb0cc48a54c618e220db431096ae97ef1b0c27f4bf38cc64c425e1d6152c652efe1f58122973b048c5e1959e972f16645f14b95873a0e645aa4a81873e59da4efc6070cf9248649083310495248649090cf0636430a490c3190666453a486c7cf0ac20d52465c78f0f121f3a462c2f50755069e0d396ec9183087c2bd93fe91730f4cab148598aee16442c48bf2908b164c10f941c8d23191c32487ce898f03ac34884c6902b1b5440a4843a23e433418f90e890330cac1919270902b162c5fb47a186ce31823b7d6bd0ede2efc1f58d628edf0f44b8646f38bae1bca36bc1a10ecd185e30b86d707020dec669476d8d76141236ec6e30dd2)) (q (ReplayFast.packedGroup 6 0x92e0c881af2252147c423824b11022494a398a1d049a4e0c46c9514849b08f44fa8a1d0ea21f5caa789a10bb5092e46f8191035e44a428f824b2a2a2872125c829108e08fc11e947310f623b417689fd0b26553cae480a902720adc32d87830d960d1c4e9824d04964512176c2ed0b2616645234847847e265c4ca89ab0fb251cc3a881930b26220443c887b1052219c47695c92a3e1dfc09c83210d960d1c4c84771851e178e15c82da85db51cc43d88ed0fb2064c11e88b913420bb228fc191035e44a4514851f27fa296a28fca3f0b2e29320c8c191047a26ccb2b82b7047e08f41e1819f075b008400995cc832308fc11e83c3033e26fc1478191114a091c4a9897712da0dfc4c983ad056a08fc11e83c3033e25dc1f289710bc625fc2d5823f047608f48d3919d225e46c43b8863f01261dd442391d5067a436a1d6c01507ca0a3c2f1896d048e17bc2ee85eb0bca0ad4bd585e3075a17bc11f8025047608f48e5912b233646942fc863f0a3e14148e44993847e08f41e1819f12a627544b6497f941a25fa4a9c28f047e08f41e1819f032226fc452824707d60fc44cb895313262756b2b82b69327265c15a87718bc60eb411f85dd047608f489891a9233e1dc48e5864501264efc42392f721ba20d42008c352389254e1f58a210cc6281a3b8c0150bde17742f585e52f55147e35a87710a3d22964f183eb12e5064614788a5048e0642452c23f047a0f0c0cf83c50e9a26fc2f189e3132627ac4528972832308ec4df8191061a0de41d091aa914b08742c39861134252ba0c8c3ad0bc608fc11e83c50e9a0f0c0cf823b2332064414785dd13aa25dc4b8897f0fb20dfc207888110f221ec43b938911da3d0c50689530f0251ac36588a5094e0d1c20091b6941b15fc4be49d58bc627542cc85871489275611d91bb0bc608fc11e83c3033e16aa4dfc23f047608f41e283c30f8259a24d7d4b72aa5268632d941292a3256c4c54927847608f48cc825f226d0b6633c82b6851f0a3c50e828f14ae25943f182d9124e0a3c520868b12a23b74a334951851e0b6449389bf13fa28741e78e1b13550a3e16c828f01e20b5c9da8951137e26844cb89f513920f54b9b89d4934326841e783e907c22804b9b89d2934326541e983cd13665cdc4c8495185b20a3c07893b50d0a0b5c4a889af132e1f8476e945c92a3518416c828f022e046416b8a210bba17ac11e8a070cfa199c4d0947c91c30984896428faf3a0a3c3f296fd11c6220c11f823b26be23841ba839712c22542147c2d9124e2504506828f144134861fe854294970dd411f83410dd624aa524c98307a227f249cc941127e0f4449c4a1b8d165d524e8c22b2621273e11183970039273611397189393265c51483dd13e9271e4d78a21079e27fa4e2c399003926fe11f823d07860f1410387c3276926ee34596629373419c82b825f1f7d26de1e997949343177411d85e51fee1d24318498d8cb60ada4a5c39728c5249e07e869b27690b6616c89270bba17ac33e42d9924e0b644a5823d124e263408b91ea9297249c4c689bb079e0fa44dc8a4b13a1062e03a818a924f27244dd8927129626849ac49b5a4ea45ac18f9208929708fc4a549a1937e27142c489c892df1d643cb424b82720c84125494b86ea34844dd838d1295249e4dd89b513a2249c1f583d312de273c4dc4927939a26d44e886cb13761f8c4d0896f139e26e477a87510efa249c4418eeb137608fc11d8375129660541c08961136d26864da89d10d9626ec50d89c71e26268250dc9bb139a26d44e886cb0fc6178c4dc87511492286a789c927110651ca4d0c5871341273e11f823d12b526d64e7896f136a26ec4df89c9154716449fe49cf85c200942ee85e5047a004c06682b70f224fbc31886eb02c526d636589bb047e08f49fc89b9079a26d437589cf129626ec111839b15453bd633189be9db31f54332877c9a430d044da4cf9844201d40c2424b847e092c8b74a59a37e45bc12f90268bc706ac2f14a4b847e08f49fc4a498b322712521c69505a921ae10c951f0b2621ac46f94b8945b04e4aa549ef84561a2c00e49cb858e0b6a4e0c72d0e721f3a4d6c1d5130b026ca4340d1aa7a044498f805b00b203424b3ccdb26b2331a4a9c7d91db2103a4a2c31f16ad22c6019933a8ff316042cc858d1c1117b61ef8cd68bd3087c10e821b1565178e11f823d0eca0f2a2edc5930f01109621283e507c62fea212ccf707d62e9200ec7e31de900564a985db145a109400e8953002a259c11189ef2e3221f440f975a8bb7254c00e88b1084a00542f685db0bd2178c4d6896713de292411189c1128a135c521971910fa220440f95ed0272051c4c280cd05ae272c3fc81912c21270600e8967044627bc21280152e3221f440f8075031922c600e88b1138128ee3f19848946f088cbdc95ec938328ec21289c1002a007411197550cce28da51dc95312cd25ae2fd842e92c71f84a4d495d8fc255724a9c01d11630054a2f4425802a292c52c8a3b0b124d6400e4421ae4e405a00ac015003a22c422f8f13084210941bf8cf912a524de346937f0d4122c64588936929b1e4434049379e26259c49b896b2aa61f8446e94b711ee2534690944112c522c600e8f1312ba135c789896712c622c44b54f13872e0072741cfbd1d053bbe356850f16ad) (q (ReplayFast.packedGroup 6 0x24fc010828f056e196c4ff868d2f3627d2118c23f047a02449fc89fd051e08fc11e809127f227fc4fa868d13f2006c11680210bd608ac9fe882f0ae6196c3338231019a2652010c51f022e0054010823f047a02449fc824d132a09b41d7899f0bd6177433e801b0a3e08b414785ef0bca004c11885730b4a4b8c4d397ab135206644d184d7133610a483991ef095e47b2136c021049a267c2f585dd0cfa08fc11e809127f2265400d851f045a0a3c2f785e5002609b411885730b4a4b8c4d389a90332268c26b899b0852485c041907e84db045c28f424d8042147c14785dd0bd60934136867d022e08f482a82ec849b0934010851f047e08f404893f90bba17ac33e89f90cce045c1768297053a4192126c021047e08f404893f9138d08c60ef81dd258624c4a15879a8043147c00d823f047a02449fc80cd056e092c0e19559046207e44ff8a2114a60f344ee802118da295a0fcc01b019a02440e19559047a0adc32d828f0d1a07e4147868d0cb65d541cb838b0042253a118c24b0036147c0668091047a0adc32d823f27f20a3c4fc8a0714720f343469755004227620fcca1d143215dc98841c3802a024400d85ef0bba17ac2f292c32f5603a62d28d288043006c048823f04760dd41a087911496491c1b5401b803608c450e401b8042006c3b8823f047a02449fc828f149209c407482b70cb6070c4c3868d036a25220e1c28f07a227fc26689f881d308fc11e809127f2006c524802101d20f4411f823d01224fe44fc859106fe4d62074c117003608fc11e809127f225d41e68971051e261c3468771149202a40108939056a0934ae083830ae65e144c44021804203a450e40218ee203a411e802100260aea074c01b0f0608fc11e809127f20a3c202823b149216bc13887e501d225d44b9898707621a34b3288d711c6239444186fd28064d7a074c23f047a02449fc801b07a2278411f823d01224fe400d83d1149203a42c689fa81d308fc11d935906ea2584bce401b8386006c074897313c62a8c4f340e9803608fc11e809127f203a44ba89f5047e08f404893f9108d03a600d82710b5e1e0c1478405047e08ec2ed91a1076603a434682bf1442517444081f902de25a2074c0e9003608c6118865b0ff908c63b8823d075a0ada074c23f0476176c8d082e90f060a3c137801b0ee2008411e8013057a038c07489270476449c14a82310cb60ad44129069006e2a8c4998800857b51749c582c484e308ac10f897680371dc40e189ed0f060a3c11f823d01224fe44fe826f13060af41da8271126a0a543b4801b0476004c15a82472342449c8de82eb05d20b9c30c933f1fe118662fc828f048e08c40188243106a20dc3f58833266e03a4029868f0e0e19ac9b688550c310ed6147823b048e41a215ec28f047a02a415b865b14ae1a34a418a1c83c74b8c8db41c38ee208f414781c3143a260c52b868d0fc6078c05482b70cb6520a0f1ca35047e08f404893f913fa5b6c2cb8a468387070c11f823d01224fe40f189f9032625ea0f1c1e30f060a3c11f823b076a064c1d98977228a468415e898704ba00721dac23f047a02449fc8975154627d20e1c771004208f400981c3057725043fe41c38ee2008411e80130386250441241c38386517443c87e50b5e2a8c11d8783051e0aec11f91a1057e0ff411e809127f2101415c80250bca004c4fc8a33076a239437e87032d5e28f41cf815d12be27640a290d2908f2a8c4fc48258456211c14741c38b5e08fc11d83fd01220a3c20281c30cb61ff4115945d10fa220448a81f902d20dac1b983750f721f0438893fd0ae61e5c36588250b22211e4c3868d105d209651995a714791ff614789771442281c10f84cc83871dc42d78091051e101411f85dd0476179411e82b7015218c44b0871104964dd41b9879b02d215cc3fe882510f2070ca2e89768f070a3c010823d00261dc43c18977143a087c5108a070d1a16444a093108f071e0c42383d10ee2008411e8013130e22944a0c65b124f573415b48a5851e1a344c187e50456529a423c23d0bba17944938ffd0c6612148f344cd8d1a13323c1c23f047a02449fc89fd047e08f404893f912ea08fc11e809127f20a3c4ff89f90d1a1e062c88f048bc70a3c14a85e285db08f4bb19140812302441768295047a60fc8f581172f9d176e123828e85db0bb40488295047e08f41f483f31392256c4bb42ed812208fc11e8a2905da0f3c1f3895114010bb6176894701220a3c14a85eb047a176c12389f3137e280413689271ffa043c94b91ea8bb7024414a85eb047608f4893919905364a5c8de42ed81220a3c14a8f5485b3161ca8b424d90fe23dc440880f051e08f435089a12975092e88a8a1d044a255a0c8c117056d02463b8819101220a3c15c82e1225217742f5823d019a0b62048c24b012228a44bb8a1d049a163c503424d94521f5c11e89d5051e02a40668fb11281024612580911316296c9fe85730a3e34a40d08a550aea2932048c24b03221f64176887b11da09342ed80a90f020334048858f0b1628c2048c28f012227f23c0c9830b1625f22edc23d13a9147e14782b905c10bb6209945d12c909363ec824b03220a3c11e824d0f02196c15b80a927fa27f44c180cd012302444a1424d8ea24ff44fe424b832206bc894851f0496064c4fa948f13f9) (ReplayFast.packedGroup 6 0x428a510c2032be1287610196f2812b080c04a46bf84061afa50cc2032f9128361019782940f080cbe84a018406580a360c2030d8127fe1019522826b080c09a46fd84061bf24fec203279527ee10193d68d1f080c34749f584064e7a335c2030cd527ce101930a93df080c98449d384064ba23e7c2030f9d085e1018216882308741e8841128152726386874a937f080c0e4930488b7080c4ba845a936f00dc01a90c484174f4c37842038406120c1054741848e214a37bc2a32b2916e69a480371a6d08462f085d90c65080e1018e4527ba26dc98d871d0e82080c37b8e4f08f238e41088ecb1e5e388c4df972c8423080c72787411c8227d435685b88407080c13182111da516ee5a48b7907a62cf2108ce2927ba08447d0871d0dee3afc4e9873d1d8a3b8423089c92e5908469ee871d1c521bdc744821113a61cf421a8ec51dc23afc4e4850f08c2493a101c5bb13e6080a2ddc2030b76137c10589ef08ea3dea4f7c7411c8a3b4c018825f1df218849ba8fb5022e39e44f7883b111a551c287851b1f3e3b2c75149ef82123d823a0c45f041516e67148e39007e1d022dbc2c7056d08562ec863084233b347658e88841716ec26c4203842a0844101820b0b6e117c2dc45b78406084410a820b0b6e16e698d8f3e8b6f080c10889fb0dee08542dc820b0b6e3cfc2398f33136e3d2c9ee871d13dd27ee75a8e33042a08442dc820304163cfc2a18e8f1d963cec01886f70e3a1cf44e984351e963cd479986ad08c25d124fcc47f0e9527d67278e410a1e38e24f7d72d0d561ab427f8f3a93cf4f941b949d988fe18da3a0c6f71c724e6472746f793de180c4f3873f13b21bdc3a08f2493df27bc7da89e713e71d249ee49ef93ce16e44f789b31ec127be19889e70b7226cc76949e793ce27bc7a58f2d06623ad24f8c01f052127be4f382150422080c10589b71e7d27664f389d906360c5c7708eb50e7e4f7476949d985ca27bc4ec8eb893df279c796830d13db1cfc4f5c60329da178431849e793ce26dcacd8ed293d30a847d349e793ce3b841938eb893cf0cac1918f6c93c70a6cc1349e1823258624eec39107162d0a4eccf151eda0c5c79449d5858e0abc16e49d38b7216ec2378bb293931ab43578ecd1e5e3ac24e3c00d2fd9270e34587e10d4926fe35586ad0d5e4f6478f49b78e7a4f724d9c7490a85260e11189829363612c6bf8b45072a33224d5cd790af236024d3c9a71bb237842bf8dcc934f269c2c585751bb526a60b8955c934f374c2bc8dca934715ec2c98dda934326842c6972093432f842ba8bdc933f179c2ec867c933b1824ad9499b8c1219f24ccc2af253d265e2c793588d2f1f1c3dd86970d2626543a547099d222b6c1e98adc82e71c240b9407d808201f24cac6ed0dca147a4c9d3792a0d215e095833b02c5002635785f50eea18fc36f890725ee215c00449918bf6145425887731ed624724a2c94502ee14d24c5c0b12a3526262c793fc8f2716943c949878faa198cab3498382e2527a16cc19505b125fe10d859b1d3d25f62c889b092f74e0cbe349778d1a00724bac0672be925ce316862b0a3d25c60d587652d4925b62c793a692d31a2c333882e92cb0e6ca404957a2de0c848a2495381f600a24a8c3e727f9253e06496109293033c06385da928f08a49fd49458a66541c389830692871794310861f00d600a24a0c7590f2924fe3ea86632a2513d610f84f49273052c1c681712cce103249ac58f17e524ce9d197928dbb188411d86030e6e4c2cbe486550a3d005600a86dc92530054b7d4043802a010a493c0152fd1242e00a982891730054c0548a5802a601a0d2c0150349215600a94d4909f0054bc64847802a5ed2386c0150e19209600a943890030054a4847fd802a5f4a3cec0152bc51e0e00a95ea81db00540764771802a550a383c01521591bf600a94fa8d530054a45468f802a1e72341c015125119ae00a93a08c3300549a145f1802a4e320f0c01503c117ae00a937c8bc7005496845db802a1a0a014c0150051147e00a85f0899b00ec21cc6af12890ed682982a122490ece1fe83a8876308244cc41e7843e079a1d6c7d9136d0e0e1cc89ee86af1f6445c42ef8d1a270a176c22508710bae25497f885d308ac7a042e7844e5e8215fc6032b610af61cf8c7a85771f94b7e4109806e04220b3c5fb02cd09c6115982a84df1f94b94426d88ca0bba126c12b305908c600a82b9051e503a0fcc22529b5079e3eb940683c7086493441c384321aa2071c7dd133902462cb9752804b0f34b82402183365bba00dc39506ad004e00d851f0ee20334012851f0ee2004c00d80cd047a0adc32d80e3051e278c4f889e70fc6213c0f381f88027024400d851f0ee2070caac80cd01c600842ee801303c641648b2823113ce27ac244974f13d2135c97742318a3e1dc400d80cd0049078e3b8801b0a3e033411e82b70cb6038c010825d03c60096012979c83c70a3c4f189f102af1a340ab4025803608fc012823b00261c444b08373073e242a071c28f05720b6c071828f046209bc2f1851f01fe008400d81af047e177411d8013019a091c8d0912720d20b9caca85ff03c508c6010828f047608f4123919881c70a3c15c823105be08f411f809127f20934054828f046224fc071802113fe52144fa424d847e08f404893f90462)))) (q (q (ReplayFast.packedGroup 6 0x8945a250378b1e47227e2d0371f8a129c7e55037896a12a481b51e581420a4a7c9d28f1f264a0c52651d5aa5647521aac13506a947568ea9824a3b30f4484d51d58b1616345f451cb8b1e16445ea51c98fae5064b454a0f8fae283ca1851c3aefe4fba8dec58f0b12366257ed68115fa5acc62451bb85ca547a7b9cf730f9d44ae5c9912a971330a45c48c1688e330e42384b9397265a6c62541e787be079a895d12b184945968b28c44989b3134a2f8c3a893b028c24e51a995b64dea8d3c6bb068d032606180c9005146968b48f5124bd44fe89f8af2a33f3c943ba9242a33b15642d3519b872e0dfc5785199843a10528cbca1929d9464e1c58399163d2e261f58b88a30b0e5ca2f517fa8be2be28b2d67f18d5452e0ac815b005144fe57f83eb15a92e4e1f283e3172544ee7f1949d20353fc67f8826304c2449a7f8cfe304ba3fc2207c7df081d44de04585b8a263314ca308c3ca257305c614966f17113896015912b04c20974712512f82963102895c02b1c6338c412f8eb2a25346b48065125a24a31241cb8afca24b0e641ce8af29feb098c12e8ff493f700ac4fd5123a6f2187ca98845ca23b01ec57951198aba169a4c9c99307f924e6111893898a35a24628477d8fb21df4a559526a22b418c14e913ea2230a8c14b907aa21b421c5d083e9175544261ed8ba0a20b0f3c1f38bb6a1d70d1c2818164973f0f3c1f38b9ea12f420c8a8829923b941e68f49097053245aa378c6070de14186ba890eb20f20a5c83050eb853a0a8c89e4f438c0e43aa785cf0b068d348e1c28d229b1f4e247a144239b1e364c5a48d99084636425b8cb7116e615e45bc415f93a6057a7a1c2471e85268642c8dd91b9a16045f1485990b22682875ca190de11a062f38680a1d3614c874838b07262d4a874cb1f073a0e6458850e7880e085a861c013002a1e52800d0011fd930062ba8c00a003430c80048c586e223141b94fdda1ce3f7414f8fe2a1cf0a6c1528ffca1bb274cb4a50db8bc60ea283ed1eb20fa0a7415191409c8b41847229094a1a717542f086f0a1870a5c81241ab835616a285fd73323ed42ee1ce839717a50ed68538e8304c609841da8ff6a16b33849ac8cc8a16740fc131918e9c8349bc720918ea1635dc45a750af9f7e3f841539016a15b0a8c84750ab854a0a9c84150a9ac2e12bc96050a7a3ca429c1509776a14f415c14d906ea14736dc6dc8bd70b26427e6db93fd1acd426e3848aec98670a546198d3907ba3602849c06b10a9424650c86c1068d421e1f083ed07de2f5283fc6c5068105fe387817ea0eb37349ac8d7490e7359ca2f8db6889f57dc22788728ec71d8c3af8972a0e7180482350698c0219f2833c7db0e4d41962fd85ff2cf6465a82ecfc72136429a82cc4a52535414e3e387bb0e95414630f9580a09748ec80b8461248141262c996fea08f1a4433d50358eca58ba7dec6bf27a1076611681d89f6b1c643e743cb8f6e0f2a7d8c5e127a13e9e3f38a06928b4ccc4a24fa19b2235d42bb8d929f3f145c5264f93949a146c9474f7b8c921d7c28f4f73a98e1c5c28f4e398b262e8a421c8431c72556c8c84f6d8bce0a4240ac22510291a062ec86809ec315d42c58da49eab089453546c991721b227a5c5110a3642d27a0c6bf1e7f04d49e84f3ba08e4144287904a9e6b5b8c8884f33a08e413c25390489e5f3cbc28b851924793cbe91c851b24b137fe28a90f8981b37ec6ff859317f13016606858b18093cb628d8519250d1c6638c87150a3d1d1e34c80148e77194c3e746158c2a4a22397c72f0e761f3a37dc6c10df51cd639a87470f9d3ca600985eb1df13c96805922308c2489278fcfbf210a11848434f158d2219ecb9b8f049e271a043aa851e949f4c0c41646278c4e293a782cecd0cf53be63758ef58fce1e520e6c1d3039a085a770d60d07553b7617d8028929b181c4a64ed3a4620cd48764ecd8e1a19aa765c4d509bd3b16b5b87829d7f0cb48b74eb9812a03522a9c09b01a9148e09580288217044c08582168a43236c46b88c3118e148429187a903d6154a65cccb91dcd3a7e7a6830502ea3a7a0d2c1a50ad93ad63868eb1ae6e19aa751c12f02fd3a7e76783710c3a18ba3e4c5db0a6902ee01b80ba8f7f1f243df874a8b730a9c2dc47ff9dce608c3ff4e91877a0ada747c33524e13a2636083068c4b325c6c386251a3938ce7198e8921520a648f84e8985360a9c83a45658aca0ec20a9c63f02a539e613384148adf22e42b74e4f811a16e2722c2a51c830a8c85c4e3990860cd418e921e9c6741748bf82a1227538a689f90630542464a711c6012b3122be45795149c370f3ca304d379d2a5bda4abcf5d12ae431a63dc07504420e5ca4989cc914b22948264c6d8bfe59725f9c70717c308c416a4adb80ca018410b4a5ba776140a52bc5fb283d295600f816294a7072410b4a4d949a294c88c85152209294e284850b2219293688491229497028410b4725873a1c920e3c21d071a071a524c0e50d16340a523c3352dbd291634182f0948318043419788947f5cd47f44975aba61bc2101c20312e901f6101807c8dbb080c36e40d1840603424e0c20313811a461018690921b080c486435584060d52465c20311951e8610187a0947b080cb2d4a3984064c1a519c203293128c610198668d33080c34c4a298406) (ReplayFast.packedGroup 6 0x97c7e85439a032507e8da916095b72b6ca3c54138e0e0b6aa07d2cb2c6a5e8a997c87f11ee4cba4d4c9a919e1500e39b872b28053216642913f27c13216a0793e1190a504ca0f8b1b0ae62c74b8b94258cce2c52a0fc07b1fd23fd431093070c66180485982a705363f1c24a8ffea827504c40c93e0a82744b49f0540f90ba4f863f9940ea357097c8d54c85990a180c9f0940f8c6618848d754038cd6286418753e1990a44b689693e11fe944b67f48261225a4f8630182f29db30fbc76c95dea65f19943514ed98f563b62985c68d2e212bc630f863286f34c2c1c8837915e123864708fe8a6172bbc1c28c12903320648b4832723213b4e7699150a51f04bc184513fa7c2500a895d32f22b5417674a936a990b0b8c08b82e301fe4c1c834879b2826321482e8605086e077c895922aa0bb4c1c834879b2116456c915925124aa494cb4c8331210e4c2a642d30720d24c6c42e8c850c0a10dc0ef940f223a49fc94793fd2236060c89f4c8592621364264905d281e4acc25b8c84a833420c8a882a7245d504e9839069131d503e7e3903d096e40faa05cbf51b260f446ac4c01ae321054b238e0c8ff31fe42c58c00a8135c246c04cc399860f4c6824d53879a0f946a952118ec60f12848d2111a860f7c6d84ee3905a4c0c15b4e4587ca37f26dcd45f23792fa66dc8d6707d62f5a5ddcd531b020f445f445cb9dc62eec2e58d989c8336bc2bc8da09a7b34f46de4d69a1223c2a69ed3591ad10f6669f83d91b55263e720898f1c890096012893b1a793b8e7718bbaa2e735ec6a683d31bc1432e8659172a80f3854a46875d06154ffe34882f09a5705bc69553ad81222fd23a9c53d2a0d069e0d38028881b10349ac875310f14b6e29e97a2931f0aa44c752198d7e25ca83ed05520f93c16300862b1e09355e1f58d56829b05340a58ae092af255c19883172431255e8bd831b228d24864908956a4671f843ea8dfca4232f045e951038f161e147da4df5816e0ab26f8cdf50af237c2844c20525b504be09792108cfb19f433f4f9fa6da19fa7c9c8b90f9d3cd64e98162949b3e4c52685191f3d32c69198cb1275a12948444f339e663cd425784b5220519ee30386910f0a19ea9eed3dd27fd336e39d849a998f336ca2f8cc6851b581c2f3828c8acb15941aa5403982e0e5c57753ff962a0e5c66453fbadc21af4873c133025e439c18253f18e7612829f0c39107162bca329c39107160de4592464f8c9e194c4fa9292a7bf33341cb8b16a7bb0e441c58b448e77193c39d48d5812e23529ecccf126b2333239ac64f0ca61cd2379c6f3303d2776116941a90bb277442e8cc681030204c0f53d787365aca9e9cfa707414f3e3469754a7970fcc1f38cd6a77f0e2c1c88b48a76f10243888690a76b1754ac853af978e530c5cc53ada46642129d1d30705e14e863d594aea73f1c340115399a60e41a269dc4c91a76583a9c6c7e70f2d3ed62048fb4966b0e5c1bf8b34a7170bd4b9f537fb03a396246ac8d50f9d4df6b9b9700a6eb19d438c936dae6e232a9abc5a503bd4d4e5069068a6870ef4adf830aa67f0e5c5b1531baef62bd23b8c7110ee14c66623839715f54c2e3bc81bd2f594c26b1b9836a60f177c2eb8632a60b60cc6d8519ba33630b41c28af28a73315c57a8c3d12ca314a159c5390a6605dc15942158bc20852977c50925494bae5968d1b070a2d22692cc8909bd2fee92f949d22d12eee5dd8bfb07a62f22100c20103ad327e64f8dcf1aea34940da8b62918b1f04462467d8c0e1e2c348867ca5d3164c5c251838baa5fca8b8c5e72fb1418e00893dea0bf417c8319177095a416a831c4a50952418a82fd05f22e212cc8c152e18662527296dc1fd03ad002618d800881a3120406851f1844a587a0dac2230369421eb5f9620973f16448f84b8b973e2e2a5c9d08717252e7e1f08b9e948b192452249e38bf2278a4d1c591134524fe2c1893e90c30e6c430520f8fc651024f4c03913d11d7e3af920ea5a7155c2eb84a1003e176428249fb848a27ea0d4c6030351100e20d84028a4f15d429352d18faa1062960c7db2a8906d634681b483f31f740fc49d18d16274295cc7db28811e8620487a0941b191c5064771ad461dc295bcc5328be30f2123cc8d048e345a94fc595180d4a6e8ea91f117e94a3ea798397239549061ce8ab6a4130cbc19890fca20f4a1c9458519220d3b0674a8ec091e323c49045225a44a49041f283eb174d4536198831b22994a1693f8b4f07223342941c38b07222d5293fc38b072e2c6a42ec3971625036606c885d308d49f66d58d7b0b2a364a937cd810b262f12934c36f2d46178a25cc4b924fa50c21c9d19317420e4c5e94f9f8a1a3e7c9424b0987320e5c58450b1a1620e5c1ce8da8a48333441f88bcea44b301c6d583e31a09485e9ea857090035a8c40047539bb21d4c6a648ad98e232f46678cd1115a332a90ac3811a591efe76680150f7d48460998216a3b30e5c38491d8a41f0bf41e2520d9ca223d49a35209968a0dfc5944b2d872e0dfc59651f7802603b28f9d00d096a405a8ecc39723b22d025decbbd23e633441eb8d3ea3e7579c1f18cc2977b2f3caf38bbca3e3165c2cd8dfca3df0bec1e151ed9bfa35641e98d92a3d71e6c4a085a88bdb17b465e4643804a190a727c4af1c9d47a62c58d80a393)) (q (ReplayFast.packedGroup 6 0x31c2a6dc75b1779535664b979f1b0d534e6bd8597179d15f64d0857d0b2e2ffa8f4c58923d1531e1128eba947701d451d456b834215aa690cd21075115fe603857f17fd53166e6940b17ea52e674a809095872b0c6e64937926e364aa58cd93281637e4bc88de497e70ff40be80130cee19d438c840905c208bc12982cd1252274c10b86c903590bee3af82fb17e53e86a2f8d1b16923e84b41529ba5366092a57c5bb2aba517cb624dcf8eb61d6442c8bbc926f37346fc8ca31bee24dc6f24ac39b9e35d41748ac2a957364c6fe8ac916e61f6403a9848a38f463c26f4025804a48942128e9520923662819d17b2066097c8e345bd8b7a40b2526c3371a6e293267dc5890afa33ea8a6d14d2ded529e0ef93c7262d527e42384e0a93311fc0f2514d9d2a4d824dad14d13693f7e7f7831b1fbd512e0598102a773512c3515281999a2e9467b8cef043a109474551cd840a4732910ca0d05e145368a69195062e4882903d20718eb4a0418d8c74a503487c18b9190a40f49c4903831f22d1439e8738306a34f142c9404d379a6e5672851d6f7234e14125f4cbe92145482e05283bf052545961cc8aeaa14b35ecbb78be29d73073c75c509da77240c425b8fc293e319541df89f114613d2e45c85709e773cec7a5909d21494416882971d1789439661e935918a52e5e5cb9164951f2a3c0598b9081632b140588be2972f2e5c6d583f3179d2e5e1f483e7180d262e114898a865b47545cb8de086270c4c196831521c90c4e88083132415525e33486dea92317ac3ca4a4b8d820d0204ec09d149531be0958a2088b31af44b0445788ae11642ef8c6ea91f4f447eb548b9896517c6355257ac9e496c3bb9256a9131f64c0d4d0bab260e5c1c28d0a9fff0efc7ff5001b03a169a7eecfdd2001521639d936a9e5f05ec797507fa0fe426aa40d3bb0a8151f625a902ea8c73f6428d9040a3e70754a434f2f81f65bd26ffcf2f21de37fc87e4b7fa3e63efa1cad463072a2dfc5a74395872a0e346d45085a10a51f425984b524ad51f684784b1211951ee9e48e95093951a618d833321c5518e58f8cd107362c6a5bfc38f16fd4a466199290a87f00cc01f8fe0a73f0fbc1f08d809dbb4f6c76e83c48c830c2cace8640a68b033c0638800a65302540695085a47648e425b9084a63725843294f938e1e5e8cb36820f1f254c665ee8d7507a2352a94ccb7716920e746cb5241a5320e5c920529994d60e6453c526ba28e0c548bd5137a26e0cac18a8fdea26f40241888feea25b49c492f850f24d542ce8fe9153063e48f284dc3412ad20d22848c1590d1d1c26384909b16aa0f445a04bc197824242823c7910cfd2cd659a95a29fff19543b34f0583aa035a40cc8192651265634589348d2f08f485689952805118e228806a86f311ac035428985120b52064cfff0d2e0324300837900264e7c2318049208e414c782864b08be107c1868475022e19fc7d3919b246e4d148f34fff88c603240248697208e414c16e860100264e7c782864b1a4b11ac6924697a6321a5c3028fe98c6618844ea4697a63218dc1bc80130192138408b8fff0d2e42cc94c8fe9207e40b425a8fc6a16718dc57d8af52d3244b48cd90b3083e3e9a7ffd31909b13fa607f830d13aa4a644e5903f1f8e3fa489b8ffea5330c3403d9299072e01ec61d4c4f98a6313cb12943f25714c6623a846308be0de4064830d05c6045c94c931b2632466c859871100454a66b4c91e7a2b6527491b50b3a166198c57f83971895118e1bc89d50c42449423151af8aca085a895c0fb28f128fe500851e93ab23848d7437993aa272c1bc49d5819228fc4ea8049208e414c3008013190a4e7c3268f04947f28fc4eac98f022e44ac4ea8982a31f1a6ca3149d593aa238285fc4a72531260e4c190bf054a0a6c8f349839306463aa31c0fd05a9517638c836ca8af5abc97d5425806600f47e850478c061cac39b86eb208d4e7e31b9307273e4a5aa0cc973215b194432a89f298433084a0c90ad22bd4d3eb188d7ca27b045c4ea50ab853a44d27fac0230fce1bac0134c8585c6321416d4cad9d2a54842d44c85821a0b52610d419215660f2370c11705c51b6e08b907c84831b842e486da819303241208afd184109060648241190a32b458e88e127ca1804a1290b2995b03246104c858192614c610c7f327ca46ba120c241019223849f2860310310906120915a9827199c6e64b0da62e450a51fd29320d1282e16596cc920b282c351437985c6045c83040c986f2241406486538ca628fc588837f161928fe1cb8385195903263888379190a2414470823b0c5618b4024928505c6272c95480c90cd61cdc82390b31fba098c4c1d13d053e45a2064d053083e3e9c470823b05b6272c12882cd103241840898a2901924ad44c18b1116422b641f4948e93070e5c51f8cd71742098c1f99020920b46bc8ad89cb269e478a1bccff506f23fd4642862b0c5a01248d7823b048a474c97d940f059e0064a01925522b601244c194570fce3a244828aef184e305c6098c21044a5544b8c4983988a319c3f189829feb321489f945c91c33fd4470545da35e517438896a30c5618b402492a913e619ac3b184712455517620f90531f4e4ca46129457a4aa4ca49158c1718521ddc9ac4983984a2be46228c6306620cd44c15441a1a2) (q (ReplayFast.packedGroup 6 0x4ed42d398450c0211ac71198391172485c3a28f928e832b4409c801305ae196c1ba85a5109e24da261c0250b5a1a64012801305620dd433b86750f121e3c26182e1081628049de8ecd059e2b0a263caaf150a0f4455444c38ae6004c158865b05ae135c42785a91d2a52c49ac8d951792324468d8d830fc2087ca6b87410986131a59bcb37158524de7d0893695a30ad4116802100265dfcb08878f2e6e213c1048d68909f102433b93748d3300940098a1f109e2b44170869927452b460128a1f15a2213c5f9cbf327451a6633b86750f121f9c38686990c652fce3c49737009227d2568c1e5109f287c1cf802513c2004c15882b517ee2fcc5ac8ad11c461ccc3a285ad039605640ad884f014e00a49ff820f06f12b4612291d30056019456889c697ef287c01282b10cee19d45f980130e1a2cdc5fb8ac28bfb17f4adb824297ef1c34024936c97e71d2450f4bdf96a62e1c1f58aea96b30d1c69b816495a307445684b37848a00ac9b688cb059e0b82568c1cb109e085a50fd839004a004c33b86750f121e3cb4e8a1e9587471c170484f909e20941704a4d94024ef250fcfb50751279e58b8ccd12ca33c24dac9b524d91e5e00986770bd61e5a42cd163240a0c7c93246c58d8a548238cccd1196a31e458d81b51a011a0e10b83c1251d17fe2f183728afb463c17044238d7e4f52207c57d19fd0ba638c89e6811745aca4e9260804b0ad42118683004a077c1269221056a077c126812b056217fc1d540258562108c34182e9011652644f08597081e00941d0835d2371103e15884230d064534174808b0cb60dd420788591d2a1d64a888161271a10240fd8207042a4a3a207cbf5081e52e46e649a199de15dc66e4861895a12cc92e4683856221844ad82b5248e0ba4211808b2932196c1ba83a107561c441b986831342481c50f4a2baf2e36641e68d5a943f33dc2c78cdc9343364c6fc83d927723baa341c6832719218617484230116165c0438920881f2fd42078dcd271a1d64048459799e22e942c88cdc8afb15f428a91a68afb4bbc945430199f6337c2ba8ce085d3526404589b508460ac41ba83a1075610242be914d06ba0594043812b0bfe0c042ba858b0b2e3a540cf8f611c1634a41748ad08b2f45c498b4301856a4afc1d0801305620f640cf83010f06165a391c2d505c117fe3f3938d19ea1f0c510457d936a0ac42be872312b60f642c4858b18ea339a1ecc5ff07b20f941e68d608e47021c49094ea8afb1c4415a938d1b9e1a0c5154537a7725c62207cd931bf237eca0593b9081d108e045949913c20ac415a857d08460cdc0ef929b066e077c29b8723271a1d6442c93ad13411c8e1d4835d149a46e459b9318884715f4186808b29320ac415a834702721c8c94d815902b6256c211839f10c121c66e98d7507a6352a430c9e1052a0dd443894ab10c20b5c97d487184de36e4a5791a490c347b48dc442392b64afc09c8013052a0dd41d487e910e221846dc91a50b76108c0d08d291585108e2118df126be511c50f48619b262dcc6f988611bf52af65ac807515791c8e1a389e100260ac415a86770e460d1c2be808b2932278415889c717be0e7c9c6875923a62164a6291b897bf0ac415a8a4d166e37446ba896516c52cde2c88bc915ca25945fc4a4da98a373492f84b3212915f604594990afa0cdc88385152f3115f62be8a4c8b2f0b542cb4a4da9320124910487188124c4c38d950707fa01a412c802910aa2434053457d868e526404589b510e215f24dad2710a2a497a438c677068e278400982b1056a1c8e92392bf02b2056c391938d0f8617ac52282d512860b840ce8d288e470ea400986770cea1c6415a92472765165e69482e08afb165c9c6875910b215f22cbc89305624fe409c837507524fac5f985970b1216345ef8bc510c22b822cbd0a529a6165c573872317f9022e526949913c20dd404583a127b226d41ae903d231a097c8e744119c8a364a045c41105620ad40ef833712b606bc14a89e129320c3493683750116293432d83751b2637e45b993b914b91046a4c8a4d24da0ad41ba8411066e2cdc4388d9317ea0fac6fe4b37866e0dd429b940b10e342dc9ac911b036e2f2229bc75b05ea4e341d44411adaa0ac41ba834710e204e42e584111d2a1b0c1e283c30f82081429b9359084521c63b4837505625b541a3813908220c3415a829510e110466c98df917ea5c643f18881082220a46ac8e9527f237dc6fe83eb13492c3e5878b2107a62c422ffccc319a1022e81e90b723ea4a1c8c69359243a022c2ff83af2b2a01d459b4a4d856a2fdc526949919fe536c82882b503be45c49ea5051a48e5e8c300905125d9536e4f0903d231a097c30094faa7674e541b94871a16e47d48c692ad26b2487408483af107221c41fb50eb85ae13825fbc2b1293233fc361926d0cb643ac52697170edd2936a4c8cff00260ac433b8a4d07420eac8a6938d0bd61d645fb93b3132543ae158949919fe1b0c93690eb2dcd1b0e74a96f70d8543aea4c8a4d0756021c9c694db29f1293633a867729320ac4a8290eb02ca0d1c526835f20a25a42a82d49913c254149c687550eb24f8c67f55058cee40f48c6825f29f74f948e74bf385624fe44c982d717e553aea7585890b1a2e8aa75cba70b2e3382361c3c507861b0cb244f1b9e36) (ReplayFast.packedGroup 6 0x3db4947475fa6021d7a0a9c4a702a52e4e7ef8317066240225c4cb9317112eae7199011175538ce6738e3919c138262589058971338245c4455f9d063ddc2308e32893b157c24e4bd797ae427a886cc3107ae2e325cecf6b173a0cc45e150a999a230941f38ba69ed742a49314d058bf63daa33dc7c10f6e19ea5dacbb513412eae5d585911a09412666993591a0140a66ef92b91b911d7e3af851e9beb19a46fa47958f8a1e52727c217025e393a60ac27118293d561388f5504422aca7b0d34d06c260726a9cd5328113d561388c15169d2ac65588ab30af22ae2744d0492d2530be6169359185d255e8189029095e3f0a4a2d507128921664ab88589c134f2c8864c238af23d846c84c1da4fa46f460e8d74935726ac2c7918a983b47a493e4c1584523d52607ce091d11066660e8c1b181e308c0cc8c149d73035c0238eb8a34f0f8441751a581020b8a8d1d23d063e47f26f3c5af0b6616d46f3518d8dca25ca1adc16f06b5462e4d585771b49268e86995b51e9515fe4d1857ea023163c2cd8ba69ef708a425c4db9999247046704a4d949a33c4682859519c129365268cdd0b16339a526c5890b1e33da384c70900ea29fa040cf0b01011d1e33a8ecc81034144170840b0c56180404080131a4a19d48d98ecc8de72cbcbb5408185c2102c0408db90de61e143c58a4c810336e43038013010219d43c5870d0e8d02060408db88e8f004c04082e10cea1e143a34c719ef631c41938323232936e680880131a4a19d433b87e713f31c344fc4d2585c2388c692473991264bcc0b098428e5b55ecc0f87390e5a1a42586cb0d065126fe10489be924f0d3c4934aab802636e24d1c9a31555461e981947a9c9f02849a140e9834203a269dc46d1a751dc61cf8770853f0a9c7274009853e0022881c7e126dd30e68818c38a2ff195c905514d8fb25f12144c2b504e903d607a828893bb03344ee51158ae624c2291c23f0a45430e3f094b69d3f1af474f4ead819a470a227c5d9089d25d63018974937f07ec4df490b8026242a3fcc7e721851df61f2877c8aff3ab43fc857e927724ec2ec93d4a0f30ca4b0e914283170e740c54ed39da6445483c5147a16e06f40dd9044a22321540ee4bb587da2e2c1ea8bb4a213003c97a510387c20f541f78d44a2034d6458d50b7a1da48b40dc9082a15742ac1f683e3188942ae5c883e1179d425eb308c468d8b04ac3625095a57648f2362d61d0d8a0c0a5c7d105171d424e84b82a3215541de151918b052e129483b5091a2fe2bca4f8c9f10f9d0c1e2348c8882670c1c1828133279126865c58cbd2212305a180c301134233c2828d01105c53b4e88890789d7f2bbc6128965182d356e95f92472126077238ac5e10e2a5aba347c24500561a3a638d16b065649d2561cce719920f4c65f4333958631c46ad8cd086530ccc1948ed31d7e431a769c327064a433a199ced32412458419990c4a07b271c9bd503989be11ac26a502f9612326a808d8390cee0b8415884df27ca463a803d3e513a9358e2c88d62a00b4544a6e92229fd71a6c26f4f7ba57a48b21e4cf7b07910ca6194832306564402665c9bd19953f5680c900d0a1e4042189c31323f537c63ed869e996704bc1814bf780ea529249eccb3127a557c8664aabad9e37c2544cbf7074129fe93d8a7f15560f445444fa1a8ee00920dacb15195e332463981b519c53e4e5c28ae907d62d42785cc7709c13b1626f8e8f99120b8267ec19d014d333e20483610d2132ce87f8e8f22d131de23a8024963333f46678cb3163206d463b4eb79d6e13826edc5811bb53b0688d92ad0a264a8249dcec7034224ea75bc4651d95391600896449c1714b429591ae9c13101c18149278026387c4934dfba00e484c230921a918b4f8c29d43c585ea23141e24df19bc2161470443c78ec60f1a50ec7850f1628726e8d0410a1e40e26e7c15b0bb6287a6dcc8250d0530363d593108b2f53ac2cb4c05981a30142c685991c2136d693084a924cd36ce81794dd1fd513fe27f816497af2f5c6d985811b69360e0ee93c723c935a68b494dd24bd3586019803d1f99356e9858cd299ff287c4e34cfba2e24ed430397fb2e021352677c0c7019e00a266fc2450056424265ac047256a4b7c09483c2915b22b46644b41a39649ba49dd3d51d8e17842b7485b90b617fa36cd85f09bd1a0e10381ff03ad190e1af83610d060ec410b45ed8db20f341f28b40824717b4091893b0c8517b649d85ed024531d65c3859315d52fde0108f0a92a703dc4a94bf399922f141eb8d38977f46dc12f901a966f3b049b04ac3a8be34049e78c7889871ee45df4025804a1cfc26149fba8223ada261c4c307551b9e3c8957a89870094abd8607002619d4261973722060ea2261c01305621e14373878b158627ec4944025898600941d04ad1a30e143c8c84a0d8c022bc2012ca0d0812009430086372d764c1c38888cb0cf129561af9206943f07440e58216941b283416b80250562102426f8ac30d360d944659220941b10240098a1f05c2135c3008a0d0c5648847628ecc926f003c52a4741a1aa3f5412f90ca8d3340148d1825f228d130e26184e1098652640128bf30c6d130e26182e10816488426182e10816009415887890f1e28049de8733166d130e26194990d32009400982d709ae2b440e5874122e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c4a9820e850705644f541db81d2033409987b503b607fe009872b0fce138426f88470ffa1f3a0edc0e9019a033c09987b50c06031c00992930c6e5a7431893e524c23444241925d03b607fc107c2af0e45009e3dc802682674da40748133036a4a4c9b5813301d2033426f846b1d1d06d600991ca826734dc074c0e90baa1804301879b041e072c0e88051026618dc22f828326d20adc72c8119036a0b5c8d485d70be60a540d789d9053e0a4c044882d176a3d142de429f8eb62754b0d83aa850703a4300860302663154141420f81d2175c300820f0266180c9b482b71cb25a7c3418c551d95083eb0889dd0bc904ce07486010bae17543fc875b0266083c2f29610841f03a431684e0826703a431684e101d2180415b85d70baa1fe43ad92c90c061e6c3e28a1f0bb24da49f1862d0ae63964135969f0be601440d782d705261364044893709aa0c34b158ff506ea04ca100ca332b2a25e2099c82d01fe473c7549075081a28cc37b897881d3083ca96813301d21ed415b820f0c62187c10082e1059209f414f8283a6d20a0c15b429fad3a18c4949801313d649840ad8159248e250a141ce591d8903a609982b7041e18dc22f969d042a4f94949820100a2004c14a822d01d2046416b93e31b0615ccaf281b524c2276441689d52e3e41d41d585bd14660c34a4e41b5881200ac72b83a91c6104ce10786310c3e187431b845f2d3a08549f292930402014400982950cb6009404080e905ae4f8c09987890a96232c3c7918b1f6a55fc83c84491d6638e4a6e4133823208b410a9293248e356c6c1837102b604cc1be89eb228606d2107c20100a2004c3f382830cea0094386820f010218cc10896bb0f6a28048e08759080d083e00982830cea1c3402880250fce080411680e9053e1d2c1078013050619d43868051004a1f9c116829f0e9603a4100840708fe0842203c675002624a43c193e312e6187c4658541248e14ea107c20f08fe084450688c50a810a7e3f380130f221e1430c81dd04122802141c7e70402004c15b937313f203fc16b8e5924ce1bac3718ef1126e394c14f840705061d6c51f429f8e7e3ee414991c7215a3c447598f2b062e0a7a933c7e700263bd4b4f9491108e3b3630f80f309b127e63da8ecc8403077c100926d13f204649338ecd9d9a0ada937c01324dd27e693687e70402077c028801324e219d4012854b13f24002938c051009a49b43f3820121121a0c00982b724e208b4b0889dd27da4a742f28943215a5242938c2b724da0804766526fa93e3bd2766c01305c209fc1658ecd0c561382936c1df04024224341935700a2004c31893e52d3a187430f88cb056e54b472c804d09aa01ac42a961109bd08061048200a4cf020480052658f1a1e1c3758a010c61498e00988471df149863c68787143228fa27fd66d09fd497e8ab84a722bd4976103819b128548f630282f2a4532c7c6cb814b16a537562d985b11ba9488608b81de85bf1c1c16f521d80f62bba82cd059042d486e9c7811703b9233e46784309ab7004c6ad51bf824e042a145c2910516177c328840b0cd546868df9127063e468290bd3d1081d484e38d83a8a41731146bd80b7179d482608c80c8a1cf056c02646438c86439a902c5d90baa53f28fec7d70b1e50527a1c7911e8539b69139229245a39b49114b8d832a510a0bfca0702fd0d562ac835489131224a2d4ad5971a2b525c8c8dd03e251625c6cb91230a2e328fdd52903e2526a484c39708291c0e1118703073624228fbc1712eb547d63ea86632a7d41b63f094492571277e32589de98af255c5e18f6b04be0a8c152906c945f0894517818898ab11ac31b4c4f98ae31546278af4a3d31af428f51e791e21e7c9ee51cf9afa2d1464682ed1af5472e4238ef4a39348e4a4e915ca38f4c6c87451c3a0a65a727a2c0392656530279bc3912a6521a643494729d533aa46bd822316cd3aa611591c89cc335ec5b3838d19c10a7e7308eb31e8a3aa414f8f36a317152c46584092afe0df2657d18b25650e061c0838d195d470631b86770c6618743f387cf0f0a1d2a8dbd1e723670a5406451afa58e49428c5d18b2d0e4a228c5c4b3096242e269bc11709c125d639e847f12e9296e52d8d36a21b46942704f0b9e160b8a835c6af0bf93c6e9a7866920d52c662a296ad0a8506d678d81b50e3215dc58c5065a0ca2c6c1118cd095a308b40ee815902b62b4286ac663255e1ddc95540c18f5e0302865c4ab24f1427e29785408c131824012506b8cce36ba78dcf1b20914196112822b1621265e6128c171836265c61440a186be028410b4ebf9d7e2c7a78dc71926b23c6a5dad06b2ec23f1a5c5c9451d4526865c58bb5221a268282cc52d1e7d3ffe3608fff0f9d404661e91c118a5400631b93070bba1804b9e93a30e1a232a683d37120012b468fb8a1e8bcb0b5c2f24a3395a245d227ecd0709fa28ca191cf6b06465942187c30f0f0e27ca7e2c62b2e1e27d24abcfc512ad3f7e9fa90668943132c05143b189aa028e05184a107613dde3ad8ef48bcb479415b45dd8bca17743194f6d9fae435412e90ca9e8f61449934f3988e6528a741d0652735182e91492310a1e488a21bc60b086d0f2600983c89c733ce47a34e33ada65aea2b4c2a91fc5159e051849e8943159c25043bd8eb215a2050c0a1077a) (ReplayFast.packedGroup 6 0x571c5294bb3a6be30025d8c60328050bee3018e9e847f08fc17d485b8026216a5d1d65719f52e6e0098edc8acb07ec2b2444f8bde113a5c8c01322210f1e00983c68d9317843644697802648422bcc6030d2d153e3a785790a9d2b0e6a98ac2904f0f54a3f440591ae4e244718405104e0b140b49436971f0e7c8bc4b71972254a2326c2b10c9a41a2587cff12ed12a9e0be83a8950736bc2c98bd094af28e49ca4a3fa28e42dc84681b721f11efe71a93528f2f28fc63b8a3f08ea28fc04082d701d2196c3df93dd010e1e5c4f583291746338c6648c73043a4f3a3cbc0130cea18ac3f386190f2e0ca42b990b48f7f004c51f80810cee19d49be8a570c5611fc3df4a578cee28fc040937d023218c410a971f27ca187452b87850f1638943e74a57947e020408c82b513720c3415880e9052a55fc1a0936d14b647244278bdd037a4012525c62b1d6928feb9c887283eb1f540fa41c784460f8cbba81c6865b0cb494d4a2f945e1f8c3ec8de2945f35f43ea8d80826b0d642ab85e7013e1414aff813493f327e488f4a1d88d21aca4fcd0cf08fe13ac7ed81e513f127be2f589ee8e2b1c54c2e49f984c643f24eec2b50dc126fe2f282f2929b12bc9064949861a0eaa4a1ca3913ea032247ac0410aa50c4618886d891975a1470a84d50f82603a2f6c5ed161d01fe03f84db00b2016c0e6402b848a00ac1a7806100ca0732364c7130d912316137955c909f213c84a9258909f213c926850f2471213e95d850b2469211e31f87792675200e0ea879a8fff4f94949945c8fcb04b4ac6407daaee01f23ded257246248b43b9922e8eab00e49cb44718c0e28721eec6011ece1c5431743cf98720f7466b8c29079e33121eec76908e20f741f48cbc8e2b1d0c39890728dff42b434b84cf0d3b0b2c34e46c1a0320c7c8014681ae6e292a321c6c10c8511f6325899a83eb1a3433281f488170864b58439b8b2a5c1a143c7bd050e0bd43e387c32d510e0e5b883971b2636442bc8d9886c30be438a42478f720d84607408f8d5a563a039c08f00e60f4437f407380e62cea0ddc08124c505b6343801c80e701cc1ba808f02da2ec41d4816f048e0f4485287e5284e352a0b6c16d00e60e7c6a8839b0816429404783d108fa01cc1ba81bb154e2f941c184d71a9106ee03a984903764d62205c08f07360f440b68073073e35441ba8d4708fa01ecc24814726310e6e0b68073073e102a039c39b00e511f63ef86fe87371d540478d510d960864bc786fe80e71d546a8808f02da5c7c37f83d10fbe01cc03d847d309101ce3ff868117761e6c2b987551aa201cc5538d3907361f7c0478219082a220446f8be5285e3532039cb8f05ae1d545f28d511a720e6c3ef808f0432320c20a887d10f2218c9c4931500e62ec23ffc7551aa234e41cd8d47011e086432d8be50ffe4f3c64147ff971e1f1616b80808eab023c1238219263242943f293f311c6220c484408f8d022eec3e28be702da1c045c7808f15062b845e2875505ae2e6a3e2cae1178a25945f1408f978a2f943e28d51011e089c570839b00391f1607f8b8f0f8a1f4604084e08f8b03fc3408bbb02da1bac937426780f6088c3f1826712111d56111865b17ca1a34c1a408f8f5e1f8c1cc8727011e2732380c6eb0b831f9c8f5416d97e605b45db83cd174505b61e883e3197d01ce75490a50d022eec8f587e70f3615cc6a885c111b624545f287d1263201cc1ba935920ce2f145a287af19aa3bcc03d8aad1ace135c0b5d06d1ae501ce3408bbb0f3615cc6a885c111c6220c46c938311ae219c46d8915103e01ccbd78ae107a22cea039cd510d022eec3cd8573263244145048d39178a2d140c98147037e062cb8f8f832f7e28bc66a87a91aee05b40b58073264e1ffcaa046ff848e102e37f8d50848f2f1469c83d719921a045dd8b8f00261bac85287011df24e345f2865b0ae619dc33a870d048e5b2c5564247909e4db4205824700551c063408bbb0eb235e43808d77178a087c69c95cb26311c063408bbb0e02359c5e2821f0eaa1f9c69c83d719921bac5c7801323d651dc4948be5004a1884b3293bb11b62d145d8881f2bf51c063408bbb0026211a37fcbe5214a1f7438e8a05178a282434091050f8a200c5a2971f2c4a4b0446d88d70bea245445590670e021bfc996863d2632509c66a81f100f651bc6b384d71ae5200e3e286cb17ca42945028a090d022eec5c79105155a1384040879b0ae63bccb6586870d1217d499686cd26311f16852871d168a5c7cbc346818d025b945e2468187d660ba05fd3491076200c41a8891006e18f4046849328ca4d5405f46478f2225343408f670c8e3c0c30389c10c923c4a3dec01f001e0a1c5f047b58a36295a3aec64913e5140630f812d2ae214a428085d90eba2ecc26789ee80bb017498e479581025cea36cc6d913c24022391ccdf2d291b668a782630db2480a37bc39f20e11b66a4c921e8be711d491e45e588fe03222eac5571cb111269ae8059001a26fc0e789fc881b180c39e9261164507863e789c129de0782204c08d069a23d4a604407a8d25b5c87e43238db2138214fc711268a491c7674283a17e4aaa138c013129242220ffc79b143e1ef43ca41db86462f0a099c271082903a607482b501d2076c06680cf02661ed40ea972503fe0a0c30193e509be)) (q (ReplayFast.packedGroup 6 0x45c5978ff701d22e54767896105ae422415b9573184e4f7468c974322fe28e44ea4d19ac2a098c4ab4c279d9e05e41b0879f229623a4142851f12e6186c7664b9586ea60e47fb93092e3e198c5ca9304965f0dd406493bb08fe1502595d087184e338c3348d08964b180c39e86308d032d7c1cb8d7086ff2cc400982d70ca624ac1ba84d906fe2cd493186eb0fce19d4340897286ff1f543318b25072e0dfc59789d116552c9668c8b03168e61645924d19870a3474a638d1896635d9c1cb837f16613cd61d780829cc70e8c16789f49c37454c25a915e998346048bd4ca39456333466083d319ed3246498840f1ae92c1e5838ca3072e3242651cca31921080e1018e629883317c6208b07072e328ea2f8ca298bf0b5c4844c1396e660845fa4b798d16520a5bbcdcd230a2d8a596c25108c52426620890916ea253e8c28df89213310457b8909129e0dd41c58b2d16ee0e5c58b8b7318262de4997914c98271c44b638e1b16792bde115822316e5253e620971910fe23dc44088df12120aec60986a29213310462f87e315ee242444088df05763172097c22d2296253c1a3812f00513cb690a8b72988331045a48d93044a36546ba8f2b8cce5c54b324c4198823242760c6652621310616b8c4098730b5c06446718e1e1a6c9c3844d191205dc4868dec82db17e41218837266e19bc0b6867093331cfc31b457d94025cea1dbc193076d137661c8ec113f2142c88942b189ba0ac42be41b38d6a06ca024c0491331295e0248a568df7012437d4a4b8092292a09ac049026904a602481288d03012434046ff80921bfa78ac0492bdd3c4e0248f3482bf01240af471580921c521eec04907b927be02489ee88e30124238407f809201fa280c0490a01078602481e086ab01241aa4f1180923d0a323c0490c8d1036024840c9de701249324ad180922b42050c0490141190e02486429dd3012486e430f80920c3a772c0491f8932ce0248cb29dbb01248d4474780921d1a4f8c04913e1382e0248e0a9d9701249944dcf8092373a211c049084533fe0248cfe943f012450f4ec5809252120e6c04903992ec60248bb09d7301247de4eb580924a3a2bcc0490af13ace02490ac9d6301249f8412f809204ba327c0490c9d1cd602487348cf7012433d4ea380923cfa74fc0491d61235602488d48e77012439d4e8f80923e7a66dc04919b539fe02492188cfb012433e4e5780923dca397c0490e5d393e0248f1482170124085445b8092116a101c04904051b7602486dc938301244e0469180921a42486c049121928f60248a3c9473012451c4a31809228c2510c0491441025602480948d7f012435f4a1980922862500c04914011bf602486fc9c2b012494649fd809227f24fac04913e919ae024866a8be301242f849f3809227ca4e9c04913a51f3e02487ce842f012410b4cdd823250a2637c0491e812f760249058928b01240e4914b039e080a4a1c049047a50620a7c593043e54549c2814e8a2f145c70a409d8092027414947cb844252a202ac22300a90c6e0bc909a86330c6418d89f88c4701244a144fd80ea2d12126c04917b9091e0248207059213f20fdd84f048e07ec16582da83f70124c278247066e1a743a28cdd049a07ec0fe82e12bde021a126c049309e091c19b869d0ca21d1466e87490c46134c4a2824d1c9e0cdc7788ea2848f01243a2833713ea31bc3ad8246849b0d7c1ae96590f95091e02483370256091c1268c6f1ec23ffa66ec04904f60b2c63740c181825152304c6090cf12216b7588851bb92ca610e8b4486ef2c541bb8b2887030e04c20414d835e33745b1814d162933760a2814719b9345e00d8d1685ff004417f92689c7312c47a844578992115a3aec0490f22180c3ae4e35862e4b62600cc011fa613ac87f4c019802431a718c06d0191389602491969c3f4d9441a4e158a2a27e2600cc011c29119e302861f08ce18ca70ac26321d937d602490009b6b1cf40644d53859e51e23aec54b30725c043ae4b3396420fac56c4861a0be3b4c83b88611665354611097b92a31352e6ba8d990cc636521bcc48306f1352677282b69a73417415b472d80921e443964d2fa9e257b256dc77528c90126abb8e252932012229fc53f15b534ae23494fe9a0b1884a2b4cfb8fc6466259bc945166d2aee55d807900f629b2662c47f1ef132fe9bf93c482a717dc0a94c839dd218c25f7c03519052ee65f783d3177132f681090410eea40fa641c02f007a3f0a62ac1711a550fd681081b71f8d06ce0d983f498733b0428c850d254930a68838f2d0a2e4ab2430c8611b69303e682896a8dbf17d436f90df125d3006a4c90fe830759444ab81831e652fce1358e948ad33eec2b48fec97cf16b48214be5873e3b3a146d2d325c6003c008828c978717e445d88b3107a241c5e1824297bb04a4b4a4bc38cd25d025c6c78d0b592666240807e8df734bc2d6878d0f0e34c43e742418eea0902094c129237e387a2f3c1171331159619a85f50d5a144c9b188bb116620f44839497120108261048564889f179c227424d849a1bea34ec6510d391126ae384488f4f17dc3d34909844624222c0c58117192eeeae38eb8976f0fcc6fa46c98bde1b22068d5c701a1091e3e3824680c3018473f4bb581ee5eda0d1c1a323dd1a5660a8f5481eb1a5407a4a53839e) (q (ReplayFast.packedGroup 6 0x14060bb84b50072109c2fa85b50b6216bc6ec94e11f2a32ac45388051856344c358417785523d7a041d5ab1ef200e47ce84b52fc901de22e804f0bea1f4400085b50582167c2808077010605dc4cf84d90b6216bc2658de11bb24b3c37d4177809e11742fa87d109b2020c0008837143a132c2a085451a621bec29d817713ba02941fd8a3893bb3d3c1548c7d015216bc78389dd056e31aa4eec5b10b5e1f9c2d28cf514623cd46ae40838b6216bc4ee88370aae09cc2ea85a70b52020c9b88f071aba0ebc7a749dd8b6a156c4cfcf7118560a9c75e40778fa2167c280845d009e17d42da8039096a5f9428d8933133e27742ad80771d3630ac1548c0093bb12d47c385af1b6e11842758e3e933f16d450e85291f2230ac1548f5a926716cc2d78dd680af16d42d9805680ef117428d804f096a1f442cf850109b21504294855b000201dc26a969f0b5e378203bc54503d207cc0fb85af021a134c70487e71b8a2e0403b8ad28a030b04136845d009e17d43e88f7d0fea00e425a97e51f4636cc25a850100720bac2168f97110e267c3f684f91f19167e136845d009e1dd42cf8f648a0311842808f8c8b731184a4e459f8ed21f4426c85a70b3e132c2ae8a390a89167e3b485ad1c96169c3e884d90582013c2d985af0b7220dc6eb88cb0a5a167a41bc4af096a3dc22dcc7d109b21da42d68e4b0c3e58ac2cfcf1509c10b063e895aa84db11743e885150a161464160826d1eea10d474e42c18a2a5ff40258f7884db013c25b845d0ee617d42da859f0b7210d474c8e8704da0b022dcc5b30b5e3dbc2948dd68b3f014475e84b70ee60a9c01b87b30b6a07a40fb85b329323cc4195934928ca20d441b85cd0ba21fb499b85fd089619bc0038053126616e2160ce9b054e30aa027c001009e01447c0404f80023ebc3e88001009e3e3c2cf82c11f49267e29484c91bcd167e000804f1f1e11742fd850f13e228747cc404f8fa20004027846128763922027c001007211742fd87d10b6a16c42d985af05d650d47cc8fa5133e3edc0b384b30a2a221c44587ed11a213e4222859f1c92013c0dc81192a1e3a9a4cfc5b10b5e155c6e047d180021f4423f8fae8fa311d4662846b08fe3e2c22f80390abe221c3f6848308fe13e4721455b8b6216bc2ab8dd8821316bc6e6400188ba27743e88c8708be3b3464885fb0212000401c82eb286a4d9c7c8400188be16d42d98e730a1e50d4bf58001006622d470e87ef08da1114735410988ba27743e88c871d9a3244084899f234a16d42d885af09ae37a46f285150236043473b8e7d0ab62f72084c45d0fa2321c7668c9113ba16d42d885af021219fc3b48c27234a193426b8de918b6155c769410988ba3b3464885fb190e117c17580390fa219fc3b48c271f2e3d5c747896b111e20f40848ec89d1f1f4422e8c871d9a324433f899f0a363a6c7ca93e327aa14f4295955920a23a3c0434ecd88ea321a726cf072fea3dc2648cc911ef1382635f842327c614ac2ac87ce9b6713ac7234c87990e32463e88c909a33046470e4c87990e51dc4ee845d1bea3de42fd97ff13e239da667c5b30b5e50d4bf78dbe990f1f446438c91802627be300867f2306584c4f74c879f2a192c3e89068984f16c42d7816709661454bb94b95afd622ec593c83d02123d3a4f8c4a92fbe227c7ac445788d214a422b47d193e21f4247fc83d11a516567838f711e9e165447f49f18cb627c459384d92e7a28340794b2f87560ea41a387e9199d2c9e32d89f1164e192c3d985b10b5e0bc431b938d0eb238145bd89cf1b3d2c9e32d8df513e31ecc2da81e90b5e135c6f58b6f306a361a430c7b30b6207a40fb87a50b5e556470293a9159d1fd628a851b1d491f2ebee81210fe9165699097f488bb117476f45798072157e2fb8c8689f316d42d9805308c21112233c4a72fc1117622e82631e9252647d9445d93c239321fcc4d701010f2670490cb25110a0e141928680ef01dc3e594a1030d0ed62d78d7a8707194c83890e886ff0464053c0a707060b5c97d8383014e2cc40748b3506ea23c43318ff727464bac26b859506fd0e0e1ba80c9014e045c8cd847f164e0e0c4e589bf259648f4300855e87070dd4064847f0422004c1c1864d0f0632121c1c3750192045c053892b0e861cf439882db2336194c1da82cb13e20d02097cfbb1fca12d47f640a786c243a4388812f05ae03a40538117045a0dd40868a290c4208b476e96af040a067cc2a809d1d6a45c415b4361814e04bc16b80e907924ed49bd800d045a3b740d08205022e004c1ba836100420c349bc829527462914c1c878325ca117c23f8f4713e61c7483885031c96485c1c18db304c64b748bb9195207646221e4c22d022e04bc1ba82d706c20084053937901d20adc310853f033e06848f296e911d2195498392930af228e423a8f472e924f547259217192224c499f412f86ea032423f812e84a754eca308f1a825f004c05382db04a60944097845d045a045c08689cb07f233f42f88375019258ac1e4804d21ce287c89f886127b90f26233812f821a0dd4064822d0a823d1c63e84f903422f72053c375165e029c0748b950c5a4eec2a089d4814f0dd459780e9045a004c08b8b951d9e05e4106820512c2309c32682f1276a45c4b809599079219244f980a7025e3ad2613c3750026) (ReplayFast.packedGroup 6 0x1fb444884f908ce04a47c6405d8ff63d9202cc04304ea013c000845d00b200cc139805d010601dc13680d11f32129402f40d1808e000422e85b10b5e154c4c28295035e3da43bb83310b4223fc61a4077809e0164021803304e609d402e8083008e000422e8fb700ee3e5c2a982951eca1fec198883529ba2244459846101a1017e22e85fb0862222c46880010b6216bc136859d0eee3da202ec04f00b2010c019845d00ba017c14688911166034606897eb04e6000422e85b50b6205441368faf1f4a115c2948f99094a5fd42468dd51e1e18ec3d182af2bb505460008fb71f563e8c03b812988ae3e5a02fc04f00b2010c019827308ba17ec13a8813106a221c217805f01050346000845d1f1a09b47c740838002117476b826d1db5017e19a890100f60a54247815080bb000422e8ea504da3a9a02cc275009e0024000845d0b6216bc7348f811efa1dcc02f8f7100b220d446685a1035e261406b81cd1d2d01660048e6908ba00047c0804f1efa017c7b8877304ea16c42d7805d0b4206bc4c280d71d2e016414a8083121d017622e80011f02010c469883d08b5016622e87ed00023e040278f7d00be3dc402185b50b5e3a5c02c8f6f0992379202cc5b50b66014c22585cf261e0cd475e404384ea004c0278009000211742d885af00ba39a47c08f7d1c6e1dcc02c805f1ee223d44938295035e010c2d08e9711a6020e41e812880bf12acbed40438b6216bc0d781c9039e16844fe88cd112222cc04197eb00863dd202cc05d1c6e013c7be80091cd209d422e85190a163de474b80591ee9017613a804f08ba0b0402e85150a1e1fd4bff8e471f4601669e6981100b60164529405d858209d4009804f0002117402f8fb71c8e01747528ed7007e01dc7cb809b130a07240e7879b1eca1bf43ba833102b233da02ec001009e3edc13a845d007a01dc7cb809b11ea34ec14a8f8d0906017477e8057113620f44808ed680bf000422e805f007a09b472484eb1f5d017e13a82c101a2000422e8edb1da23a1c7138501279a5714466805f1d561fb402b8ec281a3000422e803f04da3a9c7248faf2a7a120c02e80d10892017c7808295061a3e3c61a889900ad0b0622e804f001239f428a8273007e395213ac275022e002468c4275809e002413a82c088b74e9475e42758012117422d82750a2a045c73e427584ea00cc22e807704da3e5c50e8f8d08c213e49a8896a84db17ec136427580661174bff82748a0312c4bf3445b8012000408b8e808583045c734428d88c213e49a887b484eb045c139c45d0bf600240008e811cfa09b625888cf2fcd020e04d80991c99013e00080831f0211741368f4f0eea013c13982a51d79013e22e800101063e04027826d1e9e1dd40d781151d2e0abc75e803b1e1a165409a8f7484e716c42d78c650b4a31aa136c083009e045474b845d0b623af41368835112222cc9b18f75026a3dc4bfa8f07055e09d2136c04f08ba240414a8274839b0a54094c9011d79020e0278083022b07541264083822a013c139826d039a28740418e2108c23a62041c2c1000211742d8851b010604a42308e491c7e5f942b28e2682532874000845d0b623e3c09493631166241c9988f52839b013c08a826d058209cc22e85b1039a0a3471d8e9b08c2146c7c2845b1f225f942b28ec888b716cc2d785291be50a3616085b30b5e129c23380772fca375c450851b0fde388474e84f930110736136827308be13640008ea71c9211847c784d10c3e58ac0e68117000211742d8834f01ae55bc14a8fa526c622ec41e89011db509b6139845f04d909ce139804982220122139c00108ba16cc2d782c1286a09cc0948469143a36dc6df8ccf0a52129c7d2427388ba0b04a1a8273051a04d474e428d8a361ed4041845b110d09ce22e85fb00020a3428d827288b71fb427c8e3e851b38847538e9b09f2129c00142738b5e11fc6de41298002117474c8f871f1e146c04180771f090456027845d0252390c01981151d4209cc14694350f6a3e7444385570fda4e4427c84c91f150a3622f84610d663e2a08ace43006600047d7845d08b6117c2308f8b0c3e5a3c7ce850f00ee3e544d684c9022a0a3222dc45d286a5a3c7ce42c1806600f4710428d893a116a094c04f022204a422f807e84e7000422e8faf1d423e5401e851b00ed09b6088807e8253013c22e81290a1e146c7ce968f1d4104a60008faf009e11740948ea1007a50d403b8f9d02bb04d47ca4129822201040ea8f05025205747688295061a5372027c009009e39a2041c5b10b5e155c6fb407788ce227cb25404f801200047408e55010639cc03b8e6f0c7a129c233889111de013a041c03f00120004740845d0a1e5f94bf58bc30662399203bc0091cca16c42d785570baa09cc72d86c31cbe0ebc6ae404f80120004740845d11463992004c0770012013c25a810880130b040418f7100ee013c22e8ebd04da12dc7be828d1eea155c00496f71e31002622e8ebd009e01dc0418f7104da0a347ba84b71efa175478380091e9d0a3601b97eb17860cc47a7426d84da2e547ba426d8ab63df4bf38b2711a5020e03b804f095e042203bc7d108ba09b403b80832ffe604c0258f7c810701dc02787d108ba020c280828c8b3f32ac453883d0bea0a9c44a428d8b6a3de4025828d1da23a847ca8e1f1d09)))) (q (q (ReplayFast.packedGroup 6 0x12a425a8f990f22392c2d6849701ee123407dc4d71a4903de009860701ee3d2c22988ca81ef1e44303801313461aec2ac879d13e502ee00080bb092e017c2da85af1b9228d407b87a301f65134aac81ef00e6063a0f7c6bb0f3a1bbc043418f840e16d42d78dc900021aec26a95711ebd03ee2d7849700be03dc3d18d4d1b9a04e400086cb0f5a07bc0f487a51bc212dc00080bb0d7603dc2d78a350b6a37249ea849700be51c43e180fb09aa25d428040fb800202ec35d93d50b6a16bc6e48a35092e068407b805f08a6180c2b740f78b5e28d42da8dc9000202ec35d93d5092e15640c785ad01ee287c0fa8531174503de07d80f709a614048a5843283eb000405d86bb27aa16d42d78dc9146a125c0c785ad1bc215cc02f8139143e14c40be8c8909aa4b146938ca10f3a60741598ddd1a9a1bb40fa89372db2314a280c20d01f603dc268914b2f461bd20c7c0bb092e15642d78a350b6a372400086bb27aa017c09c87910f1a55640c787cf0e1e1c6c1598d26831f1e740c780868177125c02f8139039a00042da85af126637246e685010a161e443c38571040e02ec695968509a902ee10285af0b6a372429a844d017636da285c13900be125c2d78dcd0a0228d42da8dc9126607340008e3d0b5a1ae43b088cb1a56114c226851f1b6e181c05d4501a91a16bc6a680010d961eb40f781e90f4a39c42b58de1096f12dc5f14497871216c42d785b51bd2017c26b80971bb10e262d885af1bee00dc13acdc10852376205dc0bb1da1034601b81cd095212cc7cb4097806e073400084a9096a12cc7cc84711f2d017e02f8097058216d42d78dc900be025c160893304ea00042d885af0996132406883892aea31f46994389926604e400086cb0f6207a40f987a50b5e349c63e9507264e15844e083751bbe4bfc5b340d18996017c04b82c10272000406895750ac227cc159c5af1bbe000436581e90f4a0e22068c4c900be025c16089330272000436581e90f4a16bc06882b30a761c3c6ef838987122d9a159c05f012e0b0409c893305660004102816112e9034602f809705820342159c0010d9616c40f487a50b5e14cc6f685350f8208142b68e0707122dea04bc0010c9612ac303805f05661aec9ea95750ac2158c0098e570996025cb099701001e03a439c42b38002192c255805f0566125c256c3f913bd12ae303878b0cf1125e01b800100be0acc265848d0c96181c03b87850026395a246c5b30b5e12b46df42b38c96181c4fd867880bf14040008037039a16c42d985af00be0acc6eb8e01096a125c25542b380be140426484cb091a00045d68139006e073436581e90f4a16bc1598ded0f723c447d784b516ce349c1c48dde80bf1404265848d0272152c02f850a8a97000436585b103d21e942d78dd916ce349c2ae83891382377a285c0010a0213245d68275006e073425a8f8f1f4a3c9c09288b50fde13e402b8e491daa3c02280c001175a073401b85b50b5e379c28084d91b9212d423f8001056637b435b8f031f5d14060008d2b006e07342da85af1b9212d41468fae896f0f7c415448d80022eb42468de72626287463e448d80022eb401b84c918fa1234256c5b30b5e375c2148df2891b00045d684c918fa16cc2d7848d1b7d12ae2a58fae891b00045d684c918fa00dc0e685b10b6616bc26b8dd71c022b3423884b501662ff42d2847b92ea3eba219c9c10de90b0601b81cd096a12cc7db427580023ee419d86bd258a215c00782750e220b0437c875b0fce3e9c39d84cb093d0b06301800084eb0cec35e94ec84e7001cbf140bb9f2a02ec7d741f79f1e02ec7c2405d81662b3a01bc03704e6000422f8432806f09cc22f81cd000211ec7be860305e63bb402e8f71095a0b0445388a1100a1fbc02b8f6f0c3e18bc75e86ff006e123202ecf7d0002117c3d981e903ee1e940098f4f037a01747c084b704e90176301864b00ba566439b8619094b1e14500448f8c425cea13ac779055209d446988d1100a23cc05e8d030cdd123678394511e9d11ee000847b1f02181c3c891710a965c043248f790f222704378447b84e611ec22f84d888f709cc0e6847b1ee220dc05d8ebc88f7117c00084cb1ef215144e08787223102ee2da8cab112223bc45388050f6607a40fb87a50bf20a9c05d8d03268d09ce139847f08b911c63c88d2488bb10c47bc427388ba16bc21882731d2e07345ec81b71e9d117621880010b6216bc22e8dc10b4a25d47bc445d84e657e42da85b103ee1e942d78dc11b76068478a8b5b157e252c6b5445bafbe4c34358443188ea10c222bcea1036e3d7a218c43300010b0625697de851b181c2a842758b6216bc0de87790b4509ce139827513c238da13ac27300023af4131825f1e62532c7764273a8560002136c61f08d611ec00041cd9cee0546000812988fe53fa092c6b5024a13da068c5b10b5e3762041d69716cd01de00086072b31017e396800080bb192c23882f080b311fc30189750e7a1e1c3c68a010c5d013e17880438c9227ca000c051000100262da85b32fad0006004800108ba013c13a804300b201747348f811efa14642858f791d2e3dd475e805f106a4e9202fc7ed1122017c7b884ab2fc1017e09680470aa6261422b868f1ede015c776405d80b2010c027800108ba145428797ff1f6e3e8c76b805d106a) (ReplayFast.packedGroup 6 0x3bc451e820d048e027c32c40778e7e01dc0748db480ef03a408782e280030004202405d80024bf202bc00111c9012629c86eb0081010e4f98e248083306c57a8c53187a0e34a2f403789a2085a004d1071852145c88d40078fc259acb61400587920a0a001c6031432147a000c26d000205447c540018002001435d80070006004c3c180090bbe18749da84ab0f0a1f3a004c7830c065014021851e8007000c0044007800605440038fae801305447d740078006001c05480010082002482391830cf619fc01b886101ad00de0a880010b6a16c42d784d71bd22dbca3881a88013054421e8007000216d42d78081019a032c06283f90026379c5b7904d0e2e06a2002c003000a3e9401b80090083001c00084ad1e2d00de69b8006800705440028f9d00060464003848309b604640008483006e3914ae14037890604649918013000e0104000860302a210f499e904d114a03a43878e16800701240a88e43006e000c2fb84f90fda221c48884b102a200147ce8151000e05747d5404982a2117201bc15108623de40a884611c85000e2da85b30bee129c233800311221114443963a8013001c08b80a91f4a34dc14488611a49001600380012b72001400480771d2d002600480051ef25f7445a87ef006e0014662403780ae3bb4000860300b900260028f79000e01dc01b81210a1a3df47a780830092002471b889b112e00bc41e88b709ee172475e824300023d3c0098295054a191c7c04083865e3af2004c007000201240048e3680ef00147bc800700ee049445a87ef00ae3bb404b80831c6d025e00080098b6a16cc02980090896117c306945280ef04e478c812b000e000401b804702c60ceca158f18806f001c00095b91d2d001600380050a2214240a88ea1022a3eaa002c005110e1fb401b4005800216c42d980772fba049427884ef000a1724355842f08be118404b89e11c4238bc19d8cba812f001c0008ea11c863c8c023931f067611242914077916a1fbc01bc4f900ae00dc00080770e7a12142a240838222571203bc05709f238b4000860300bf11fc02ec73d27ed00de0038e432b163bda003c05d00be16c42d78037000e09d202ec5b10b5e017c6fb40078b6216bc003805f17fe16d46f481cd09ae01746ec405f80ee001c0e680010f6216d40f481f30f4a16cc2d7809701a228d46eb8dc900be135c0588ac51bba314c04186bb0aae156408485ad171a03dc29e852b16ce377c3e796970f3a40ac67040f78b5e16cc6eb85b51b9211346448ca116ce16bc2da8dc90b66375c21d892d1a4d020e2d985af1bae16d46e4844d00021b2c3d28c7d1a4e2d9c07b8ded010503de2d785b31bae16d46e4844d16ce31f469380010d961e9429e80839b9a5ad46ef405f8002020c695809700be115c0e6408381ee16d42d780d11b9228d403b800700021ec40f481f30f4a37342d680fb0ffa1384b9b8ddf0106338207dc5af0b6a275c6e440f78b5e03442da8dc90b66375c03b80010aae157426584c901ee16bc6ef85b31bae31f469380010d9607a438283b481ef27046f640d1839a025c01b84b500ee017c06880f71d4e06dc7b440f7851a0002068c1cd006e12a402f8e9b036e3d5a05dc7910b59025e00380370b6a16bc5f18beb012e2a1c26b8176812f073401b85af000e2f8c25a85b517d626042d98bfd00ee017c01c8427082e000407f80ad09c2025c238844d0aae3a9c7d28f8f30321f2c02984831c9101de2d78077052a03446e685af000e2f8c05d805f006e109c74940d1800203444ef82c080ef001c01b85af00ee03dc26b80fb17c605de5ec842917e903ee03b80f709ae017c0e685af017603ec5b38db702ee06e408c807b1c4105de05d8f6481f700dc0e684b31ec903de003805f006e07342da85af17d637245b798050966051c752407781ee001c0e685af09c203ec04082c100ee2f8a07dca8f18a503de00381cd006e16bc25a8be3017603dc0dc8f6481ef017c60040bb80be07340db81bd1d4901de02f81cd1d4e06e47db400780be077c03b8001000e1e4407d8001000e017c3c8977f09c1001e03b81af039a00dc01c80010b5e001c1c485a5017637346db80f7031e076469584c91f2a05dc22d41d980be073401b8e990a223e1c2ab81f71d85063e00383890b4a00dc2d780bb1b6e11840c789e11c85063e4ba800081ef11ec00040bb806e073400084b508f5001e03b805f006e109c0e680010b6216cc2d784d7000e38046ec84b5012e3a9c2658e591e1e169c67a87870f1a37dc6ae87cf1ed2606429583af2fe1001e03b84d708be15cc0d780010d961ecc3d685b30b5e169400380971bae37746f0844d25a2073401b80390b6a16cc2fb855f0cca0bac4438f4504e63e12003c5a500ee117c2b981af00be073401b80390b6a16cc2d784c90aae02ec2fb84b50abe54ec44382950fda3d1400384451d3210ac7c340bb80be00dc21380010d961ecc3d687a50b5e3a9cc0c8df9083237f203bc05f006e109c0e685b50b6216bc6f480bb1b9212d407b85570b4a379403b98191d4d03de2da85af0b6237a40d0805f03b2137a05dc5af0b6a00dc0e680011b9212a425a80d11f321cb47ca405f806e073400085b50b5e017c05d84a9096a03447cc891b0f223c742d68d071eae03dc6aa864d075e3c2207bc05f0176034400081cd006e)) (q (ReplayFast.packedGroup 6 0x4f1c923938f03420e0c23a846b19625e8c56185071cd9035ec1c801598ee03a4b6a83f90176196c0888475002a002419483490b2e33c467989bd19d10056009867501ae24a400a82148223020407486750cee0fe405d8f630222004c04388933076292c72e944d277a08548e683bc822303a422f879707f227ec12688c881af12ac25240bb81ae02ec06b85ad026e0444009878f0f122804494867723861d1c10a413798ee04463df92092349035e8d2811901ae032408891a501ae03a49da965722e20b5c066822d09ae193432d810d0eba107ca908e2319fa5dfc2b981cb143e3b7409b8eb5238e450c4b0904920ca1c649ac8cca826f0c6c8a5411181d260e206bd1a509ae1efc01280e91ec6182406b86e7165d035e07486090c9245c416b9845004a3d8c11680cd28360dd42b9865b0e5e035c1cf868303ae3ad40d08921115a41249ac8cc302ae31e206bc0cd045a2a2203fc2632459017e1a384dd026e5bdc36385030f46541c185402b80560144877402b84ae00ac87d90f700b311fc6fa402b80be411408b84e100be411412b90ed218a0a9401584a721e6026c1fd89db00b201fca128fd108be11ac12594dd21e2221c19480530fda180c4f98c82805701fc7e8825700be411408b90c521da0a9412f90d10056394c870863f1576117ca4e88b107ca13f4556407f84ae017c8228111090601fa02fc05f13c23f4202fc0d721e6017c23090f1143a43da02fc4b5084e431403680a904da017a06bc4b5218a43b415480130bee023431e827301ae52747a283f11161035e12b845f01ae43da139d0c513f20ca456d425784ea0a2414190f104ae41141398275218a28fc0ef8ad504be28348689803056d0a0e13a8257208a09cc14190f921de12cc14490ef218a1184a4e825f21a20bcc3018328850709d4862860505e611dca204273a18a0a9c13990fa84eb095c82290f9147e077c0f484b308ea43ba136d0c5208a0a9c32d89b721de157ca4e801304be223c19490d1107a180c9f290ed056e3acc14142579a6e095c13690ef1a6e117c87c827521f612c4862805f08be0a5425882af218a43b4870803f108d09d613a8d3708fe0a2e15a80c8851350ec7e84283854e17e4016825f0fee38d486889f921c618848f4405f9fa243b415292e104be27e4868860300be032213ac4eb21ed09ce14c864d21c1095e24090f6849717dc216842f00b3092c4fc805121de12d425384b1208a43cc87c813500b2492a125c6cb04ae092a136cf3921ed095ead5847321ed092e8778fd71bfe12d42539045026a43ca003c1470b1a001a123c039006600fc7dd423582e259c20fbc0e906fe0b8a0fac0410f3507ce2c58b6283df07c4a7341e9978a2b848c28be283c3577c1f793ab2a71076e13d82e283a3440458841bd8a3249520dcc50327764cca0d4c081056d05b632d86a281b73a8c0b240c58c36031408b816d0d3a418406d87c30f760464b9d8637260e025c06487f906ea3134848948b00f632f20b6d77d01b7031408b861b0f861eec34287c702320a540d4973b0c6e44e404b84cb099e5a7c3a58375105a21cc06d8ea92c9a45f494a8775182205b206dc82d01b5031626c977d099e1a6c34991390189036e75481b91af637744e78b66818b186cb9d829529320afc08b810d02361f1c062969f1a9206f406d82571a0a0d9c3d0809c81b704640e8830d01b6479c7f881d991e20d8403940db90e6412c8aa919f1822036a0e8d3dd10e644a4825915524863c9401f919f02db0cc406dc16d1b0103161259499057e186c3dd87c701b64aa40e88545018a180472740c5adaa0afca4c811b01b64aa40e883490a82056c125810d02325a7c0ec8217018a21520ecd6d5022e15043e192470a5a08d471e41d1adaa41941949143126e282ca4086c481b75b54a4c82bf022e186c3e182d701d25cec89c80db1d5207445ce906483a30d24ab989310b5a38f42a08e4b0a5a2b420dec4d90996045c086811b037907362968540837b0afc30d87c32e76084489c969f1262392c5ee8e3c83735c8ca308d7c83530b5c7194199962a2bbc3338b1c831f1354644912a82ef0bf41a341639f963eec1528fc082bb433428d919082a31f3c45c8eb0824b1f4c3934121a4be454a084c0312e5503ee067804c81ef011c095868f2e25035e39e82bf2b06575c20640d18dd21b8c3838fa681971f7403a839d23f5031679784d881634ce44f1409f867227b204bc603140218ca041c0191461010e07482e2808301043c286eb0fce010c02086e901d2584a03bc2b9051e1c1a024c2cb2d81010639e804119ea1d6c02482af01324cf4505872f01910126020937119ea1d6c0098049258a3e9c3fe869c809301040cf96110fce1bac37194cd00261ba4074807680831cfc07480490082032203bc2df061d010604180490e7e1f9c3758077008242240ef80e90ae64dcc831876d1e9a0e0c23b924b18425d5a041c0490e7e046407480c880931f9c37586e90dc601dc02081df0f0e03a4009941303c1010604180e900ee1f9c9b980130dd21bac49b828b20fa010437589370fce50ac75889310091010603b86e90026020c07486eb126e0a2c83e873f0fce4dcc37185730f0e100475887cf0ffa1c1c02081db0331020e0748fb90fce4dcc00986e90dd61f043e3870f0e1a534438881cb03a2) (q (ReplayFast.packedGroup 6 0x7a45b38b630b1a117c3cb8af507b64ff45a241d1810e0742151c11918710a660a6802a837b26740de416382c615a415382a320490a5eb1c93d7163a0e3c5c1428d84d62632145c2b703525012144ce59056d0a0e2cc85871b9509d65cf929f253509ce0398bfa84db61041c0837684b742f414c91f88497194432a89f4848f0d8c10b4123824607f613d82b6834b57f44e381a483d7091c6088fe5005a416a0ecca37188907460a68c0083971c4417a879f05ae34120cbcb67072e35ea011c0230fce1bac3e0861d121504d6388880081b702fc3268c20817f424c06d405d8b260172053d21d1831018eab885e103b255bc0318cfe80cb3fc413181cb04c63fc41ba85f30c42409c195819700ca4e54522973b017e02043e280a7207902febac862280cb40940cb90272036019422f81eb29ba44ec28a850f096a129c811901f1f8204d480e4065a04a4c1c108863700ca3f7415384951f81019638e9025204e01941a0812b03a2407c05f90230a2a38e20e8c03f1ddd02fe61a8835112221bc282901d0a8e129c05f88e71f8212547fe40658e3a409481381d10a2a143c811901f204221bcab88065031e13620e8cc351076223401f8b571c7224bc35690231f821f9480f4197a04e406c01f8c010a36074481281970c6e4c1c38e81eb2c7a2d5c71c84b5094e1ab48118fc1203a0d6480f41eb852a272c7ee41d18c424e5430086330e3a117c5239417052a1da438a80c8832f117c0cb8a46839718845929020832f0a542f241819fe246ac805415f83fa0834923815e824f57a460041018a8a00c206dd08320de0a5c82b40bb99d6286c68040b9810e57a4015406d80da11fc05d406d8f1e1e242be4065818a138202ec1eb03025722029c327064a27e2018c03113c2404a018c06d27c2014c8ad806d0fe6117c02e92531c620a5415791e30c7e014491b89d50062019405c93e4806348dc915915b0062014c03691b726760c3418b832f0ef2480401596b924a102e602984a709624914928809b13b626b41fd802b13e6291c92a405d80a601b4145405380da38c4029805d01b6020202ec7f305e601b44ea405380a2494c8ad806d246e5a644ea825f002602e48db908b005a01b405c855f11124cdc4478805110e1fb497b862122b617e409382330fe63cf4179863108d648fc0298101032e111c2e686130c1e22c433687d500ba1dac9154197861a188426088532c12478c1698bb1103104064488417005a18f40468e510f4e0d3465586b109261fac080868b25ce0fc409f81970b0e540448141bd808a51da093c06d236502e6028845f202602e491b40db8fe601947f440b98fe61184578923e80cb0464809845f01fe005426b847524a648dc019811721165a642af888f100a032414a8ee71ca24cd48f14003839601940b480b9037a000c58b8cf319b251e415c8c41199a354454d40038172000c093820d03fa07440be8541247a036c2ec82f283a301948e941bd8006049c0328673068a0d9c8e940b98006049c03286730c42096c1b383430c42019412d817528f20ae4001824b0ce6049c01581cb02d208ec0de826d028e074405c8ba084db310413641d1a8be340463d82d7153906f60158b1703a215cc0de84791bfd09b66788b1719e62a6c3f08bf6800701948e980651aa6180c001873727c9000e001823b02ea092c0938065017333bc844400386d21f3c310823b000608141b3824b0172180c2f581270ce64f9439e833f024648aa125c24b0ce6095e4f080c88497092c520806528f20b3c52b424b89d618840ec8673024e00ac0e5806508fe514ca3c825b0c6e48f410882b902fa05d41b3871d291e0d14729824b22aa490c12b8c5f14c9095e21084cd2005092e60c8b130842429c03a8117152d049e3398ed5024e03244ec806528f20b3c310825b02fa3b5433981270192095c0ec836706960ae472981cb0e3a188c52089bf08fe17649ea86e1086a429c12583411831095e39e8542824f188403294791ca6049c10681fd04760b5c3ca82b719de3ba2125d15524863c7c825891723be475c42f91e083b311bcb1541d78d823f820e5c30d00ca51e416781570c42096c1b386732285055e310823b176227aa01ec03f1ac100ee01e803b2c4504de5d48111810e3002087c7df0fb2384a03ec10f00f9035e1b18c8480bf0cbc19889f8802b0054904404580be011400a899b0c9219fcba3807fa7a60eaa02fc0451e16005432684652e8e180405d8c8505b60ae423e8f6325c62424006805f0c4e19f2022c015008a0322027c32b0621005623a808100fe31dc00a917102320fe405d804f045a03349f78d29278e4e3c0d093e301ae0dfc73640d781ae23240ec40d7996246bc438404f8102035c03f8c77002a4ed48b8811901761f1408d810d0222274c0278711171e5abc19d82f5242e057c006937b2536172ca7a404f822202041fc80150f8a6114086811b056a035c03f8c77276a595c8b8864d0176196c0af800f1cba04dc0ab804f2135055e361840f0c0e0cec3af4137993e4bac658411187f200543e2984501ae01fc63b804f069101fe05d8015010245c463b80d70222595c32681190cb611d423582f10f0619244f9811b021a01fc75a8b371d2a103c2bf8c71250101fe34b914302462eac811807f22d5044604083f9045a03349f78d29294e) (ReplayFast.packedGroup 6 0x1f8c5648b7319e20e34099887b109a099c0228df30a7a05ec135827b18ba0f840e386710fce1004a9d80b5055905ee13380451be614f45b981c7302e19c4226820502f62e2c1e541c7832a364c3f18ac91bca03944a5404596e634b40b781951b261f8c5648cf1071a04cc43f88f710f623b4426887d10c6540c0228bf500ea071a022c2e519e24dc46fe804505ce37dcb0082ab20690b9e49f8400855709ac62e8ed90cca0c7c15542679b7a06546c987e31592089c1738a49160e37940ed824504ce2dca20cc2750b5a19fc85e4417ae0e10021fbc5911f5907063eb858f1f5106565ba894f1b29050e3a787d9044606541f5858705d2280c20b814303810eee34689ce823f047c55782779b2a31043468b491b2604fe1129722823f100407f84e11b26137c20c845f08d61da46ca87e101fe284c50882e305c20a5407482b919122f2424385910f0202cca1796cb0f561a1c96a88d711b22374330806f00e2219c9c188a9101a12ec850842f03da037c443888f264a558497b87eb10ea09dc09f811f07760fda20ccd931b2a352c60e96ca85bb0adc16e441785d252cc2a48e8a881b10348864411806e021a206c0151f421efa204c9a10eb62e22203c0091881101658e8385196d076e0ed918e88032ddc6ba43f9957a01ec03c8a70853b476c14e90808103005404043f1a2ca2b721f1c0cf018e1dc215fc593057d050e0a1934b12990f6eab2887f11ee0f5e33386a283771c2c2f785d90bc219ac74f8f2903765cf21e4c00d002e094440043c7802a46921e1c98f2bb6260a1decfcd0a363fba1dcc01528ed0ed684d830487670c345864045882233c2012d2130a8500560228015004a1efa1d8c62b1761005623f8014875f2d445e8814519a50e3e261806d004d0a2e31082e105c60b1c1454389901a512a189c31315f50cb6790944a8627319c8c28c4680a7014c1894275a3aa09d41964005995e3b1400243838732271420a87af0e410dde441821285d351ccb20946c851b078c0f88946846b07c40f142038b021ea411a410b8d1a214447b93b1051a1a8206ac9cb20f9030e94982e8813742741bb4099963e5c0c58f8d651b6100de08b80990136004c0e481cf008e035439980c3209a176c23580370405030e06a80c309c2026c39f804725f2481c3a281d5285a072409c837508be46940da83c7021605641cf83891ad20e0c2dd43898026075490b840f0d7e276c49d43839ad2315446291ec821704e4a64840f19e648cc67689a9162d035604c81cf0392004c02383ab21b6056410b823105c1030e04c8047052a035204cc1cf012a19cc0618099018e137c8c782da813726cc00980470216176c297809b0706322426c838902150e0e1c182da871314f4553410b870607240858bba87070e0c06684e08707011c97c853d0756056434783b28703374481643779f9251f48214369804a0ada14dc60b210648bc91189e923b9096e714825b05360a9c83d4361845608a455b435987c60f8456a4325872e28ea16cc3f105b10c6e0bd846285bf1edc1924267872e099a104c2050635014e029840681471cec0514207840e0822098c713089d043e09882de82131f8c087404588e6011201fc03f02110bfe00f82fe86ab1764364420f841e0b8a1a6d79d0ffd05fe0bf87ce8687081c1d8432b809e468a0e3c38d038d0c9e2538408864b1f0c1aa431b833a4972188c375238d0c3e568961085fb1cec25042eb9c1631ba16fc5311f625e92169d3a1105d0afe4c5951503da25ec46c429182fa2cb2141c2cb05221d5c3e741f394ca5f320dec1e90506376c6e9409381262db45b38b45037a07a4a7989f6837b024c5b68b4503e60fa457a81bd07a62cec13d8b0505be3aa45b38b690533430c9d341f385be0afc5a241bd96ce024c5b681f305a60a647548b4516ce024c5b68b6914da0b7c9f3931126b20f941f4868d162a2bd458281bd11e10b7e0498b6d03e62d9a14cc09316da2d9c0f9829905a72d145b3837f26b10a660498b6d168a2d9c14c83e507a61de458a8b3b26b2067c1e182f511e10a66536809316da2d1414c8b668583033c66f81cf1e250a660f993e683a30fcc10f85930cca3b043d58844837b024c5b683d307d62cec0f4819f05ea4ac2049c09315ea2d145b48b6316ce5f04a0681f703d105b62898524829b07440f44093829a1b2c0498b6b168a3aa4bc7414d829a024cb8f8b450f3615cc9ac8b66829b2d145b480932e3e03a40f48cfb10fe23dc0b64093829a4f7404980e9037a0a62049c14d27ba024c074829983d2021c14c40938e7e05349ee8b1516d21f9c14a8b450fc63bd43cd89410eb615cc5b28b3b079a3bac440887910fe21dc43388f72a3a51fc90780931c561914453884b26de09da0a6c14d1df21d6cbc28573168a03a403982bfa7fa2d9a0a6c6eb16d205343f38b4512be196c07486770cea06f40f489c90c6a0bcc51c8b290e9a1d6c59d807307722de4417826b16c21a348c78b04837b06f401242b38fb64dba0a6c14d056a0acc59d414d857e07a43758b15010e053460083e316890afe1598b3b056a07a43ad8b6708be17049c687970ae62bd44a88b44856b1d6c02095210c9a3bd2159c2b3008207dc5b387e716c62d1486c8b650aea4d62159cb6916ce1f840f4819305661bac58a814d16c60f5ca0042b38b82))))) (q (q (q (ReplayFast.packedGroup 6 0x3c60498ea90312207c43e88851af625746be40db8272045450f85450a8205a429780f10b4e07dc02087e701d2073406d840d2d3e343436d93c501e50736189909112ba0762078ca1f0a8214bc0e685451196132c2ae8a38802f0b8c08b822705c6526416d82b9051e03c426b801713de08b426484d72b5e0a3c2a08545188214bc2948455143e27fc8a5856b12624f74736884f00820f3a00bc2e3045a0b6c07889d305720a3c0078017213e084a113c46909b1084e1188855042d082eba5808681070d740418d0e83bf0c4c60583e71b5d069e5cd8e9503465e2c0d341c78b360b4a0ded39d0cc6518462541ab979e0514668418f821e38f20bdc45f24921acc8254157a10a32c4325817b02ae32c4842860126ce0bcc1584157a10a00540ab82d72731055e8428015031e0b6c0ab860105e626e4259915d202a097c8d8418f82324214658864b010a05ee040906882af4034040848f235904d69df93de826700fc12140efa266507a069c38d06f62eba061ce1b20ad0016094809f13c200143019006809b2d5457981d115b900164f08005009a4bec0c74097ad92051c0a58ba68117045cb28404d800a1cac04f804d0c565abc39b96a30d7a25cc34889431a920b6a026c09f0e565a8c09480050e6e180ca1d96bb05e618cc04b9307042203244b083710c3e05e40ba808b01861bac17a833b0ece0b84354804d026a2ed426c40c3813e180c179863312c21cdc04b82fb0eb6616a045c72b013e180c179837102ea05e44b081292876032439b80972d46001404582fb077e0b841dc817a811710dc04f81292876032439b8097000a285c97882e1001e0ee4a5f8d48800b1cac04f81290c0603bc045800528760bcc0648c3912c20dc410682d5041e09f413d88011f7256ac0264005826650b4301809f01de0014045c077059e1162002c0ef0266027c094872b079254dc06482950e6e180c15c828f0c56030c069845f13e61d8c45c83b1061a0f8c2d5800500e606f4045413381de278409940d3a76e034a099c09f0252032409980810d7a250c15b4133813e04a406480810e560db416786dd056d03be15c828f01de055c3b189f305a20b3c09986530129055e4f080ef0252027c15187370192063c16786dd23a6286400c830b02ae06a4391833e831f04a4470809482670ae414786e5231a250c52140ef813e04a4a1d8c3909c1025604f809481871b8c03b866a813f266422f801302661cfc20681290c06063c08c809f27ca18c430e861f09ae06ac14a83ab061a0cf41d480c301de05d435482b7260611d4416804d10b609ca0d5c18f13321cfc301969d09ae4a4c10a93e5013e004c2068129075232140618205035632fc23a81ad905a263c62741ab990a082caed418f93da0cf419c899900261cfc30193e50c625a7430e89e107520b8417180c3041a083c16a827d0bfe11d4026417b8d520ada099c9ed0e7e180c318833d067204cc77990d28267004c68880c3075104b6345938128dd00ee01d90c881a7020494b4095812a11fc0184095a9fe00c2008d217081e04b4004400d8c025a7c31080e900c2004404a8349001a0b5c16390eb056e261481c400d812a00440749479001a5d2a04ac0110c0204cc2eb80e92c0a0d1c33980d305ae0b1c15b8047045e3b2a008c6010266175c04a801101a751e400b82931a9102562ec81330c021884030879b012a0c2475a80191ca657fc15b40958c02009c0748d0505ae0b1c87582b708be034c1a791d280230b5c074822f0ce6180416382b70266188403080e90022025410b969f035a1d6403f40d38bb2175c11d836f000621744b990e880231804008801f003251e472982d701a60ada099c6210eb618042eb87f90c6e1e6cb4f80e908d604cc14582d7023606ac29f41338c02175c08b849509be34e40c7409196922cf41e88ae4808b024402180451ab2364c5648dfd075a22044078b73038e04cc6c98ac9008a35646fe83ad10f2219c3a891ed0122089c0ca955705ca077c0bd86cb068e00dc1a0417b82f652220efc0451ab237f48f68d9315920eb443c88672aae0b94099887d103e02440ca81df0272084c5b992470dee34b4796816f19f1084e6ac83ad10f623b42b9841683bf364c56483ad10f2219caab82e510f623b43a8819503be15ccaa493c282672dcc0998d931592065409c8324826733c46c98ac9008a35646fe91ed032a0eb443c88671102203c3a88c0102660c84aab81c783da539a099c17b0ef902460ca8ac91b262fd40488cf116e60514192409197ea01146ac8d93032a2b2410980911bfa2204414897f080102466c98195008a35645648bf504262204414819328161f9c37584012ac215cc4b78090808b364c0ca8267008a04cc5fa81c71bfa1d6c77c808118ba0f6c20041c797ea2b246c981951d5e1002099c04516e62b246c98195056a37f40e383e918ba153420086630fc621f443c887f10c64e2447b8133130e54fc350895b160e37943d782e505ea463c696824506b5071e5b98045056a37f45648d93044e0654a33887b10fe23b447b81c7080224fc4c386631bee2c1cb0087652d4e19fc796922e838f2b2415a8dfd081a278403a902502f7198c200413384d609ec9d88b06808b0b845b98d93008a04cc0b8819518f62b22099cb7304ce37cc0e380b58a7a10ea022c1951b26) (ReplayFast.packedGroup 6 0xb0c0b480390c8a12a42058cb8811b361c64b80eb022e1f54028808d013a48ec847812d095235ea04ec6631af502366c3868b0faa0e7c312938911f21a9a044c02105ae022402a8b810a9a21fc47b82ef1951022602a80032daa022429b839715ce024c1f581c68113015400196d50042198c049839712ee0b5c650406380aa000c03187d5004202245e78da90c6e135c6c38d7b0d161314331859b1b3e37c447c88fb271223b473a8d3f12e2580431240898006015401090b12daa0074b6a90b12e321a3404482d7194d0226858986480c742c46038dab1c22619467d40559b4e000cb6a80031806383c5be83972c8621ec476887910ce220443b882910fa207c010829501fe050c70280631b8618dc03d91f71c06015469a8971073e4c9c8dd8d5e80c7008414a80ff16fa000c6018e0f2c86220443b887b11da20a40a18e0510f24e2426b8deb1bba018c6af96011d2a53dc65240638b36590c43d88ed110220a41f594bd06ae12bc16b81d88043000c01080630626383c6018b7d07e608646d387d90826220443d8829109a022426b8deb2a763774a74859b176e5a34702826b1d2a357a044c06306260084707800318060fcc5be82191b4e1f64209887d103e0e5c08c8dc300f618dc02a8d35073e402a031c0210006018c5cb96d5023219fca9d8089169e482c6b5807b022e3f2a044c7e32772104a031c0210006135ca9d81172daa2e5c044808d032e018c0f4408d972e0234a9d809d2416106204ec2d312d2166c5f5408d9b5637bc4b48de08113311457c8c5b072e5e42031cd7b13763722010c0210112000cb6a805903a20fcca8a859300c623644a88d41109a3c6c6be9535176e2fcc6d04059adaa01645e8866503d25c544b6405987d201649fe4021800600840468aed230a2f52010c0211b5d023600196d5011209bc2e288dd11c623dc44195651e361a8a044c00315aa02246258aff072e4d642c88c588113000c56a951511c6220ca398c3d15aa545446e88f70626019e33186a280c7079ca8a88d92706164ca2782a110d90086189802107d24ff42c980598b1e07a2010cc0b03be2a8c6f14017832a3e6c62040038042000c08b801704ce04641bf805100b2094c5bf92b680b304642f240178232032400a8545002e0f72012c745049639fa001c0210006045c16d82b9188208b494e96110342428c844922100a25dfc012809f02c9009614780251631000e001840d004208b40288037067a0b6c15c8c41293201643cd93c7252226d202cc0592932008416d815b002605640768139081a0dfc50f816900c6178c14380f507860732031c15b002605640768a1f02d252640108119006e0b6c15c8c41067a04e4206837f045a01441d481cd01e61b6c16f82cb0c450166a4c802105b60ae4620815b002605640768139081a0dfc116805113961b6c02c8a1f02d2073202cc33d02b600dc0ee8b91081e068412882551d8e503c1d4400380b2008401b82db05723104028840d067a3a0c19b837f045a06bc18680ff293220b43278cbf25861b6c0ee830f0006463c24f849b0112155c1004059881a008411680512932045ca0d810d05b620b404f949900a20ae4203837f045a04649e2864f2586085c001918f0936155c3a08c40805b2cd41e98d0a804300840748eac8043008408c810d019a0a540d7805101fe0dfc033809d210600b40ab803102be287a016d223000a48c405e8805111e059c916802d00b200c2016d2312446402c016922f0bea018c21692271e4a28749154063a45e48c42fa9223011a0c9c3aa8f450f7a467c30580632455027603393070c6e03141bf800500420434066822d05ae01440f2836913ea360c16f912d023d019e01080cd052a0c34028845f002a11fc0338f6b17f5019e26b801506fe03a40028021019a06bc0289303271e0da414d95bd1a51008602880cd02320014010863701e20274087822d05ae067c29f80e9260e4f1c178810d13fe08441bf8067023d043e1b4841f2a41019e0098295061a0a048a58dcf00ce4f5493b973112f228cc1c085bd096a16e204ec0f100424c1c0748637000a031406682d7052a06bc186805101fe027492382f1034e23a41498e8301122794087818f083e0dd4100811f823e06546208af712ed069e0748021260e033417882b6813b4c1c08c8051019a439c11682d7061e0274104973b1a9103c60109307042203a431b80c5021a0334116815f14720c3c4ff86d6804311ac26b80150026046402880cd21ce0434116802105ae11fc00280e91a924c0c078950725f60c6c6ad85f10b4e069c14282ab06825674a0342ab866e0ea41aa897281e3135c066822d05ae00546a480e908fe04e4028837f00620cdc52780f11a0e4f1a078c09301e245cc0b8945f1aed0a9e3b194be854725841a641a780260a040d3428f8e92005e3f397370dd60e3c3e7847f0eb21d6c2a0828f20fe4eec7a382a3002e0d22151c7e72e6e1bac1c787cf14821c02147d737071e1f3c3ad875920fe4eecc008f4685172bdc00e426786fe3082078ca2f012655748b980f082bf056c086811709b2036c0af4253a12201ec626423b96be2b7c5a1966f16b5089e9858ebb191d084ebb28d6c83b34d645be8ca51bd6383c1118923298506f60ec8313037a44c20ecc29504a506269038cc681e75cc44bc82a71465)) (q (ReplayFast.packedGroup 6 0x744026839119ad022602c81e880db00040368b8900b20532036c05900da3aa404480b70ae602849ac8f1b1b0235f4606941c814335ec0508de0816f045c036811b00b200540de81dd24e606844d340a1a6b23774a9d82d2811301b402c8c5318a24042036c11b022e01b402c8001079e4f1c2b9939f21c901b6044805900022934036409d81763342044c001132d01b66dc8cc907d2339a02cc0150002014408c808900da2cac02c8997022e022c842908f017e15cc0bd930309ae259a02cc00100da016466b839716410166050800100b20fa404e405980da00040508cd106fe0162050c001227d01b6044801500da028405b866907de48ba05bc0a100da022400a8051023202dc78d81170116423c05f817b2606135c6b840b7814201b405b8f7f1c1d02de03683e10142022400a8667245d02869418001250a028403683ef0cd2163c1128815002d028603683ef0cd202845a78b51016e1eac81b40b7969e163c0f086d51691028603683ef000202764c4928480db000489f8089002a0144002806d24b6045c842857329161b54bab4089813a1364bbe800101120dd44cb811b021a01cca4c809f0e8a190c903409d81120dd400089970236045c039801500a2027c5ce800107425264316862b0e8a027c26b871119b6235452a8e14811300041d080730112045c00a805102321c4404e836320fa32fc62b409d802a03541b940898236043400a80010742028436d40599e3600540008b89022e426405b805917a901ce00083aa80db0c4c331948a802b005426c840d00e602243f3806d018a0434326860105e60b54002811b0cb600049cc85dd04224c1c50680e90e1a27241a193c9161a5b542a082eb02c2039c18083330e325c5c2024089802a4e8a039c015081a00042a28063a1d200c2000c0050001008e028811701164f1405f40039bba517c6be40018002000c08c802306ea10343cd8573022e022404e863729320e7c0318ad5212230bc129816f07ea0732031c0630002008c206809d0c6e3be43ad87451282045c001811902c6024c039807b17ad018e011840d2932014408b806310590276044811700c60004011840d0006170426b805108fe06b2044c023081a0004001808900461034000829500c61e6c00185c10b520ea49c5845f081a000c186805108fe01741394063822e0004011840d0006018c044c7010c6d018e0008023081a1e6c00184d70b824c0c24e83a9056e0004b9b810d0236091c64240238002046401180c9051e04644ec80c88047018c011863680c7045c0118015056e135c00a805108fe00c4527971e8047000414781bb0045017602881171059015602881172229008633389048003008416b8000800f5b746d8400180aa000c02e87e10002001cb6a806317664d6443f88f7180a25941c186a305661dcc58540638fc25b545a0943111b6237448a88f700c6022464d868d126a35fa044c1250f5e5e4a031cdb105663272003c00100aa000c0038b410006015402e8001000e5b543f0943111ba23dc031839d053240ba031cb0305662d4a003c399072e2f7c63a93fc800301540018001000e0e5c0318b0b296a2b5a031c001000e0e5c02e80032daa015434694f31dfd001e003805d00aa000cb6a8b410531001e000837500065b5402e805500a204645cc8c9d16060e1463f8007190259dc4b88c93192a3e246204007aa2a236447693830b260f7c0f3814f0ea2064c4358a152786197c05481c317de0e1a000c05500ba001c9ac800109ae000cb6a8063193a323c4ca8c8c80c7015402e80070fc2000cb6a94b72861001e00182748003000c02e805500025f0403185930b1a3662000c05500ba1f8400196d52862237447b935900c6027411d8d71191634f4044868d000e509cb50839f0e2206c40f88000813b1f848818b03188201ec66a40898fc25b54a1888dd11ee236c40f93590112322c346893517d102268818b032bf631fa031cadd05da2e6202ec055000609bc05e809d019a0174031935900f62f4466a819480bb0154044826f00065b5405e80cd286223649c1802106ea2cc40758daf16a22f4410980ed00ba078c0ca40ed83961dba075d3fd072e3e4a066ca8328be0e5c9748ae8817b015400191d501da033426b801500060224b6a805501d62cc44b082e505ea02f2075c05126b235f40758487011503b626b8055011209bc00196d506ea0e7c8ea943126b2235c68f8c991b1e3622075cdaf19322f444578d88819b022400196d500aa008431592fb2be61c44b5781cb05ca02f63b7826f0b8a518446b8daf17a23504433951e813b371c5ed8b5d1ada0e5cb37408d847a0a9c77240898112135c31b408980aa000c9848063011202344ec8030811b000c02a80212612018c0468dad2c4a235c9c48d89081a3264161826b1a910236b378965181102266d789651c25018e5748b852cde2d4202ac003023201540448dab00c6135c6bd866327462d3c6b5807b1b562f3c6bd859b17cd018e02a80891b561f545a78003179e018c0108d870d16023432d840d002a35ac03d869f11fa23e444e938910ce10fc6cd809d05ae189204eca81264e46ec69f408d811201546d587d5169e000c5e7806300420a54028811901fe045c16b808d0de602746c38c9701d61a2c35294d5120623e4122826127122f948188fcb025a) (q (ReplayFast.packedGroup 6 0x15cc3cd405580a6005c01180931bba297443c88670002338462983e1009a1f9c020801500aa343408b810d1a9a0164bd987591bb2209c135825a80b316942008dd9029624e4a858dd71a4e05f405b405580a6005c01180931bba297444088290002338462983e1009a1f9c020801503d205144d289411bb1014e0208017009a005400081f700a61e6c2b9805527fa4a1202ac4091de9008e0268015000201440248059022e0174039809701420164000804900e6025c02e82db002a0134020811b021a045c3f38d0d00460e843888055042e0674141907c80ab0004024805500b201cc04b8117211101ce0288001002a013402080550236043408b802b0e523ccc1d083ab0e6a1f9c3888073042e05f42a084d71282126a039c2fd0acd01760288001002a012402a8059022e005c1898c2515f21f8c52e814b30ca6124697872918d2094c0b4817108d24b6c63140598092005c0008af718ba33c40ca80891881015602c8015008201340008087021a07fc401822d00a2576484289311d1a015202cc001009a021c0868015008224dcb4f80591a2a135c06d4059809a0054000803100ba0fec03f4055a78a035c1d04049a8be005a020c017009a000402a80412daa0164024807326b25ea42c8819518822b545d280898cce1a348d34073809a01540208001010e01cc00b4049809a01540208001010e005c0248073803601cc600404980b2013402a8041002e01241ac838d27fa2a8c2c48ae48093016402680550082000400b801500a20464024839715b10126020801306ea021c3f38aa30b220f9c4d0840900921e646569653140e0344ba194ad0305016602680550082005c0008093080207a402c838d1cc2503460d4059809a015402081e90802005c000824900e6053202ac01700a6016426b80551d522ecc43f88f70112517c814408980a6000a02ac053002e015404e935901121644604896515d102761898053009a005400080511c1a027408b80a18756421405f95e501150276189801716fa300cb1f819480ab014c365801700aa0274775887f11ee0f5c00b87e315f231a41118382813b0154029805909ae1b2c00b804d000201cc116810d013a309457c8c69079a1c0c61b8c6326e227fc0be93fa813b005c000866707c2419404e407386b242a202ac05300b2135c00b804d002a00049ac80550b22022403991871341022600a8053002e4d6402a857300b2135c116921a80e708ac56a896915c625945f64053802e013400081f7072a612c1c9805315450166039810080a70d641c983e71d7d0126577895115b1009e043802b0037025c6094017809a006c08b822d002e311400a800100a235ec0138e8d12624f1436d4027809a005c6228d930036012408680011af6045c0fb822d002a009a024cda71af6199c08b81f7000233445a7814b002a01440158f332216413c21484b31ad6448426b85a506a61f3403f401b8002021c00b8cd1169e364c0a590ab1801005e00b801b0125009e50f86db1842009caf283a52e9a017200dc01715e62d443338b490b125c5a00bc0150002005c6698c1700362e8404395e9022e58a4664401b8002005c666801b0b12332200dc001002e01340fb8c17044a42d4000802119a5005e112804d002a00040288059003601243f3871100a6028411681f70082045c0868d0d011215cc9d388db103e005c0a591f102d2085c0cd819d2d3e288410381ff18020c6438887e71e760b6c14182a90539005e2008667002d022600a80890143012402687e7000200540508573010e57a43cc840918010286029804900360164112804d0ed2005400093a711b6235c45e93891156028420483d507da004c77a8fa717921b2c3fe80d12bd214745e3822717324ebc0a982c281430004043812680a708940298da10142425c5e88a510af64e0c46c85be8143013402487e700b200540fb8041021a34346a083d5014215cc0ca814b2cf205a405bc1ff1801028600a8089809a07d40244053809a01243f380150eb2014c020879280a7000484b81368093006c026800100920a5c6d6962511b6230c0298da10112425c5e880e30329022611692cf0342043427182172a9a05f46ce4053809236b4b1288db122a000414b801b00b2014c6ce81f90329014e6d6964700a604341168001052e00540be89ff1afa0eac01140538002425c5e883af1181012602c8225009a0004b3288d927060124029807b044a1f8400080c124523392029c22500b2014c26b8f2b00db05ac6bf40539e56359a024c1f7136207141c9401b80b20894024801b1e56014a00dcdad0036347a029cd171afd012600083a100b208940268001009207dc1bd80d30c2e346cb32858d11b24e0c511826c809301343f38015000202e411680411a1a045c0868cb3017e014c013c0410fce343402489d303fe24dc778802702fe0a0ca5f405986261f8402c8c2d06f605bc897955c80b3000489f831300b21a1409f405980da30ec18982252cca235c43388db108201643f0804d1f4e44743ac875b04d233946218c31063a0cbc9ad406d8626089426b8c3f0d165c8a02cc313044a000457e80c118910136036837f00b2013461e804d000201b40448c25071a2be2026c00100da4a14026808980022e24a30404d800201b402c8e6100022e24026813716a10136044800100da) (ReplayFast.packedGroup 6 0x61c0818d7727ba23c401a809d1af6281450481b108023604293813d03c635e40f487f100e630cc48f417d812602740e181f101ca35cc0498d7b1afa1f8407194a511e205f4c0b805c83872044a73809c837b35ec04e98571af9000e1ba8002836b10f4a1e410b837a33240da8cd10b1e334c33196cb021506f658f8b1119a2032c08541bba1ea59943d78fde8373198c2c184bc836b06c466b416ba21205aa0d8c05d000a06aa02cc58500b1007e10d801e835b03e414841ab80aa06d2091c123171106a615e83c4834f44dc0eb40e389fa027202ac3c700b9014e99281ed1f5900fe02a9162807b0c0c733830480772d7c03a80e2804b00f401f803a80030004029401380260092007c001001d01160008044834b00040ed41a180020b720cec00106c1066e00981a482a3004c0a840438002010a0cbc01319dd064600081a8831f00041fc418980023faa0c1c013229505fe009894482f70004107416b802617fa0b3c00106450596000869482c700045584161800230520afc0010e1105760008eb682a7004c6e7414f8026254a0a6c001098d052e00091f2828b00049204143800229fa09fc0130f9104de0098e7e826b004c3b1412d802625ca093c001290d049600085e8823f004c412411b8026178a08cc001045d045e0008a708227000453b411180022a6a087c001152504360008aa08217000454a410180022a72014c013005103fe0008a8a81eb000453040f380022a32078c001154903be0008a6881db000454840eb800229ba073c00114f5038e0008ac081b7000455f40d780022a1206ac0011595034e0008aa881a3000455a40cd80022a7a062c00114c503060008a98817f000453e40bd800229d205dc00114cd02e60008a78816f000452f40b1800229aa053c0011565028e0008ab68143000426f409d80022ab204bc001157102360008ac6811700045394089808e082a006c005001900560028089203200547f74089a36a03ba032c089204218dc7f1874900ca402a044c47f2041021600082e280ff1b1c437406d80ea01b2039c7652d4d01b65b8962480d3252c20a81f12925018e03480631b8501a65ae83971ad9018ea2f8d6c80bb00042704059843a280c17483eb095e3a2a02ad5af22d1014e16382e0809b02c448e4041890200c201cd0bb07e1008e3ba906a803f02cca6f401b8152042a00bc5430061003e00f800f17c209f4171400980020b82001c9e10006435c004801700364bec1638b5880375d2400bc01b00460d9400b82cf00820b82011c01b02ca4bec8e982cf0032005c1d38eb880134b2c004974900371d141d540098c520184c01825900d2189c965939326f2006c0b280090f9e0b7cba48843081a185423581f302260b5c82a80a68037518c816401782ca002435f87cf0ab213fa001c0170036000c12f949913c240b2001c2450005006e00b825f048a000ca4c89e128c5005e00d802308fe005a011c1e5002d006ea11802a802f05748ba40039eda006c01c801700060134a1d802300a609747f9851b1f9d014e1de8fe4804701340119032809b098c13090c080470ef400ac25d1ff1000e7b6801b0072005c0158015010a000a00bc0230056005c28d804c80734eec281896080473db401183450ca5008e1a481b880373db431b8215004600e400d804d8062121489440399eda008c00d802b0a36005a011d3bb0a0654349e8401b86920df200bc031283e121480c401580560464001d1290a3650e2000c04100021d240264001808211fc02680170002000c329811b021a28a416b801b018a318450380150782288200dc04d0e86010200ac0410002000c329811b021a5de410b4003809a010408b801b002a01443a1873108fe03143e78003004644648424003808211fc26c84c1018a01343988743002e0b5c08d810d022e0a5400a8051023203fc7548093000621cc03d90171f7e403401c97bd201e028c10b81692caa35ec4bb8ca0809b27640204049981a283a020c005002e0b5c00080490c6e013402083750ca60c443888d048083013400b800105ae01044c983a1006101060268017009218dc38e80c50232045c0288001008207ac16b8295002a00c41d087450e66448c0c48dfb2c9a45f494a86af08720c7c2fe8775084644b2026c0170092084400080410236043408b80152c3a3ad4748821706be00c408d80170002045c00a80490422043475a8e9105ae14fc08c88e08093005c0008041022e005402884d7009206440fd80311dc64f72024c00100920e8432984d7002e0b5c00a80012286064498180230126338c66483bb18e5012600b800105ae012463080628093005400083ab09ae005c02082d7022e24dc04682b6808301440208009022e006cbbf40418002065462081350d1a0a2c13b402783562d3a011c01500a2022a00dc005002a006c0fb85c100360004874401b8046006c26b801500021e6cb4f91eb0df61f9c1d580308037006c00b80150002009c3cd969f0ae60d4c03f80e926b202e2013c4d9002a000401381b50755009e00a80510116005c07496d5003600543cd85c10ae64d640368d7c8037000401180270002008c00a83ab1eee2ef400d8110804703a400bc001002e01040298023009a0eac29c804919c2377c1f092310da61002024c05300910136029801728be0134020801500aa)))) (q (q (ReplayFast.packedGroup 6 0xc02c40778c5a04b403b9494817705c40a38186817305840dd8b52816f16dc00440b197f22b9406b819512262fc2055d0b3065649aa052c341228600ba047d18f09b1022e1a3802e80fb01f406440598652015e1a4802e8043008407380bd0362023a010c0930042022c02b80b700b202c2047c0b1011e05149ac408f8042022c02b80b70af602f2010c08f01ea015c05b8113017a049408b858d0042024a047c0bd011e039c02b80b7296a02c2047c08f018a015c05b8113017a04940498591274e237447b81b1056602e2047c0932c0203bc0588057016e049405e859102264e9c1bb88e280af024c05e805701ce07dc08b97a90161015e08b80570162508405e4057811e02f42c5805701620f4c07783e901ea024c05e816500aa044c49a86850d1a031413d85b705a9023e05e858b02ca02c41f480f507ca00bc08980cf0126198c49a97a90092274434683750d9603ac2f380c50692337c8c74057817a02c41e980ef07d203d41f2811300ae033c049866313a2023c0a780ea80af03740b280bd01620f4c07783e5005e0ffc08987d515560314346943126224d6446b876b06ea4e2402b82c5048a0d443cf80ba811f033c01785e7034501a607c8197155500be052811100d20294583802f30ae0302034c08f00d206c4526408f963e02944f34069818200bca1788e31106042c4e693e7011e01a40528055015602fc21240ab814a328a047c0a502164f640d89192806b198c32e865f285e2364476938311ae231c455971b2b2e1d3ca59946d006a04ec05593c3011e1ab44838891116620cc3f5849109e6110caee4069814a01a460f40a5818201a401780cd014a03fca1788e31106042c89f89cc814b00bc052810b019a43a49ac40a5814a042c06681d1005e01540d8810101da04349ac93fd07a602fc0874101819a00bc060810b04564e9c471888303a204042a68b008203033401780c1021608ac9d388e3110627349f380a50362015405f83970bd902fe1ba970b04f6194c3e082ff0792065c15b40a5819a00bc060810b04564e9c4718883014a02fc9f389cd232606c42a68b3281c304f43f840cd805e162405281e9005e042c15d88e3110608ac526810b03622c7c0fb85d2814b033458f81b1021600bc10f80c10b1a4e9c4718883035e03849f394731666029414640e1821651cc086406f80de05aa066c02f0216092438e90e8819702cc1fb40c182162c748c2802e80d301a4066802f19c6030458f81b11a1247f458e40c180d20334017871d163a08a4c29806c80d3032c03486670181032e07081b1163e01a401780cb052a0662070d6bf00d10266272852080d31a8c48188df005e0aec085404389da221c21784e909ce4f02017c04306ea00ba021c1011a02042c3f18b1b00ea01a2017c10b1636040493f80750081007e106806106e1001e6d68da9033a1f8400f8db1000e2f4ca8a859311ae2364433938311da00bc6a18bc10b861d441db8a15163e28b43bf402f805e007c6d880a31b52001c5e982bf024100be6d68c9b014636a40038bd3299e365a003cdad00e6028c00f8db11b5206744b688dd11ee261c64d88d911da22a42c780070fd21f8402a8d97005e362c07e869b008603842438499259a3dec62496011a861d441cd8a0f01321b2c28d850f020a150c0e392a702a6445a082d0d50aae5cba070c69b01fa01cc02a815d02ce20b2021cdad00e6007c6d88da9033a25b446e88f7130e326c6cb802f1b161a6c07e88d91152163c00387e900aa02a4b3e84bf097a35bc2138487191211a422692ab03aa074c63792a2805f36b4039801f1b6236a40ce896d11ba23dc00389c2803f007c0218bd2803f36b46d480731b2e028c4be8c9b003e58046a18da90b12028c0598dad033a4e9c46c9383032606fc5a9401f814602cc6d68da9033a16249d388dd101a236445487e10a8e2894624810525aa007c02984f50cce037c070802f02821a1c20184bc8243580462440c3884e030c09084b1047245720f0c233046e45020efc29501090776125929283b7490c18f91fe83b303e400441d784fe290a0e8c2b90011006e00d94ba839b3714340945f1ae101a61118068811b024c03a808c807b0d7401e41cb862e1b620e3c4fb0a5624320d0c07900f602c20bec591065905ae0708106822b00dc96f816a814b2c8403a810c812b0214026d601001101060158041287500ae0158051201900ae0158055202d00ae0158095202a196c7f090af038e005428a81a11c7100ae04a901509623f84a1f8065054a1de4015804d1c723fec198913d002900ae213802a812b04540be80a5201e025480c80311f7e3f842cf84c11a2905f6213865b022a2dfc2004115822a072a052c42702fa029432b9607012a3f520e5c4271fc2072c15280648057025480690191faa146c28a802b2d1e40520e5cfe1012a4064806802b148e070e22f805c83430cc4032417d82fa3efc7fd900d0cb62dfc7f081c3057206820e3c65b038b00040de41c3ac12245c42492f7111a23bc63686d513c506f615b808482fb025480c40e398023374032409d97260192039c05d01c602746bd822900e635cc9bb880d11ba02746bd82292cca35f2039c46b1af602740498d7d019635fc0de8c8d01c608a464484872cca258c46d88dd11c607b40f880e101be207c406817d031a) (ReplayFast.packedGroup 6 0x77c8928007071600bc495837500a658b40fb8b2300b1002e1ba81df224a4c24495814500161204858955311ba20344958375264e0bdc9dd81df224a05149848055000e006c05b8197035a2c22005d32705ee4eec02a950722f211440cb85b6800f028c026800b04de010cb6a80271d1250c446e880d000e2f546cc804516a9001e0218027001609bcb6a8e8928622374406804d000e2f346c880451699001e026800b04de010cb6a80271d1250c446e880d000e2f445e4805b090e00d4aea8bc680b71d3c2aa81ed29ce2b7201ad6d528622f44a5b8b99191210f404c8bcb089a0172003c00b04de010cb6a80271d1250c446b88c728da106c02688dd101a23649c188db103e001c38e805b032a2d24508807505b2539c96a81f1030e06dc01a953480b7002c13780432daa009c744943111ae231ca368487009a23744069445008a2d44a5b95d516962d1c5818c89087a11345a181a10881011603a823529c9010e00580270086058c04b806d00b601ca021c06d00ba009c005826f00aa077caa988d711ba22ac463880d0086312c0228da500e626ac2448d8d00ce121c05380a925ae2d52033c22904de54746a2970b16aa1d34a7381ed0aa9010e013800b184601b4005805d004e077c0218c4304de554ca5b8c9511ba23dc03991f51b0a019c05492d71699019e03980550512029a024c0750135010e036800b2aa6237447b80670452203403788d91152235c463826f00ba117c02a8073010a24d433186870d1201240048071014201cc331955311b222a446b88c708be02cc05680af014e121c2a78f7b083a010c2878a108167198c0dc90b9090e0c1a038c663045224d4344868701520abc0dc81c125aa12fc0f0841b091607b40388043286501b602e8027001609bc6d78da11c8201b4243800b01a202cc96b8b50816701cc02a80a901420024053c18901fa0c1c0ae882c80db002c06882292aaa237440688d7118e51ac0f694e516a1019e32f86a280b7198cb8b404584de36bc04b89af1939009e013800b00b6011404b405b84de08a403a85c511ba23dc5aa8b5100ce01ca013c00b000e01540ef8027009a08a4004805b00da0c4c6d780732d16236c46e881f101a041c08181f101522d4479b8187031a00bc09c83852112029c68f406d80e6002c026955311ba203408180a911ee236c40f896303e20374013800900ba016c1378229010a01b405080c5090e46f425c866316aa002c00380551e6e061c0c6802f0272348c02980a78b6e2f92036c4b50d45016e5e8955311ba01cc47b80c0809b025c005804581a201cc331858f2e2d009e0138073012e077c07980d1035e002c31c804d0285009e005826f017e01ca005c05d000e01b46d3800700b6002c0538d8701ca009c09281df188a2d3c03a94e7287a202c4038809087a207c9c49383008a166405d8147142a366c69f875325b637b40268625040a5bdc9584027824a029c29e8b4f008a366c03a94e7294202ea005c05b035e029c0058b4f004e01d4051922501c5028e0d8800680db06c46d5400b814e002c03a8b4e8017001c02d8125014e01145a7814700da3474379816f00160612036c1b11b5601b405a8d9a80db051c2cc81250176206c40e88bf118e4e0c1018a151b3e25c469f405b80ba077c6228007179e06c40538b4f00ea016c942804113c20e8403283d9033e01b400492b106ba0692036c0a70442369c6c39377287a202c21e881f0ea651d46cd405b814e2d3c11080751b4e001c036805b1b0e4ddca1e880b087a207c0c3816902e24b6c6cd405b979e028c0ad8159029e02cc9a08ed500b60de2059c007036236ac0538b4f00ea015423f80051979028e0368007169e029c03a80b91b36028c49280b3008227843a48fd8817301b40ef8c45000e2f3c0538b4f00ea14f41388fd908da4b6a036c00703be31145e78b4f014e01d402282211b4e04e40368271302e4b6c0da8d8680db04e46cd80a3124a240c4328b4f02e20c340ef80070362029c1108075027a02cca3a8041103627841cf88bf00ca34740369503036605ca059cda703be31140038bcf036236ac3ea83750de6014c15e8d3f0ea201643658073183a5aaa051c1df188a001c5e780a7169e088403a80551046203ca3a86f300a62f9408180a9016d01b66d587511b4e1f540398c1d0cc61a943bd87af02d9014e0ba8179032e4222003c007014e014c1108b4e80a7001c6c98da903be029c0298b4f00ea0e7403689191046203c0f7818c80db2d3c5e78c450e4a1b3c0748daa80a7001c5a780071b2636a40538075028e062c005c821071201ca003c06d0fc2002c112966511b6237448a88f7000e0e74bd8400780da002c112966511ba203446d881f0c6e077c0038a25144e028c6248d9700de368c03a94e70aea033408181f101be0a3405e8186801701b43f081df02ca2d4c010895512b22d24aa980b911ba43d438f880d11ee1a1c34486cd0d9e1b4403786a310624cb45aa858903ee2b740658d630166037c03880530282002a066c0071b4636a43f080a32a4a15dc6b188d7296e4b544a38bd3118e326c05480dd03da03946c580c5090e51aca8e8db129b2350a062c69b00aa32240ae846d12ad003600693e481831a8c33180971ac62f5205fc22902f901b66d68da701a208a4b1b806d16a102f60a480e08007)) (q (ReplayFast.packedGroup 6 0x24f404f80510006001c01780fb01d20dd404580910c5a065457b971910fa2104031804b048a01c403a4091813e00bc0288003000e0204074837500220ea4004819515ee5c6443e884100c601d600c85bb00ea023606a83d301a501de03782b6805f027c03b8749127a00ba03bc949005f001c01796d5013e01443a48003036202041ba81952e3221f4420804b00c6091400c815f026a025405080a913ea4f6c2518076805f5264028809f000e0dd400196d5075202340ca971910fa210403180190037053403a80908013002400d802e80e30024038802e80ef01dc00440018002030a034c02f00d20022055c30d022902a60d28008814f002418681228147000409740a182ee00ba04dc30d082102660c1802e812f39ec0174093800228ca047d18f00110236b39802e81130c3498b408785ee00ba041c2cb001101f619b802e80f70e7c01740798002454a039c00122b901be13e800880db056c017406780024542031c00104d1017e0008fe480b700048ac40558002457a026c0012269012e00082648093000489340438002458201fc27b001100f60009156807700048b3403580024512019c00122dd00c6000916c805b000401f402b8716001a011c033096226443b985d11161006e17a827b035208149584019800245a2007c5bb0a9a0652000c0550002003c00280a480030214000874913b2000600c8001003600dc017800f013e0d1a00dc001003200bc007809f049a0d1a000c051003200bc14a8375001e278415b8c11000200b438e8009036209f413d82cb013e27d41a381390056008c01880350036026c1fd8956806b27d404f800713c2537401a8063039a0f4c3318043233a5cba01ac7450e6618b43158151105900c60038093145e527400d98488047003c4f0869900de008c819402d805e0a5415b80010386085404f89e118223a0c121883b111a003c1a383a907fa4f542de91d129ba15e42e3402b93c246e2012c1431df600b200cc00f13c20c340128411013e006404e825f016e4682012c00f013e3d72010c9c723a5006600783310395003e028800e802f042420a4015872e0e64025400f801e00bc002800913c2006431b8215002a0b1c1d1802100b2005c1d980c9196a064200cc00f0012005400c80850012003c02a85b7059a001402c812b05824ad200ac00f00aa00bc0028015004a07eca7181bc804b278402f8c01066a296200ac9e103020cc400a4019a40a00f4731813505e5003e0ef800f00620ea44f08005001e1034741830d066e04cc41c88eb0056000c004871d0e8a006422f862b29ba009416789f5026a020a012c9e100da40cc120806e8033003c0038005066e00ac0018375003209140ca8af7031e1f8c73c40198362001400783370056000c206830d13c20064a6e81cd00da40cc3ba806e803308440078733036200c44f08005081a3a0c1868337026620ec40b802b00060094004801b00ca00640d284d880330c2c320811d0032172cab681af02aa443a018c005001e0c3419b802b00060d740e194dd13c216f2015d499001f077c00489e1009203240028349001e00ac00f8017042a0ed413d805a80570134007c9e100920324002834905ea003c00f8017005600344ea402b800e278401582630061003e17a800913c201240648007000a0d2418686370362414c38883c900aa003c01582630036057c01d803528424012007c12b00ce003c5f2404d800a0d241088085076a002413d808f01ee0132015c06523b200aa038c27b047d01be4f0903104be4712036c9e1177d0086094802080b702240c8404f842a007c108404d80aa0ada007c05306ce003c0c14035a8762d6c06d8075072e00aa010c02f1032008402c4017802e00d40e481cf055e01f201ac05504ae02dc00f952d13a9005e01a815b00aa007c00280a5010a0adc13c817f01ee296c09f800b002d00d6017801f13d6206200fc009003e0b3402d8085009a015408c89d32d2a16da016cd571771007e23f800520a6003c028848300b600240d8804d00aa007c0278127014200d40d2802c809f001423f9053001e0024026814b009d007e02d8009010a0134315862d0e22007c15181d7025a0be4043405b800a11fc02d800908fe0014026806d20a6047c0bd804e80db01340048085059a0b0423f804e80cf1a3c2db402d800e1bcc478802d13122cd2027c483009d016e40c802e809f032402a85b713a90136002805880972d4c5758b8710d22cfa007c00f0011012623f805c804f52747f78fbb1fda3f9c3ba850f0dbd0086010847f010e012c0f28005009250ec042802f00aa18dc1088009009a009c09593172c3a09ec14f868f0379013604280e900aa073442e87bc80930754042802f000a08440f283b3001201540fe404585920022021c0f1167201246a3403580561ef40ab808c804f069c0558461004e013c0ed40279982455418a9148804311a402e401b80f201ec01040118756021405b8cdf1dc1002e003838b005e077c892892b003605640ad800b0392031c0e781970236076410b400b804e001c1c5802f0036056c0ef912501024a64495800b06ea00d492392bf2c5a4f5400485b7056e0dac1b882cb10ae1f04008819b1cb2057201ac007071600bc00d81df224a24ac004815b02b208c450f811b04fa0642013c007071600bc00585428037) (q (ReplayFast.packedGroup 4 0x1405280510102117c14a80070056013c02a806700f202241f2943f000200fc99d863f0099002603380550086029402b87750046000499d80730ba218f4607803d0a1e01fc02d400389060144040809f00063a0c1ba845f03a2001c00480e9006e0da405b81eb03f6020c01f81dd00de00443a48745025a04dc049800f1c32027442c834b085e221c515819515ee20fc024824f0c220072007c6ab0e3a04e41ba845f00da01ec00b81310b76003c62a887d103e33e4046401180120144001803706d201bc0228081016e25241d4806d0132046c1bc40098006002439980110026006402380ab1c310066008809f001206ac3a48081014e0062009c0110006020404d81c48023027c00481ab0e92001c001837500fa004400982af011e1a5c00c80250edd004e004809f03561d2438e80510102117c14a82b7010600fc0ee8013025a024c355801702be028c013805e802f0194019924f0059004603d80208013252410a8003013e0dd4028808108be0a5403e801107520d2c1fe80091a42001c09c93d5012602c40ca8cfb10fa2204420882900c6006c0188033005a00d401d8023134a0362008c00706ea091400696d5002e353c025400380a200bc07d809f0102000c3a4846f002225241d4808b010e014c034806b032e01dc0144003813e) (ReplayFast.packedGroup 2 0x21402e8483000600040074003801a0014001801f00a2020414a8009000e002c4958039072e2c3c1cc809727d1003600780050006007c0288081052a1884006800700c2029405b82e50582002449580970029002622f804100f250fc004400f800a000c02c40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34482 : (runProg 6 (evenMask 217) (s34482,get4 s34482 0) p34482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34482 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z6791,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4510,(R Z7573 u44 44),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5853 u112 112),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3618,Z6969,(R Z190 u84 84)⟩,⟨Z1057,(R Z4757 u96 96),(R Z7754 u44 44),Z1057⟩,⟨(R u104 Z1862 104),(R Z5443 u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2804 u102 102),Z6095,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z364,Z3830,(R Z7127 u94 94),Z364⟩,⟨Z1274,(R Z4952 u76 76),Z1274,Z1274⟩,⟨(R Z2131 u106 106),(R (R Z5581 u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3023 63),Z6287,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z568,(R Z4173 u112 112),(R Z7264 u82 82),Z568⟩,⟨Z1400,(R (R Z5053 u76 76) u112 112),Z1400,Z1400⟩,⟨Z2355,(R (R Z5724 u96 96) u102 102),Z2355,Z2355⟩,⟨Z3201,Z6563,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3436,(R (R Z6834 u44 44) u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R (R Z4542 u96 96) u120 120),Z7629,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5334,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5959,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,Z6997,(R u65 Z237 65)⟩,⟨Z1086,Z4825,(R Z7833 u44 44),Z1086⟩,⟨(R Z1922 u102 102),(R (R Z5477 u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6151 u44 44),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7168,(R u1 Z415 1)⟩,⟨Z1298,(R Z4978 u76 76),Z1298,Z1298⟩,⟨(R Z2210 u44 44),(R Z5606 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3093 u52 52),(R Z6430 u44 44),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4280 u102 102),(R Z7321 u94 94),(R u79 Z648 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5104 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2371,(R (R Z5744 u96 96) u120 120),Z2371,Z2371⟩,⟨(R u63 Z3233 63),Z6658,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R Z6877 u44 44),(R u65 Z62 65)⟩,⟨(R u20 Z875 20),(R Z4634 u112 112),Z7658,(R u20 Z875 20)⟩,⟨Z1783,(R (R Z5366 u96 96) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2713 49),Z6008,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z273,Z3718,(R Z7037 u82 82),Z273⟩,⟨(R Z1151 u24 24),Z4867,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1977,(R Z5525 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6198 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z466,(R Z4006 u96 96),(R Z7200 u82 82),Z466⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5001 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5660 u96 96) u120 120),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3113,(R Z6475 u44 44),Z3113,Z3113⟩⟩,⟨⟨Z694,(R Z4336 u102 102),Z7356,Z694⟩,⟨Z1492,Z5136,Z1492,Z1492⟩,⟨(R Z2477 u44 44),(R Z5779 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R Z6720 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z6912 u44 44) u82 82),(R u65 Z126 65)⟩,⟨(R u20 Z978 20),(R Z4735 u76 76),(R Z7693 u94 94),(R u20 Z978 20)⟩,⟨Z1822,(R Z5402 u106 106),Z1822,Z1822⟩,⟨Z2765,Z6054,Z2765,Z2765⟩⟩,⟨⟨(R u15 Z305 15),Z3763,Z7070,(R u15 Z305 15)⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R Z4912 u76 76) u102 102),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R Z5555 u102 102) u112 112),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,⟨Z2991,(R Z6232 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4088 u76 76) u102 102),(R Z7237 u82 82),(R (R Z508 u76 76) u106 106)⟩,⟨Z1371,(R (R Z5021 u76 76) u102 102),Z1371,Z1371⟩,⟨Z2338,(R Z5704 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4422,Z7428,(R Z723 u94 94)⟩,⟨Z1511,(R Z5160 u102 102),Z1511,Z1511⟩,⟨(R u113 Z2531 113),(R (R Z5813 u102 102) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z6752 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,Z6817,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R Z4519 u96 96) u102 102),(R Z7584 u94 94),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5190 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R Z5865 u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3635,Z6974,Z194⟩,⟨Z1065,Z4767,(R Z7761 u44 44),Z1065⟩,⟨Z1873,Z5453,Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R Z6104 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3845,Z7133,(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,(R Z4964 u76 76),Z1286,Z1286⟩,⟨Z2141,(R Z5585 u120 120),Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z6319,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4182,(R Z7279 u82 82),(R Z588 u44 44)⟩,⟨Z1404,Z5074,Z1404,Z1404⟩,⟨Z2359,(R (R Z5729 u96 96) u120 120),Z2359,Z2359⟩,⟨Z3211,(R Z6582 u44 44),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z6840,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R Z4550 u96 96),(R Z7637 u94 94),(R u15 Z767 15)⟩,⟨Z1723,Z5339,Z1723,Z1723⟩,⟨(R u113 Z2636 113),(R Z5964 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3672,Z7007,Z247⟩,⟨Z1096,(R Z4842 u106 106),Z7839,Z1096⟩,⟨Z1931,(R Z5505 u112 112),Z1931,Z1931⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6170 u82 82),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R Z7178 u82 82),(R u65 Z437 65)⟩,⟨Z1302,(R (R Z4982 u76 76) u102 102),Z1302,Z1302⟩,⟨Z2217,(R Z5628 u112 112),Z2217,Z2217⟩,⟨(R (R Z3097 u44 44) u52 52),Z6448,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z659 79),Z4294,Z7330,(R u79 Z659 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5112 u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z5748 u96 96) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6674 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,Z6893,(R u65 Z68 65)⟩,⟨Z934,(R (R Z4660 u106 106) u112 112),Z7665,Z934⟩,⟨Z1789,(R Z5371 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6023,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3735,(R Z7043 u82 82),Z284⟩,⟨(R u88 Z1158 88),(R (R Z4885 u106 106) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2004 104),(R (R Z5533 u96 96) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2961,(R Z6203 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z474,(R Z4050 u76 76),(R Z7218 u82 82),Z474⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2300,(R Z5672 u102 102),Z2300,Z2300⟩,⟨(R u116 Z3117 116),Z6491,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z702,(R Z4354 u112 112),Z7371,Z702⟩,⟨(R Z1497 u94 94),(R (R Z5141 u96 96) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),(R (R Z5792 u102 102) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6727,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z6921 u94 94),(R u65 Z130 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R Z4739 u76 76),(R Z7710 u94 94),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R u104 Z1849 104),(R Z5413 u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2773,Z6063,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z317 15),Z3773,(R Z7102 u44 44),(R u15 Z317 15)⟩,⟨Z1247,(R (R Z4918 u76 76) u120 120),Z1247,Z1247⟩,⟨Z2090,(R Z5559 u106 106),Z2090,Z2090⟩,⟨Z3002,(R Z6250 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z512,(R (R Z4110 u76 76) u120 120),(R (R (R Z7243 u44 44) u82 82) u94 94),Z512⟩,⟨Z1387,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1387,Z1387⟩,⟨Z2342,(R (R Z5710 u96 96) u106 106),Z2342,Z2342⟩,⟨Z3177,(R Z6527 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),Z4438,(R Z7440 u94 94),(R u15 Z730 15)⟩,⟨Z1515,(R Z5164 u102 102),Z1515,Z1515⟩,⟨(R u113 Z2535 113),(R Z5828 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z6759 u44 44) u82 82),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z6823,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R (R Z4525 u96 96) u106 106),Z7591,(R u79 Z753 79)⟩,⟨Z1629,Z5315,Z1629,Z1629⟩,⟨(R u49 Z2607 49),(R Z5871 u112 112),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R Z6982 u94 94),(R u1 Z207 1)⟩,⟨Z1074,Z4799,Z7768,Z1074⟩,⟨Z1894,(R (R Z5457 u96 96) u106 106),Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6126 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3854,Z7150,(R u104 Z392 104)⟩,⟨Z1290,(R (R Z4968 u76 76) u96 96),Z1290,Z1290⟩,⟨Z2145,Z5596,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z6402,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z4258,(R (R Z7286 u44 44) u82 82),Z618⟩,⟨(R u20 Z1408 20),(R Z5084 u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2363,(R (R Z5733 u96 96) u106 106),Z2363,Z2363⟩,⟨Z3220,Z6607,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z6846,(R u1 Z38 1)⟩,⟨Z811,(R (R Z4594 u102 102) u106 106),(R Z7642 u94 94),Z811⟩,⟨Z1737,(R Z5352 u96 96),Z1737,Z1737⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u120 120),Z5982,(R (R u116 (R Z2695 u84 84) 116) u120 120),(R (R u116 (R Z2695 u84 84) 116) u120 120)⟩⟩,⟨⟨Z261,Z3686,Z7015,Z261⟩,⟨(R u88 Z1106 88),(R Z4854 u96 96),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z1941,(R Z5514 u106 106),Z1941,Z1941⟩,⟨(R u49 Z2927 49),(R Z6184 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z7186 u82 82),(R u65 Z447 65)⟩,⟨Z1306,(R (R Z4988 u76 76) u120 120),Z1306,Z1306⟩,⟨Z2230,(R Z5637 u106 106),Z2230,Z2230⟩,⟨(R u116 Z3105 116),Z6455,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z679,(R Z4304 u120 120),Z7339,Z679⟩,⟨Z1456,(R Z5118 u102 102),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6686 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z6900,(R u1 Z91 1)⟩,⟨Z960,(R Z4696 u112 112),(R Z7678 u44 44),Z960⟩,⟨Z1800,(R (R Z5383 u102 102) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2739 113),Z6030,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z294,Z3746,Z7056,Z294⟩,⟨(R u88 Z1165 88),Z4897,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2010 104),(R (R Z5538 u96 96) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2979,(R (R Z6215 u44 44) u82 82),Z2979,Z2979⟩⟩,⟨⟨Z482,(R Z4070 u76 76),(R (R Z7227 u82 82) u94 94),Z482⟩,⟨Z1350,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1350,Z1350⟩,⟨Z2317,(R Z5678 u102 102),Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z6498 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,Z4366,(R Z7390 u44 44),Z710⟩,⟨Z1503,(R (R Z5145 u96 96) u120 120),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R (R Z5800 u102 102) u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6736,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3602,(R Z6935 u94 94),(R u20 Z153 20)⟩,⟨Z1038,(R (R Z4744 u76 76) u106 106),(R (R Z7726 u44 44) u94 94),Z1038⟩,⟨(R u116 Z1854 116),(R Z5420 u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2778,Z6078,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z334 79),Z3813,Z7109,(R u79 Z334 79)⟩,⟨Z1259,(R Z4939 u76 76),Z1259,Z1259⟩,⟨Z2105,(R (R Z5568 u106 106) u112 112),Z2105,Z2105⟩,⟨(R Z3012 u106 106),Z6262,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4134,(R Z7249 u82 82),(R u15 Z519 15)⟩,⟨Z1392,(R (R Z5037 u76 76) u106 106),Z1392,Z1392⟩,⟨Z2347,(R Z5716 u96 96),Z2347,Z2347⟩,⟨Z3192,Z6539,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z735 15),(R Z4458 u120 120),Z7459,(R u15 Z735 15)⟩,⟨Z1519,(R Z5172 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2540 113),(R Z5838 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z6768 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,Z6828,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4534 u96 96),Z7596,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5330,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2619 u52 52),Z5891,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,(R Z6990 u94 94),(R u65 Z226 65)⟩,⟨Z1082,(R Z4817 u102 102),(R Z7808 u44 44),Z1082⟩,⟨Z1912,(R (R Z5461 u96 96) u120 120),Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z6135,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3863,Z7162,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1294,(R Z4974 u76 76),Z1294,Z1294⟩,⟨Z2155,(R Z5600 u96 96),Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z6411,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4272 u96 96),(R Z7296 u94 94),(R u15 Z634 15)⟩,⟨(R u20 Z1412 20),(R Z5091 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2367,(R (R Z5737 u96 96) u106 106),Z2367,Z2367⟩,⟨(R Z3227 u94 94),Z6623,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z6869 u44 44),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4610 u102 102) u120 120),Z7648,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1762 u106 106),Z5362,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u120 120),Z5992,(R (R u116 (R Z2699 u84 84) 116) u120 120),(R (R u116 (R Z2699 u84 84) 116) u120 120)⟩⟩,⟨⟨Z268,Z3704,(R Z7029 u44 44),Z268⟩,⟨Z1129,(R Z4858 u96 96),Z1129,Z1129⟩,⟨(R Z1945 u40 40),Z5519,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3978,(R Z7192 u82 82),Z459⟩,⟨Z1318,(R Z4992 u76 76),Z1318,Z1318⟩,⟨Z2240,(R (R Z5654 u96 96) u102 102),Z2240,Z2240⟩,⟨Z3109,Z6470,Z3109,Z3109⟩⟩,⟨⟨Z689,Z4322,(R (R Z7348 u44 44) u94 94),Z689⟩,⟨Z1471,Z5130,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5760 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6698,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R (R Z6906 u82 82) u94 94),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R (R Z4712 u112 112) u120 120),Z7684,(R Z966 u84 84)⟩,⟨Z1813,(R Z5389 u102 102),Z1813,Z1813⟩,⟨Z2750,Z6042,Z2750,Z2750⟩⟩,⟨⟨(R Z298 u102 102),Z3759,(R Z7063 u44 44),(R Z298 u102 102)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4907 u76 76),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R Z5544 u106 106),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨Z2987,(R Z6226 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z491,(R (R Z4079 u76 76) u96 96),(R Z7232 u82 82),Z491⟩,⟨Z1366,(R (R Z5014 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2327,(R (R Z5689 u106 106) u112 112),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6510 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,(R Z4386 u102 102),Z7413,Z719⟩,⟨Z1507,(R Z5153 u112 112),Z1507,Z1507⟩,⟨(R u113 Z2527 113),(R (R Z5807 u102 102) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6743 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3614,(R Z6941 u44 44),(R u20 Z160 20)⟩,⟨Z1048,(R Z4749 u76 76),(R Z7743 u44 44),Z1048⟩,⟨(R u116 Z1858 116),(R Z5427 u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6084 u44 44),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,Z7114,(R u79 Z343 79)⟩,⟨Z1265,(R (R Z4948 u76 76) u112 112),Z1265,Z1265⟩,⟨Z2121,Z5576,Z2121,Z2121⟩,⟨(R Z3016 u106 106),(R Z6276 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4148 u96 96),(R Z7255 u82 82),(R u79 Z555 79)⟩,⟨(R u20 Z1396 20),(R (R Z5041 u76 76) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2351,(R (R Z5720 u96 96) u102 102),Z2351,Z2351⟩,⟨Z3197,(R Z6551 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),(R Z4478 u102 102),Z7484,(R u15 Z741 15)⟩,⟨Z1525,(R Z5176 u106 106),Z1525,Z1525⟩,⟨(R u49 Z2548 49),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z6778,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z6806,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4516 u96 96),Z7577,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5187 u112 112) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z5857 u112 112) u120 120),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3619,(R Z6971 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1058,(R Z4759 u102 102),Z7755,Z1058⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5445 u102 102),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6098,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3831,Z7129,(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R (R Z4955 u76 76) u96 96),Z1282,Z1282⟩,⟨(R Z2133 u106 106),(R Z5582 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z6290,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,(R Z4174 u112 112),(R Z7268 u82 82),Z579⟩,⟨Z1401,(R (R Z5054 u76 76) u120 120),Z1401,Z1401⟩,⟨Z2356,(R (R Z5725 u96 96) u106 106),Z2356,Z2356⟩,⟨Z3203,Z6566,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,(R Z6835 u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R Z4544 u96 96) u120 120),(R Z7633 u94 94),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5335,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z5960,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z6999,(R u65 Z238 65)⟩,⟨Z1093,(R Z4838 u96 96),(R Z7835 u44 44),Z1093⟩,⟨Z1923,(R (R Z5490 u106 106) u112 112),Z1923,Z1923⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6152 u44 44),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z423 1),Z3875,Z7169,(R u1 Z423 1)⟩,⟨Z1299,(R Z4979 u76 76),Z1299,Z1299⟩,⟨(R Z2211 u44 44),(R Z5607 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6431 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4282,Z7322,(R u79 Z656 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5106 u102 102),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2372,(R Z5745 u96 96),Z2372,Z2372⟩,⟨(R u63 Z3234 63),Z6659,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z6879,(R u65 Z63 65)⟩,⟨Z889,(R Z4636 u112 112),Z7659,Z889⟩,⟨Z1785,(R Z5368 u96 96),Z1785,Z1785⟩,⟨(R u49 Z2718 49),(R Z6011 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z275,Z3719,(R Z7040 u82 82),Z275⟩,⟨(R Z1153 u24 24),(R (R Z4869 u102 102) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1990,(R Z5528 u112 112),Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z6199 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z470,(R Z4034 u112 112),(R Z7215 u82 82),Z470⟩,⟨(R Z1337 u94 94),(R (R Z5002 u76 76) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5661 u96 96),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u116 Z3114 116),(R Z6476 u44 44),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z695,Z4340,(R Z7357 u44 44),Z695⟩,⟨(R Z1494 u94 94),Z5137,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2478 u40 40),(R (R Z5783 u112 112) u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),Z6721,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R Z6913 u82 82),(R u65 Z127 65)⟩,⟨(R u20 Z984 20),(R Z4736 u76 76),(R Z7695 u94 94),(R u20 Z984 20)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5404 u112 112),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2767,(R Z6058 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z7095,(R u15 Z308 15)⟩,⟨(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R Z4913 u76 76),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120)⟩,⟨Z2083,(R (R Z5556 u102 102) u120 120),Z2083,Z2083⟩,⟨Z2992,Z6234,Z2992,Z2992⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4092 u76 76),(R (R Z7238 u82 82) u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1375,Z1375⟩,⟨Z2339,(R Z5706 u120 120),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R Z6518 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4426 u96 96),(R Z7429 u44 44),(R u15 Z726 15)⟩,⟨Z1512,(R (R Z5161 u102 102) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R (R Z5815 u102 102) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z6818 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R (R Z4520 u96 96) u102 102),(R Z7587 u94 94),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5191 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z5867 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,(R Z6977 u44 44),(R u1 Z200 1)⟩,⟨Z1070,Z4785,(R Z7762 u44 44),Z1070⟩,⟨Z1880,(R Z5454 u96 96),Z1880,Z1880⟩,⟨(R u63 Z2814 63),Z6106,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3847,Z7135,(R u88 Z382 88)⟩,⟨Z1287,(R Z4965 u76 76),Z1287,Z1287⟩,⟨Z2142,(R Z5587 u96 96),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6330 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4186,(R Z7282 u82 82),(R Z589 u44 44)⟩,⟨(R u20 Z1405 20),Z5076,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2360,(R Z5730 u96 96),Z2360,Z2360⟩,⟨Z3214,(R Z6583 u44 44),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z6842,Z35⟩,⟨(R u15 Z768 15),(R Z4552 u96 96),(R (R Z7638 u44 44) u94 94),(R u15 Z768 15)⟩,⟨Z1734,Z5340,Z1734,Z1734⟩,⟨(R u116 Z2681 116),Z5966,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z249,Z3680,(R Z7011 u44 44),Z249⟩,⟨(R Z1098 u24 24),Z4848,(R Z7844 u44 44),(R Z1098 u24 24)⟩,⟨Z1932,Z5509,Z1932,Z1932⟩,⟨Z2912,(R Z6171 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7180 u82 82),(R u65 Z440 65)⟩,⟨Z1303,(R Z4983 u76 76),Z1303,Z1303⟩,⟨Z2218,(R Z5632 u106 106),Z2218,Z2218⟩,⟨(R u116 Z3099 116),(R Z6450 u94 94),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4298 u112 112),(R Z7332 u94 94),(R u79 Z660 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5114,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5749 u96 96) u112 112),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),(R Z6675 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,Z6895,(R u65 Z70 65)⟩,⟨Z935,(R (R Z4664 u106 106) u120 120),(R Z7673 u44 44),Z935⟩,⟨Z1791,(R Z5372 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6026,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z285,Z3739,(R Z7047 u82 82),Z285⟩,⟨(R u88 Z1159 88),(R Z4888 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2006 104),(R Z5534 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,(R Z6210 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z475,(R Z4062 u76 76),(R (R Z7222 u44 44) u82 82),Z475⟩,⟨Z1341,(R (R Z5006 u76 76) u96 96),Z1341,Z1341⟩,⟨Z2312,(R (R Z5673 u102 102) u106 106),Z2312,Z2312⟩,⟨Z3120,Z6492,Z3120,Z3120⟩⟩,⟨⟨Z704,(R Z4356 u112 112),Z7375,Z704⟩,⟨Z1499,(R Z5142 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2512 49),(R (R Z5797 u102 102) u106 106),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3260 127),Z6729,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z139,Z3595,(R Z6927 u44 44),Z139⟩,⟨Z1023,(R (R Z4740 u76 76) u96 96),(R (R Z7718 u44 44) u94 94),Z1023⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5414 u112 112),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2775,Z6067,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7106,(R u15 Z320 15)⟩,⟨Z1248,(R Z4919 u76 76),Z1248,Z1248⟩,⟨Z2096,(R Z5562 u112 112),Z2096,Z2096⟩,⟨Z3004,Z6254,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4112 u76 76) u120 120),(R (R Z7244 u82 82) u94 94),(R u15 Z513 15)⟩,⟨Z1388,(R (R Z5027 u76 76) u102 102),Z1388,Z1388⟩,⟨Z2343,(R (R Z5713 u96 96) u112 112),Z2343,Z2343⟩,⟨Z3186,(R Z6530 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z731 15),Z4450,(R Z7442 u94 94),(R u15 Z731 15)⟩,⟨Z1516,(R Z5168 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R (R Z5832 u112 112) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z6760 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z6824 u44 44),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R (R Z4527 u96 96) u106 106),(R Z7592 u44 44),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),Z5327,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2608 49),(R Z5872 u120 120),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3644,(R Z6984 u94 94),(R u1 Z213 1)⟩,⟨Z1075,Z4814,(R Z7782 u44 44),Z1075⟩,⟨Z1896,(R Z5458 u96 96),Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z6127 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3858,(R Z7158 u44 44),(R u88 Z393 88)⟩,⟨Z1291,(R Z4969 u76 76),Z1291,Z1291⟩,⟨Z2146,Z5597,Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R Z6406 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4262,(R Z7288 u82 82),(R u15 Z621 15)⟩,⟨(R u20 Z1409 20),Z5087,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2364,(R (R (R Z5734 u96 96) u106 106) u112 112),Z2364,Z2364⟩,⟨Z3224,(R Z6610 u44 44),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z6847,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4598 u102 102),Z7644,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5354 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R u116 (R Z2696 u84 84) 116) u120 120),Z5984,(R (R u116 (R Z2696 u84 84) 116) u120 120),(R (R u116 (R Z2696 u84 84) 116) u120 120)⟩⟩,⟨⟨Z262,Z3697,(R Z7022 u44 44),Z262⟩,⟨Z1112,(R (R Z4855 u96 96) u112 112),Z1112,Z1112⟩,⟨Z1942,Z5516,Z1942,Z1942⟩,⟨(R u49 Z2930 49),(R Z6186 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3939 u102 102),(R Z7187 u82 82),(R u65 Z449 65)⟩,⟨Z1307,(R Z4989 u76 76),Z1307,Z1307⟩,⟨Z2236,(R Z5643 u112 112),Z2236,Z2236⟩,⟨(R u116 Z3106 116),Z6456,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z683,Z4310,Z7341,Z683⟩,⟨Z1464,Z5125,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5754 u102 102) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6687 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R Z6901 u82 82),(R u1 Z92 1)⟩,⟨Z961,(R Z4698 u120 120),(R Z7680 u44 44),Z961⟩,⟨Z1808,(R (R Z5386 u102 102) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6034 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3749,(R Z7057 u94 94),(R Z295 u102 102)⟩,⟨Z1168,(R Z4900 u112 112),Z1168,Z1168⟩,⟨(R u104 Z2013 104),(R (R Z5539 u96 96) u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2981,(R (R Z6216 u44 44) u82 82),Z2981,Z2981⟩⟩,⟨⟨Z483,(R Z4072 u76 76),(R Z7228 u82 82),Z483⟩,⟨Z1355,(R (R Z5010 u76 76) u96 96),Z1355,Z1355⟩,⟨Z2318,(R Z5679 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6499 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,Z4374,(R Z7391 u44 44),Z712⟩,⟨Z1504,(R Z5146 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2524 49),(R (R Z5801 u102 102) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z6737 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3603,Z6936,(R u20 Z155 20)⟩,⟨Z1044,(R Z4746 u76 76),(R Z7728 u94 94),Z1044⟩,⟨(R u104 Z1855 104),(R Z5422 u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2779,Z6079,Z2779,Z2779⟩⟩,⟨⟨(R u79 Z335 79),Z3814,Z7110,(R u79 Z335 79)⟩,⟨Z1260,(R (R Z4941 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2107,(R (R Z5569 u106 106) u120 120),Z2107,Z2107⟩,⟨Z3013,Z6270,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z531 15),Z4138,(R Z7251 u82 82),(R u15 Z531 15)⟩,⟨Z1393,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1393,Z1393⟩,⟨Z2348,(R (R Z5717 u96 96) u102 102),Z2348,Z2348⟩,⟨Z3194,Z6546,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),Z4466,Z7466,(R u15 Z737 15)⟩,⟨Z1520,(R Z5173 u106 106),Z1520,Z1520⟩,⟨Z2541,(R (R Z5839 u106 106) u112 112),Z2541,Z2541⟩,⟨Z3322,Z6769,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z6829 u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z4536 u96 96),(R Z7600 u44 44),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z5935 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z6993,(R u65 Z227 65)⟩,⟨Z1083,(R Z4819 u106 106),(R Z7810 u44 44),Z1083⟩,⟨(R Z1918 u102 102),(R Z5462 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6139,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3864,(R Z7163 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1295,(R (R Z4975 u76 76) u112 112),Z1295,Z1295⟩,⟨Z2156,(R (R Z5601 u96 96) u106 106),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6412,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4274,Z7299,(R u79 Z645 79)⟩,⟨Z1413,(R Z5093 u102 102),Z1413,Z1413⟩,⟨Z2368,(R (R Z5739 u96 96) u112 112),Z2368,Z2368⟩,⟨(R Z3228 u94 94),(R Z6654 u44 44),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z6873,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4612 u102 102) u120 120),Z7650,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5363 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,Z5999,Z2700,Z2700⟩⟩,⟨⟨Z270,Z3706,(R Z7030 u44 44),Z270⟩,⟨Z1141,(R Z4859 u102 102),Z1141,Z1141⟩,⟨(R Z1946 u40 40),Z5520,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6194 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,Z3988,(R Z7193 u82 82),Z460⟩,⟨Z1324,(R (R Z4993 u76 76) u102 102),Z1324,Z1324⟩,⟨Z2241,(R Z5655 u96 96),Z2241,Z2241⟩,⟨Z3110,Z6472,Z3110,Z3110⟩⟩,⟨⟨Z690,(R Z4326 u96 96),(R Z7349 u94 94),Z690⟩,⟨Z1473,(R Z5131 u106 106),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5764 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6714 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R Z6907 u82 82),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R Z4718 u112 112),Z7687,(R Z967 u84 84)⟩,⟨Z1814,(R Z5393 u112 112),Z1814,Z1814⟩,⟨Z2753,Z6043,Z2753,Z2753⟩⟩,⟨⟨(R Z299 u102 102),Z3760,Z7064,(R Z299 u102 102)⟩,⟨(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R Z4909 u76 76),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5547 u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2988,(R Z6227 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z502,(R (R Z4080 u76 76) u96 96),(R (R Z7233 u44 44) u82 82),Z502⟩,⟨Z1367,(R (R Z5017 u76 76) u112 112),Z1367,Z1367⟩,⟨Z2328,(R Z5692 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6511 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4395 u106 106),Z7421,(R Z720 u94 94)⟩,⟨Z1508,(R Z5154 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2528 113),(R Z5810 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6747,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3615,Z6942,(R u20 Z161 20)⟩,⟨Z1051,(R Z4750 u76 76),Z7744,Z1051⟩,⟨Z1859,Z5430,Z1859,Z1859⟩,⟨(R Z2801 u120 120),Z6086,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3827,Z7116,(R u79 Z344 79)⟩,⟨Z1267,(R (R Z4949 u76 76) u120 120),Z1267,Z1267⟩,⟨Z2122,(R Z5577 u112 112),Z2122,Z2122⟩,⟨(R Z3017 u106 106),Z6278,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4154 u102 102),(R Z7256 u82 82),(R u79 Z556 79)⟩,⟨Z1397,(R (R Z5047 u76 76) u112 112),Z1397,Z1397⟩,⟨Z2352,(R (R (R Z5721 u96 96) u102 102) u112 112),Z2352,Z2352⟩,⟨Z3198,(R Z6552 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),(R Z4486 u106 106),(R Z7567 u94 94),(R u79 Z742 79)⟩,⟨Z1526,(R Z5177 u106 106),Z1526,Z1526⟩,⟨(R u49 Z2549 49),(R (R Z5848 u106 106) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6781,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z6808,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R Z4517 u96 96) u102 102),(R Z7578 u94 94),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5188 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z5863 u112 112) u120 120),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3620,Z6972,(R (R Z192 u76 76) u84 84)⟩,⟨Z1059,(R Z4761 u106 106),Z7758,Z1059⟩,⟨(R u116 Z1864 116),(R Z5447 u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2806,(R Z6102 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3832,Z7131,(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,(R (R Z4957 u76 76) u102 102),Z1283,Z1283⟩,⟨(R Z2134 u106 106),(R Z5583 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6306 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z586,(R Z4176 u112 112),(R Z7270 u82 82),Z586⟩,⟨(R u20 Z1402 20),(R (R Z5055 u76 76) u120 120),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2357,(R Z5727 u96 96),Z2357,Z2357⟩,⟨Z3208,Z6571,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z6837 u94 94),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R Z4545 u96 96),(R Z7634 u94 94),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5336 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z5962 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,Z7000,(R u65 Z239 65)⟩,⟨Z1094,Z4839,(R Z7836 u44 44),Z1094⟩,⟨Z1929,(R (R Z5503 u112 112) u120 120),Z1929,Z1929⟩,⟨(R (R Z2883 u24 24) u40 40),Z6155,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3878,(R Z7173 u82 82),(R u1 Z426 1)⟩,⟨Z1300,(R (R Z4980 u76 76) u96 96),Z1300,Z1300⟩,⟨(R Z2212 u44 44),(R (R Z5618 u102 102) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6432 u44 44),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z657 79),Z4284,Z7324,(R u79 Z657 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5108 u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2384,(R Z5746 u96 96),Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z6667,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,Z6889,(R u65 Z65 65)⟩,⟨Z917,(R Z4654 u106 106),(R Z7662 u44 44),Z917⟩,⟨Z1787,(R (R Z5369 u96 96) u112 112),Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R Z6012 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z276,Z3722,(R Z7041 u82 82),Z276⟩,⟨(R Z1154 u24 24),(R (R Z4872 u102 102) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2001 u40 40),Z5531,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R Z6200 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,(R Z4036 u112 112),(R (R Z7216 u82 82) u94 94),Z471⟩,⟨(R Z1338 u82 82),(R (R (R Z5003 u76 76) u96 96) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5662 u96 96),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u116 Z3115 116),Z6486,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z696,(R Z4342 u106 106),Z7360,Z696⟩,⟨(R Z1495 u94 94),(R (R Z5139 u96 96) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5785 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),Z6723,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R Z6915 u82 82),(R u65 Z128 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R Z4737 u76 76),(R Z7696 u94 94),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u104 Z1845 104),(R Z5408 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2768,(R Z6059 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R Z7096 u94 94),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z4914 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2084,(R Z5557 u102 102),Z2084,Z2084⟩,⟨Z2995,Z6242,Z2995,Z2995⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4106 u76 76) u112 112),(R (R Z7240 u82 82) u94 94),(R Z510 u106 106)⟩,⟨Z1376,(R (R Z5024 u76 76) u102 102),Z1376,Z1376⟩,⟨Z2340,Z5707,Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R Z6519 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4428 u96 96),Z7432,(R u15 Z727 15)⟩,⟨Z1513,(R (R Z5162 u102 102) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2533 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R Z6754 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z6819,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z4522 u96 96),Z7588,(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),Z5192,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R (R Z5869 u112 112) u120 120),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3639,Z6978,(R u1 Z201 1)⟩,⟨Z1071,(R Z4788 u96 96),Z7764,Z1071⟩,⟨Z1892,(R (R Z5455 u96 96) u102 102),Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6123,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3848,Z7136,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1288,(R Z4966 u76 76),Z1288,Z1288⟩,⟨Z2143,(R Z5589 u102 102),Z2143,Z2143⟩,⟨(R u127 Z3049 127),Z6334,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4254,(R (R Z7283 u44 44) u82 82),(R Z590 u44 44)⟩,⟨Z1406,(R Z5077 u96 96),Z1406,Z1406⟩,⟨Z2361,(R Z5731 u96 96),Z2361,Z2361⟩,⟨Z3215,Z6587,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R Z6843 u44 44),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z4576 u112 112),(R Z7639 u94 94),(R u79 Z786 79)⟩,⟨Z1735,(R Z5341 u96 96),Z1735,Z1735⟩,⟨(R u116 Z2687 116),Z5967,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z251,Z3682,Z7012,Z251⟩,⟨(R Z1100 u24 24),(R (R Z4850 u96 96) u102 102),(R Z7845 u44 44),(R Z1100 u24 24)⟩,⟨Z1933,(R Z5510 u96 96),Z1933,Z1933⟩,⟨(R u49 Z2920 49),(R Z6174 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R (R Z7183 u44 44) u82 82),(R u65 Z441 65)⟩,⟨Z1304,(R (R Z4984 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2219,(R (R Z5634 u106 106) u112 112),Z2219,Z2219⟩,⟨Z3100,(R Z6452 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z669,(R Z4300 u112 112),Z7333,Z669⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z5750 u96 96) u120 120),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3239 63),(R Z6682 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3528,(R Z6896 u44 44),(R Z87 u82 82)⟩,⟨Z937,(R Z4670 u106 106),Z7674,Z937⟩,⟨Z1796,(R Z5378 u112 112),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6027,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z287,Z3742,(R (R Z7048 u44 44) u82 82),Z287⟩,⟨(R u88 Z1161 88),(R Z4890 u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2007 104),(R (R Z5535 u96 96) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2968,(R Z6212 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z478,(R Z4064 u76 76),(R Z7223 u82 82),Z478⟩,⟨Z1343,(R (R Z5007 u76 76) u96 96),Z1343,Z1343⟩,⟨Z2313,(R (R Z5676 u102 102) u112 112),Z2313,Z2313⟩,⟨Z3124,(R Z6494 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z706,(R Z4358 u120 120),Z7387,Z706⟩,⟨Z1501,(R Z5143 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2514 49),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z6731 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z6930,Z141⟩,⟨Z1025,(R (R Z4742 u76 76) u102 102),(R (R Z7723 u44 44) u94 94),Z1025⟩,⟨(R u104 Z1851 104),Z5418,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2776,Z6070,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z328 79),Z3792,(R Z7107 u94 94),(R u79 Z328 79)⟩,⟨Z1256,(R Z4920 u76 76),Z1256,Z1256⟩,⟨Z2102,(R Z5566 u106 106),Z2102,Z2102⟩,⟨Z3006,Z6255,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z517 15),Z4126,(R (R Z7246 u82 82) u94 94),(R u15 Z517 15)⟩,⟨Z1389,(R (R Z5028 u76 76) u102 102),Z1389,Z1389⟩,⟨Z2344,(R (R Z5714 u96 96) u120 120),Z2344,Z2344⟩,⟨Z3188,(R Z6532 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),(R Z4454 u112 112),Z7445,(R u15 Z732 15)⟩,⟨Z1517,Z5170,Z1517,Z1517⟩,⟨(R u113 Z2537 113),(R Z5833 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z6762 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z6825,(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R (R Z4528 u96 96) u106 106),Z7593,(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),Z5328,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),Z5875,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3645,(R (R Z6987 u44 44) u94 94),(R u65 Z221 65)⟩,⟨Z1076,(R Z4815 u96 96),(R Z7789 u44 44),Z1076⟩,⟨Z1897,(R Z5459 u96 96),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6130,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3860,Z7159,(R u104 Z394 104)⟩,⟨Z1292,(R (R Z4970 u76 76) u102 102),Z1292,Z1292⟩,⟨Z2153,(R Z5598 u96 96),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6408 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4266,(R Z7289 u82 82),(R u15 Z622 15)⟩,⟨Z1410,Z5088,Z1410,Z1410⟩,⟨Z2365,(R (R (R Z5735 u96 96) u106 106) u120 120),Z2365,Z2365⟩,⟨(R Z3225 u94 94),(R Z6611 u44 44),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R Z6858 u44 44),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4606 u102 102) u112 112),Z7646,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5356 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u116 (R Z2697 u84 84) 116),Z5990,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩⟩,⟨⟨Z263,Z3699,Z7026,Z263⟩,⟨(R u88 Z1118 88),(R (R Z4856 u96 96) u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z1943,(R Z5517 u112 112),Z1943,Z1943⟩,⟨(R u49 Z2932 49),(R Z6188 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3959 u112 112),(R Z7190 u82 82),(R u65 Z450 65)⟩,⟨Z1308,(R Z4990 u76 76),Z1308,Z1308⟩,⟨Z2237,(R (R Z5647 u112 112) u120 120),Z2237,Z2237⟩,⟨Z3107,Z6460,Z3107,Z3107⟩⟩,⟨⟨Z685,Z4314,Z7342,Z685⟩,⟨Z1465,(R Z5127 u96 96),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5756 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6688 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,(R Z6902 u82 82),(R u1 Z100 1)⟩,⟨Z962,Z4706,(R Z7681 u44 44),Z962⟩,⟨Z1809,(R (R Z5387 u102 102) u120 120),Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6035 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3756,Z7058,(R Z296 u102 102)⟩,⟨Z1181,(R Z4905 u76 76),Z1181,Z1181⟩,⟨Z2029,(R Z5540 u96 96),Z2029,Z2029⟩,⟨Z2984,(R Z6218 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z484,(R (R Z4077 u76 76) u96 96),(R Z7229 u82 82),Z484⟩,⟨Z1356,(R (R Z5011 u76 76) u96 96),Z1356,Z1356⟩,⟨Z2319,(R Z5683 u112 112),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6502 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,(R Z4378 u96 96),Z7394,Z715⟩,⟨Z1505,(R Z5147 u96 96),Z1505,Z1505⟩,⟨(R u113 Z2525 113),(R Z5802 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6738,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3604,Z6937,(R u20 Z158 20)⟩,⟨Z1045,(R (R Z4747 u76 76) u112 112),(R Z7729 u94 94),Z1045⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5424 u106 106),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2788,(R Z6082 u44 44),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7112,(R u79 Z340 79)⟩,⟨Z1262,(R (R Z4943 u76 76) u102 102),Z1262,Z1262⟩,⟨Z2108,(R Z5570 u106 106),Z2108,Z2108⟩,⟨(R Z3014 u106 106),(R Z6274 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4142,(R (R Z7252 u44 44) u82 82),(R u79 Z550 79)⟩,⟨Z1394,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1394,Z1394⟩,⟨Z2349,(R (R (R Z5718 u96 96) u102 102) u106 106),Z2349,Z2349⟩,⟨Z3195,Z6547,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z738 15),(R Z4470 u96 96),(R Z7479 u44 44),(R u15 Z738 15)⟩,⟨Z1521,(R (R Z5174 u106 106) u112 112),Z1521,Z1521⟩,⟨(R u49 Z2546 49),(R Z5842 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z6774 u44 44),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z6831 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z4538 u96 96) u112 112),(R Z7623 u44 44),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5332,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5955,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,Z6995,(R u65 Z232 65)⟩,⟨Z1084,(R Z4822 u112 112),Z7813,Z1084⟩,⟨(R Z1919 u102 102),(R Z5463 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2855 u120 120),Z6147,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z406,Z3866,(R Z7165 u44 44),Z406⟩,⟨Z1296,(R (R Z4976 u76 76) u120 120),Z1296,Z1296⟩,⟨(R Z2162 u44 44),(R (R Z5604 u96 96) u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3071,Z6419,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4276,Z7303,(R u79 Z646 79)⟩,⟨(R u20 Z1414 20),Z5102,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2369,(R (R Z5740 u96 96) u120 120),Z2369,Z2369⟩,⟨(R Z3229 u94 94),(R Z6655 u44 44),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R Z6874 u44 44),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4614 u102 102),Z7651,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z5364 u96 96) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6006,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z271,Z3710,Z7032,Z271⟩,⟨Z1142,(R Z4861 u106 106),Z1142,Z1142⟩,⟨(R Z1948 u40 40),(R Z5521 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6195 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z463,Z3992,(R (R Z7197 u44 44) u82 82),Z463⟩,⟨Z1330,(R (R Z4995 u76 76) u106 106),Z1330,Z1330⟩,⟨Z2276,(R (R Z5656 u96 96) u106 106),Z2276,Z2276⟩,⟨(R u116 Z3111 116),(R Z6473 u44 44),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z691,(R Z4328 u96 96),(R Z7351 u94 94),Z691⟩,⟨Z1490,(R Z5134 u112 112),Z1490,Z1490⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5770 u106 106) u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z6716,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,(R Z6908 u82 82),(R u65 Z117 65)⟩,⟨(R u20 Z972 20),(R Z4720 u112 112),(R Z7689 u94 94),(R u20 Z972 20)⟩,⟨Z1815,(R (R Z5399 u106 106) u112 112),Z1815,Z1815⟩,⟨Z2755,Z6050,Z2755,Z2755⟩⟩,⟨⟨Z300,Z3761,Z7066,Z300⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R Z4910 u76 76) u96 96),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z5552 u102 102) u106 106),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z2989,(R Z6230 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),(R Z4084 u76 76),(R Z7234 u82 82),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z5018 u76 76) u120 120),Z1369,Z1369⟩,⟨Z2329,(R Z5698 u112 112),Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4410 u120 120),(R Z7423 u94 94),(R Z721 u94 94)⟩,⟨Z1509,(R (R Z5158 u102 102) u106 106),Z1509,Z1509⟩,⟨(R u113 Z2529 113),(R (R (R Z5811 u102 102) u112 112) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z6749 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3616,Z6944,(R (R Z188 u76 76) u84 84)⟩,⟨Z1052,Z4754,Z7746,Z1052⟩,⟨(R u116 Z1860 116),Z5431,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6087,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,Z7117,(R u79 Z346 79)⟩,⟨Z1268,(R Z4950 u76 76),Z1268,Z1268⟩,⟨Z2125,(R Z5578 u120 120),Z2125,Z2125⟩,⟨Z3018,Z6279,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R Z4162 u106 106),(R (R Z7260 u44 44) u82 82),(R u79 Z557 79)⟩,⟨Z1398,(R (R (R Z5051 u76 76) u112 112) u120 120),Z1398,Z1398⟩,⟨Z2353,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2353,Z2353⟩,⟨Z3199,Z6555,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),(R Z4498 u112 112),Z7568,(R u79 Z743 79)⟩,⟨Z1553,(R Z5179 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2550 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z6782 u94 94),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,(R Z6813 u44 44),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z4518 u96 96) u102 102),(R (R Z7583 u44 44) u94 94),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5189 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R Z5864 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3632,Z6973,(R (R Z193 u76 76) u84 84)⟩,⟨Z1063,(R Z4764 u112 112),(R Z7759 u44 44),Z1063⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6103 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3842,(R Z7132 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R (R Z4959 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2135,(R Z5584 u120 120),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6311,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4178 u120 120),(R (R Z7278 u44 44) u82 82),(R Z587 u44 44)⟩,⟨(R u20 Z1403 20),(R Z5056 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2358,(R (R Z5728 u96 96) u112 112),Z2358,Z2358⟩,⟨Z3209,Z6579,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R Z6838 u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4547 u96 96),(R Z7635 u94 94),(R u15 Z766 15)⟩,⟨Z1712,(R Z5337 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z5963 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3670,(R Z7004 u44 44),Z244⟩,⟨Z1095,(R Z4840 u102 102),Z7838,Z1095⟩,⟨Z1930,(R Z5504 u112 112),Z1930,Z1930⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6163,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R (R Z7177 u82 82) u94 94),(R u65 Z434 65)⟩,⟨Z1301,(R Z4981 u76 76),Z1301,Z1301⟩,⟨(R Z2214 u44 44),(R (R Z5621 u102 102) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6443,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4286 u106 106),Z7328,(R u79 Z658 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5111 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z5747 u96 96) u112 112) u120 120),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3236 63),Z6670,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,Z6891,(R u65 Z66 65)⟩,⟨(R u20 Z922 20),(R (R Z4658 u106 106) u112 112),Z7663,(R u20 Z922 20)⟩,⟨Z1788,(R (R Z5370 u96 96) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6015,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z281,Z3733,(R (R Z7042 u82 82) u94 94),Z281⟩,⟨(R u88 Z1156 88),(R Z4875 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2002 u40 40),(R Z5532 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6202 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4046,(R Z7217 u82 82),Z472⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5004 u76 76) u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2295,(R Z5663 u102 102),Z2295,Z2295⟩,⟨Z3116,Z6490,Z3116,Z3116⟩⟩,⟨⟨Z697,Z4350,Z7361,Z697⟩,⟨(R Z1496 u94 94),(R Z5140 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),(R Z5787 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6726 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z6920,(R u65 Z129 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4738 u76 76),(R Z7708 u94 94),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u116 Z1847 116),(R (R Z5412 u112 112) u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2769,Z6062,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z314 15),Z3771,Z7097,(R u15 Z314 15)⟩,⟨Z1236,(R (R Z4917 u76 76) u112 112),Z1236,Z1236⟩,⟨Z2089,(R Z5558 u102 102),Z2089,Z2089⟩,⟨Z2998,Z6246,Z2998,Z2998⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4108 u76 76) u112 112),(R (R Z7242 u82 82) u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1381,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1381,Z1381⟩,⟨Z2341,(R (R Z5708 u96 96) u102 102),Z2341,Z2341⟩,⟨Z3175,(R Z6526 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R Z4434 u102 102),(R (R Z7439 u44 44) u94 94),(R u15 Z728 15)⟩,⟨Z1514,(R Z5163 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2534 113),(R Z5824 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z6758 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z6821,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z4524 u96 96),Z7589,(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),Z5313,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2606 49),(R (R Z5870 u112 112) u120 120),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,Z6980,(R u1 Z206 1)⟩,⟨Z1072,(R Z4795 u112 112),Z7765,Z1072⟩,⟨Z1893,(R Z5456 u96 96),Z1893,Z1893⟩,⟨(R u63 Z2824 63),Z6124,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3849,(R Z7140 u44 44),(R u88 Z391 88)⟩,⟨Z1289,(R Z4967 u76 76),Z1289,Z1289⟩,⟨Z2144,(R Z5591 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z6343,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4256,(R (R Z7285 u44 44) u82 82),(R Z591 u44 44)⟩,⟨Z1407,(R Z5079 u102 102),Z1407,Z1407⟩,⟨Z2362,(R (R Z5732 u96 96) u106 106),Z2362,Z2362⟩,⟨Z3217,Z6595,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,Z6844,(R u1 Z37 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4592 u102 102),(R Z7641 u94 94),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1736,(R Z5348 u112 112),Z1736,Z1736⟩,⟨(R (R u116 Z2694 116) u120 120),Z5979,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z260,Z3684,Z7014,Z260⟩,⟨(R u88 Z1105 88),(R (R Z4852 u96 96) u106 106),(R Z7848 u44 44),(R u88 Z1105 88)⟩,⟨Z1934,(R Z5512 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z6182 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z7184 u82 82),(R u65 Z446 65)⟩,⟨Z1305,(R (R Z4987 u76 76) u112 112),Z1305,Z1305⟩,⟨Z2224,(R Z5636 u106 106),Z2224,Z2224⟩,⟨Z3101,Z6454,Z3101,Z3101⟩⟩,⟨⟨Z671,(R Z4302 u120 120),(R Z7338 u44 44),Z671⟩,⟨Z1452,(R Z5116 u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5751 u96 96) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6683 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z6899,Z88⟩,⟨Z943,(R Z4680 u112 112),Z7677,Z943⟩,⟨Z1799,(R Z5382 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z6028,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z290,Z3745,(R Z7052 u82 82),Z290⟩,⟨(R u88 Z1162 88),(R Z4894 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2009 104),(R Z5537 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,(R (R Z6214 u44 44) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z480,(R Z4066 u76 76),(R Z7226 u82 82),Z480⟩,⟨Z1345,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1345,Z1345⟩,⟨Z2316,(R (R Z5677 u102 102) u120 120),Z2316,Z2316⟩,⟨(R u63 Z3127 63),(R Z6495 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,Z4362,(R Z7388 u44 44),Z708⟩,⟨Z1502,(R (R Z5144 u96 96) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2515 49),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6732,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3598,Z6934,(R u20 Z147 20)⟩,⟨Z1037,(R Z4743 u76 76),(R (R Z7725 u44 44) u94 94),Z1037⟩,⟨(R u116 Z1852 116),Z5419,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2777,Z6071,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z331 79),Z3810,Z7108,(R u79 Z331 79)⟩,⟨Z1257,(R Z4938 u76 76),Z1257,Z1257⟩,⟨Z2104,(R Z5567 u106 106),Z2104,Z2104⟩,⟨Z3009,Z6258,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z518 15),Z4130,(R (R Z7247 u82 82) u94 94),(R u15 Z518 15)⟩,⟨Z1390,(R (R Z5032 u76 76) u112 112),Z1390,Z1390⟩,⟨Z2345,(R Z5715 u96 96),Z2345,Z2345⟩,⟨Z3190,Z6535,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z734 15),(R Z4456 u112 112),Z7451,(R u15 Z734 15)⟩,⟨Z1518,Z5171,Z1518,Z1518⟩,⟨(R u113 Z2538 113),(R Z5834 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z6763 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,Z6827,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4532 u96 96),Z7595,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5329 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z5879,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3647,(R Z6988 u94 94),(R u65 Z225 65)⟩,⟨Z1081,Z4816,(R Z7790 u44 44),Z1081⟩,⟨Z1911,(R (R Z5460 u96 96) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3861,Z7161,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1293,(R (R Z4972 u76 76) u106 106),Z1293,Z1293⟩,⟨Z2154,(R (R Z5599 u96 96) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6410,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4270 u96 96),(R Z7292 u82 82),(R u15 Z631 15)⟩,⟨(R u20 Z1411 20),Z5090,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2366,(R (R Z5736 u96 96) u106 106),Z2366,Z2366⟩,⟨(R Z3226 u94 94),Z6615,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z6861,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4608 u102 102) u112 112),(R Z7647 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1761 u102 102),(R Z5359 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u120 120),Z5991,(R (R u116 (R Z2698 u84 84) 116) u120 120),(R (R u116 (R Z2698 u84 84) 116) u120 120)⟩⟩,⟨⟨Z267,Z3703,(R Z7027 u44 44),Z267⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4857 u96 96),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1944,(R Z5518 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2940 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3976 u76 76),(R (R Z7191 u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1317,(R (R Z4991 u76 76) u96 96),Z1317,Z1317⟩,⟨Z2238,(R Z5653 u96 96),Z2238,Z2238⟩,⟨(R u116 Z3108 116),Z6462,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z688,Z4318,(R Z7343 u94 94),Z688⟩,⟨Z1470,(R Z5129 u102 102),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5757 u102 102) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6695,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R Z6905 u82 82),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R (R Z4710 u112 112) u120 120),Z7683,(R Z965 u84 84)⟩,⟨Z1812,(R Z5388 u102 102),Z1812,Z1812⟩,⟨(R u113 Z2745 113),Z6038,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3758,Z7062,(R Z297 u102 102)⟩,⟨(R u88 Z1211 88),(R Z4906 u76 76),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u104 Z2063 104),(R Z5541 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2986,(R Z6219 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z485,(R (R Z4078 u76 76) u96 96),(R Z7230 u82 82),Z485⟩,⟨Z1364,(R (R Z5012 u76 76) u102 102),Z1364,Z1364⟩,⟨Z2326,Z5686,Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z6503 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4380 u96 96),Z7411,(R Z718 u94 94)⟩,⟨Z1506,(R Z5148 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R (R Z5803 u102 102) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6742,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z6938,Z159⟩,⟨Z1046,(R (R Z4748 u76 76) u120 120),(R Z7736 u44 44),Z1046⟩,⟨(R u104 Z1857 104),Z5426,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2797,(R Z6083 u44 44),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7113 u44 44),(R u79 Z341 79)⟩,⟨Z1264,(R (R Z4945 u76 76) u106 106),Z1264,Z1264⟩,⟨Z2109,(R Z5571 u106 106),Z2109,Z2109⟩,⟨(R Z3015 u106 106),(R Z6275 u44 44),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4146 u96 96),(R Z7253 u82 82),(R u79 Z551 79)⟩,⟨Z1395,(R (R Z5040 u76 76) u106 106),Z1395,Z1395⟩,⟨Z2350,(R (R Z5719 u96 96) u102 102),Z2350,Z2350⟩,⟨Z3196,(R Z6550 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z739 15),(R Z4472 u96 96),(R Z7481 u44 44),(R u15 Z739 15)⟩,⟨Z1522,(R (R Z5175 u106 106) u120 120),Z1522,Z1522⟩,⟨(R u49 Z2547 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z6777,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z6833 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R Z4540 u96 96) u112 112),(R Z7626 u44 44),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5333 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5958,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,(R Z6996 u44 44),(R u65 Z233 65)⟩,⟨Z1085,(R Z4823 u120 120),Z7817,Z1085⟩,⟨(R Z1920 u102 102),(R (R Z5474 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6150 u44 44),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7166 u44 44),(R u1 Z414 1)⟩,⟨Z1297,(R Z4977 u76 76),Z1297,Z1297⟩,⟨Z2189,(R (R Z5605 u96 96) u120 120),Z2189,Z2189⟩,⟨(R (R Z3092 u44 44) u52 52),Z6428,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4278 u102 102),Z7305,(R u79 Z647 79)⟩,⟨Z1424,Z5103,Z1424,Z1424⟩,⟨Z2370,(R (R Z5743 u96 96) u112 112),Z2370,Z2370⟩,⟨(R u63 Z3232 63),(R Z6656 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z6876 u44 44),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4618 u102 102),(R Z7655 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,(R Z5365 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6007,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z272,Z3716,Z7036,Z272⟩,⟨Z1145,(R Z4864 u112 112),Z1145,Z1145⟩,⟨(R Z1950 u40 40),(R Z5523 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6196 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,Z4002,(R Z7198 u82 82),Z465⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5000 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5659 u96 96) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u116 Z3112 116),(R Z6474 u44 44),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z693,(R Z4334 u102 102),(R Z7352 u94 94),Z693⟩,⟨Z1491,(R Z5135 u120 120),Z1491,Z1491⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5775 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),Z6719,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R Z6909 u82 82),(R u65 Z118 65)⟩,⟨(R u20 Z973 20),(R Z4733 u76 76),(R (R Z7692 u44 44) u94 94),(R u20 Z973 20)⟩,⟨Z1818,(R (R Z5400 u106 106) u120 120),Z1818,Z1818⟩,⟨Z2764,Z6051,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z302 15),Z3762,Z7067,(R u15 Z302 15)⟩,⟨(R (R (R u88 Z1232 88) u96 96) u120 120),(R Z4911 u76 76),(R (R (R u88 Z1232 88) u96 96) u120 120),(R (R (R u88 Z1232 88) u96 96) u120 120)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R Z5554 u102 102),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,⟨Z2990,(R Z6231 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4086 u76 76) u102 102),(R Z7236 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,(R Z5020 u76 76),Z1370,Z1370⟩,⟨Z2330,(R (R Z5702 u112 112) u120 120),Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R (R Z6515 u44 44) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4419,Z7424,(R Z722 u94 94)⟩,⟨Z1510,(R Z5159 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R (R Z5812 u102 102) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z6751 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3617,Z6961,(R Z189 u76 76)⟩,⟨Z1053,Z4756,Z7747,Z1053⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5432 u96 96),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6094,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z353,Z3829,(R (R Z7123 u44 44) u94 94),Z353⟩,⟨Z1273,(R Z4951 u76 76),Z1273,Z1273⟩,⟨(R Z2130 u106 106),Z5580,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3019 63),Z6286,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4170,(R Z7263 u82 82),(R Z562 u76 76)⟩,⟨(R u20 Z1399 20),(R (R Z5052 u76 76) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2354,(R (R Z5723 u96 96) u102 102),Z2354,Z2354⟩,⟨Z3200,Z6562,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R Z4502 u120 120),Z7569,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5183 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z5852 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z6788 u44 44),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34482 ok34482)
