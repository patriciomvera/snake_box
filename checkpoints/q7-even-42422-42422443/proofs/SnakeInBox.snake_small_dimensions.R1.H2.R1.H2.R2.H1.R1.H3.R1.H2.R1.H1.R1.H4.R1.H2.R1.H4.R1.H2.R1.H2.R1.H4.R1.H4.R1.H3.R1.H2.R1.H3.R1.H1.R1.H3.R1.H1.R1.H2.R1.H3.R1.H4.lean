import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s31732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 909808495837659156) (lf 57349)) (node (lf 319523) (lf 119852807553048) (lf 319523) (lf 319523)) (node (lf 120960038027460) (lf 9298140896832749518900) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936103172049240116) (lf 107759388057668) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 79791760605869320014209030) (lf 100059182333987) (lf 1044942872669356074) (lf 79791760605869320014209030)) (node (lf 33538661834773) (lf 783712100156768284) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 7748299118475156291592) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 1135024766928781398) (lf 8560181064089500958776) (lf 5570453523)) (node (lf 137451705688242) (lf 810743593928343592) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843423) (lf 127556167467103) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 990910674404868104) (lf 3490073) (lf 3490073))) (node (node (lf 14698373275) (lf 8264952072126085890064) (lf 990910678431400004) (lf 14698373275)) (node (lf 127008023060679) (lf 1135030259721961512) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 122605479493652) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342661) (lf 118761349333004) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3539327) (lf 828753594659717158) (lf 1597575)) (node (lf 126455515504774) (lf 864790088797028376) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465225) (lf 927853685638807606) (lf 5436465225) (lf 5436465225)) (node (lf 8658034793) (lf 1044946171204460618) (lf 8658034793) (lf 8658034793))) (node (node (lf 5033517067) (lf 138546786926627) (lf 828760191998033970) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 783712105122873372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 8265069196502723313736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067553) (lf 1044909887320309768) (lf 8658067553) (lf 8658067553))) (node (node (lf 3556974613) (lf 981863889643962384) (lf 990893080339775544) (lf 3556974613)) (node (lf 1564735) (lf 1008905279020367912) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 122604674187272) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 828753594659684364) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 7600923328666862616592) (lf 1044946171204337738) (lf 990879889489084564)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501029) (lf 122609640030250) (lf 8389501029) (lf 8389501029)) (node (lf 3178833) (lf 828743699055067156) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 107212852920344) (lf 972885282792177702) (lf 13221666949)) (node (lf 25841409253391) (lf 900825483422728216) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 918844287629197370) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315739) (lf 1044950569250971730) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 981891933365026870) (lf 891810590002561074) (lf 5301739535)) (node (lf 35737953558553) (lf 918836589034422300) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1008923977966157910) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7748461248061741924360) (lf 3227907) (lf 3227907))) (node (node (lf 3691175955) (lf 9297861653864642740240) (lf 111057922768956) (lf 3691175955)) (node (lf 11806492703664705568800) (lf 1008908577555300392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 115461539381260) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 1044932977064558604) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 1135019265948090384) (lf 8560280157574954451026) (lf 1319063)) (node (lf 972888033719779464) (lf 8264961099116549947444) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976937) (lf 1044936275599810616) (lf 7449976937) (lf 7449976937)) (node (lf 3440993) (lf 8560090972305744085012) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 85766403588124) (lf 909828284765110314) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 13691191320) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 761925) (lf 7600959383852160712768) (lf 761925) (lf 761925)) (node (lf 17181942010) (lf 828737101985054728) (lf 17181942010) (lf 17181942010))) (node (node (lf 18143082815497) (lf 1135014321366990912) (lf 101160438956088) (lf 18143082815497)) (node (lf 105565532897460) (lf 981896879422521372) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766813) (lf 9298167932724164952142) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 972885280778911752) (lf 3293453) (lf 3293453))) (node (node (lf 10330428900450345598984) (lf 7379481334988652527632) (lf 972886384317087812) (lf 10330428900450345598984)) (node (lf 112713432342661) (lf 113263388508200) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831)) (node (lf 3244349) (lf 118760409694220) (lf 3244349) (lf 3244349))) (node (node (lf 2214830097) (lf 783712100156669976) (lf 2214830097) (lf 2214830097)) (node (lf 120410282221707) (lf 900818889574252596) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255332403) (lf 891820484734795844) (lf 8255332403) (lf 8255332403)) (node (lf 3178861) (lf 81371108704276) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 548869) (lf 3473785) (lf 1044916484390387732) (lf 548869)) (node (lf 1876149) (lf 810743593928343576) (lf 1876149) (lf 1876149)) (node (lf 44535523106831) (lf 7084387493895012302902) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 945864779774967878) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174032212100) (lf 105557411561507) (lf 111056043720746) (lf 79174032212100)) (node (lf 3825639445) (lf 864776894657396764) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061472918) (lf 981890279936835648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 747672307753074696) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1135030264486920288) (lf 945857082321141816) (lf 14161191059)) (node (lf 35738222026781) (lf 112161863352360) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 1004411577682149384) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 1044909887589253128) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 918834389205827600) (lf 990899677409542212) (lf 18143888187405)) (node (lf 8486466157489772093634) (lf 6863008546213539004462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 105014501015590) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 14496399372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 873778601320824964) (lf 138551552344099) (lf 801731997163995174) (lf 873778601320824964)) (node (lf 57728185999399) (lf 98964099989528) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465169) (lf 8043708257722201391158) (lf 5436465169) (lf 5436465169)) (node (lf 8389615731) (lf 122609640030288) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944059559947) (lf 112163273687086) (lf 8560118010396182773810) (lf 15944059559947)) (node (lf 101717107859607) (lf 7379508363183486566428) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 8265123239698251857992) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034753) (lf 7305712368694143107080) (lf 8658034753) (lf 8658034753))) (node (node (lf 99516339626117) (lf 702640709391581200) (lf 945863679390810172) (lf 99516339626117)) (node (lf 516143) (lf 900819985864507432) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 12818137100) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 107756703268876) (lf 3424553) (lf 3424553))) (node (node (lf 120957017759892) (lf 864770301345923088) (lf 1044946171472969802) (lf 120957017759892)) (node (lf 12101532526851584983048) (lf 112161863958574) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 909415) (lf 127556167467050) (lf 909415) (lf 909415)) (node (lf 3408215) (lf 909808493555695636) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543577607) (lf 95662008287256) (lf 118758396526630) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 1008911876090232856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 963882482926272570) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846119099) (lf 122610312216668) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745239183) (lf 963877535123947578) (lf 118759201833010) (lf 11745239183)) (node (lf 66524279136281) (lf 7379562406379015110684) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 119860458618970) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 828737105475076104) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 837748699420753936) (lf 127550328799292) (lf 12282159239)) (node (lf 1597507) (lf 112163071459368) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 14496292876) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 101160438923276) (lf 3227955) (lf 3227955))) (node (node (lf 1269911) (lf 9298086833846011674640) (lf 1044956067077619804) (lf 1269911)) (node (lf 1044953874296242312) (lf 837768494790950964) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315726417) (lf 107758515421244) (lf 7315726417) (lf 7315726417)) (node (lf 3539297) (lf 7305739396888977145876) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541129293831) (lf 900827138327379996) (lf 101162317971498) (lf 22541129293831)) (node (lf 100617462112403) (lf 113257751363608) (lf 100617462112403) (lf 100617462112403)) (node (lf 1531274456344330260) (lf 927853686309896256) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 17181941980) (lf 74772159496200) (lf 17181941980) (lf 17181941980))) (node (node (lf 10035389081661512728584) (lf 113263389466702) (lf 1044936275599523896) (lf 10035389081661512728584)) (node (lf 12886417588) (lf 8043708243428550230044) (lf 12886417588) (lf 12886417588)) (node (lf 139103053652125) (lf 9298140915524447191126) (lf 139103053652125) (lf 139103053652125)) (node (lf 3457297) (lf 891787498379329544) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 8043564121643404345360) (lf 909834882237677636) (lf 3959660571)) (node (lf 1026930679425286276) (lf 138552156323880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 122605479264276) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 990900775847247884) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 1008892084880637976) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461643) (lf 981896881033134132) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 107758515519556) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 7748515297854340235284) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 8560235087493820203028) (lf 548875)) (node (lf 30239724216359) (lf 112161863352344) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 918839889314185270) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 1004423676470984774) (lf 7986667575) (lf 7986667575))) (node (node (lf 109960827576454) (lf 13690535971) (lf 111057922768938) (lf 109960827576454)) (node (lf 12148170901) (lf 963856087935942684) (lf 12148170901) (lf 12148170901)) (node (lf 123159866687688) (lf 927853686846767176) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023663) (lf 747672312182259720) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 810727101253746704) (lf 101162318168120) (lf 14161240211)) (node (lf 68723570860061) (lf 1135002771930857512) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 945830694914506760) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 81367887151116) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569877) (lf 9297978747454954586128) (lf 1044943972181082182) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 918836590242381870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 1044940128051331110) (lf 7449960523) (lf 7449960523)) (node (lf 3195211) (lf 6567788569145960087572) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 819734301515366416) (lf 972878685722312742) (lf 4630585349)) (node (lf 1333122668064743462) (lf 1008906378532012056) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 6510223377) (lf 1008906380142968886) (lf 6510223377) (lf 6510223377)) (node (lf 8255332411) (lf 122610311200848) (lf 8255332411) (lf 8255332411))) (node (node (lf 1206973497100812292) (lf 1008913530592428078) (lf 97863783120946) (lf 1206973497100812292)) (node (lf 9076653869361651925142) (lf 8264952078723155656732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 9298167929425630068808) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050849) (lf 8117369107938839773192) (lf 17249050849) (lf 17249050849))) (node (node (lf 98966046916740) (lf 6862891436130552741904) (lf 909835981346619452) (lf 98966046916740)) (node (lf 1564847) (lf 1008906378532012072) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 12818284556) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 14495858700) (lf 3162411) (lf 3162411))) (node (node (lf 778273) (lf 8043681215233716191248) (lf 127557845188688) (lf 778273)) (node (lf 128107668906183) (lf 9298086850338686091310) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927759) (lf 118760075051058) (lf 7449927759) (lf 7449927759)) (node (lf 3359067) (lf 990873288056324116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 105557613084696) (lf 1044953871946678310) (lf 9597689991)) (node (lf 1581231) (lf 927851479636181016) (lf 1581231) (lf 1581231)) (node (lf 1089990970752647314) (lf 8265069188806141919290) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732019261) (lf 14496399455) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222791) (lf 112163071459363) (lf 972892980178993202) (lf 11745222791)) (node (lf 31339638497305) (lf 864776898415689756) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 138552156323960) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 74772159889416) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 927820693310341136) (lf 120960775323708) (lf 13745439023113)) (node (lf 680003) (lf 1008911876090232872) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 127550328922124) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 107756703416332) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 9298122862643030704144) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 7896071253637961613364) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657385143260479568) (lf 6375997500) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3260771) (lf 8117396136133673811988) (lf 3260771) (lf 3260771)))) (node (node (node (lf 22541666230281) (lf 927848736091652124) (lf 14496006186) (lf 22541666230281)) (node (lf 837769598330101906) (lf 117655797940248) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12617996332616565440534) (lf 112163071918144) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1007735) (lf 74774038544392) (lf 1007735) (lf 1007735))) (node (node (lf 87970662170760) (lf 13691805816) (lf 882806687403638840) (lf 87970662170760)) (node (lf 67624059232307) (lf 8043744272225569259548) (lf 67624059232307) (lf 67624059232307)) (node (lf 9298167940976811278492) (lf 1008926171352268890) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3227925) (lf 909801898767892488) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 6715425569931664982032) (lf 118760409792580) (lf 10537361555)) (node (lf 47834057990151) (lf 1135020364117164072) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032805) (lf 118757188689940) (lf 8121032805) (lf 8121032805)) (node (lf 3506497) (lf 118760812396556) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 98959536488472) (lf 6510092321) (lf 6510092321)) (node (lf 8634004080183119200394) (lf 8265069185507607035956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389599347) (lf 118760409915460) (lf 8389599347) (lf 8389599347)) (node (lf 3457393) (lf 882786898073387028) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 118757188796436) (lf 1204357)) (node (lf 127005875364007) (lf 1008901980485435416) (lf 127005875364007) (lf 127005875364007)) (node (lf 999912930287337614) (lf 918844287360761910) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781943) (lf 111057050402890) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812045835) (lf 123151745310760) (lf 127550328799274) (lf 1812045835)) (node (lf 31339772796967) (lf 1134992876326158364) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034163400) (lf 112163608789064) (lf 15034163400) (lf 15034163400)) (node (lf 1958079) (lf 891787497708011528) (lf 1958079) (lf 1958079))) (node (node (lf 1677893651) (lf 900799095143333904) (lf 945857084065988664) (lf 1677893651)) (node (lf 68723570810909) (lf 900818886352863272) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942040) (lf 990866691188293640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 945837291111350284) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 8264979093723850162192) (lf 1044943972449714246) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 864786794020339758) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 12818284586) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 7748380189865518874644) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 927848735286345744) (lf 91264834306086) (lf 10000343173)) (node (lf 58827831894059) (lf 112162668757016) (lf 58827831894059) (lf 58827831894059)) (node (lf 7718264915) (lf 7600923351756606799930) (lf 7718264915) (lf 7718264915)) (node (lf 16980599027) (lf 118761349439570) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 1135014320561684532) (lf 972885283597484082) (lf 1171471)) (node (lf 31339772813353) (lf 918834390011133980) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 1008919579919646798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 7231952413996934955016) (lf 3162371) (lf 3162371))) (node (node (lf 1677910035) (lf 7895909104260166680592) (lf 108858899480636) (lf 1677910035)) (node (lf 11806208975238779568160) (lf 112162668757032) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1089999768121016514) (lf 122608700391436) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326251) (lf 882803388063301644) (lf 3326251) (lf 3326251))) (node (node (lf 188431) (lf 927853683088670736) (lf 127550597431376) (lf 188431)) (node (lf 119310502109321) (lf 981880384332185646) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 105015709139000) (lf 16040911055) (lf 16040911055)) (node (lf 3539291) (lf 801722101559345172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 119859854393368) (lf 97861903990826) (lf 11208351879)) (node (lf 12886327440) (lf 113263388508184) (lf 12886327440) (lf 12886327440)) (node (lf 6241804309) (lf 1008908579166224442) (lf 6241804309) (lf 6241804309)) (node (lf 8389369917) (lf 122610311331932) (lf 8389369917) (lf 8389369917))) (node (node (lf 1187857) (lf 981891934036115520) (lf 990889781804892210) (lf 1187857)) (node (lf 66524816023593) (lf 900805695434719260) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 8265123242996786741326) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178765) (lf 74774038937608) (lf 3178765) (lf 3178765))) (node (node (lf 84626873552489231146975240) (lf 79172890591248) (lf 120953527566396) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 927851479636181032) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 860278798225293332) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 7248248844) (lf 3391803) (lf 3391803))) (node (node (lf 1826959) (lf 1008885489422041104) (lf 1826959) (lf 1826959)) (node (lf 120410416455883) (lf 9298023803242437673012) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 14497079356) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 891794094777925652) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014318951071772) (lf 107757508788266) (lf 79790579942186610048679940)) (node (lf 1089973376620322962) (lf 1135026961187029016) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804250415315) (lf 8265069192104676802624) (lf 135804250415315) (lf 135804250415315)) (node (lf 974943) (lf 666607515668217864) (lf 974943) (lf 974943))) (node (node (lf 5570207763) (lf 1008919579315667022) (lf 8560172056890246201400) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 9298140883638609985564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 105013293342740) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 1044909887320621064) (lf 3375385) (lf 3375385))) (node (node (lf 12550627475) (lf 918833289694183440) (lf 972892981386952772) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 1008926169741606952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 1044940126843371540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 14496169996) (lf 3195205) (lf 3195205))) (node (node (lf 12953329809) (lf 109955994943512) (lf 12953329809) (lf 12953329809)) (node (lf 120960038027460) (lf 963869284357554228) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389599285) (lf 1044942872669356095) (lf 8389599285) (lf 8389599285)) (node (lf 3178869) (lf 8560181044298291658772) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 945837291111841812) (lf 90117)) (node (lf 352291) (lf 123151745089560) (lf 352291) (lf 352291)) (node (lf 14765629636) (lf 1008905280631341108) (lf 14765629636) (lf 14765629636)) (node (lf 2023543) (lf 122608700719172) (lf 2023543) (lf 2023543))) (node (node (lf 79791760605869320014209028) (lf 100060054863912) (lf 107759387836458) (lf 79791760605869320014209028)) (node (lf 4094074931) (lf 810733698323644444) (lf 4094074931) (lf 4094074931)) (node (lf 9076798002144061571270) (lf 963875881427320896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105583) (lf 8117233999950018412552) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 1008926176385433690) (lf 891813888537444408) (lf 10134659219)) (node (lf 1126004372998078618) (lf 819750793317302312) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 1004384089891045384) (lf 1827035) (lf 1827035)) (node (lf 3522841) (lf 1044953869933412360) (lf 3522841) (lf 3522841))) (node (node (lf 8043618171440365453450) (lf 810727105817378832) (lf 1044953873959944260) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 138546787581992) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638249672) (lf 105014500868134) (lf 15638249672) (lf 15638249672)) (node (lf 3162439) (lf 1044950569250865164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 109964249595939) (lf 909818389160345638) (lf 1204363)) (node (lf 126456052375686) (lf 112162266054680) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535523123217) (lf 963882482657837110) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121032761) (lf 111057922941002) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624270987) (lf 138546787147816) (lf 7231952437086679138354) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 9297942725255005323292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 927851482454802504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 6789203534629336137736) (lf 8658067521) (lf 8658067521))) (node (node (lf 3557007381) (lf 1008885487810838544) (lf 1044936275868319800) (lf 3557007381)) (node (lf 532543) (lf 98964099989544) (lf 532543) (lf 532543)) (node (lf 942187) (lf 105013292728332) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 91264834125836) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084564) (lf 7896071233846752313360) (lf 111057922818122) (lf 990879889489084564)) (node (lf 44535120437257) (lf 927853685101936686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 14497079338) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244369) (lf 81367887331348) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1613957) (lf 2684641304) (lf 882796793678037030) (lf 1613957)) (node (lf 61026049810471) (lf 112163071459352) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 8265042167208377647162) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 115455969452114) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 1008913531129298998) (lf 909824986633027634) (lf 5301985295)) (node (lf 66524816023607) (lf 8264979100320919928860) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321755) (lf 117661435363414) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 972878683709046792) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 783705503087001616) (lf 115454224498748) (lf 5838921751)) (node (lf 12953526433) (lf 102262634922024) (lf 12953526433) (lf 12953526433)) (node (lf 893029) (lf 115455096930316) (lf 893029) (lf 893029)) (node (lf 3522863) (lf 97863783038988) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 8043708236831480463376) (lf 1044950569519480914) (lf 1319055)) (node (lf 1044945627757707400) (lf 7379535397975390371892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976913) (lf 105015709368376) (lf 7449976913) (lf 7449976913)) (node (lf 3473761) (lf 801722104780570644) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7305658333200028598407) (lf 107212853018652) (lf 101160438923306) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 138552156323864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241689621) (lf 8265042170506912530496) (lf 6241689621) (lf 6241689621)) (node (lf 140754468946140) (lf 74770817318920) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 44531361882121) (lf 112163609403464) (lf 945857082320977976) (lf 44531361882121)) (node (lf 105565532897460) (lf 1008918477186793500) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218701) (lf 1135020364117508174) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326221) (lf 8117450172732132589576) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345582600) (lf 918829991159250960) (lf 8117459212916736180292) (lf 10330428900450345582600)) (node (lf 1026932878649893058) (lf 117661435084840) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 1044942872669356044) (lf 3277117) (lf 3277117))) (node (node (lf 4362346525) (lf 837755296490422296) (lf 4362346525) (lf 4362346525)) (node (lf 129206375243915) (lf 9298059832039456702516) (lf 129206375243915) (lf 129206375243915)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347)) (node (lf 3244397) (lf 7305793440084505690132) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 90119) (lf 3506553) (lf 81371108868116) (lf 90119)) (node (lf 1876101) (lf 819750793317302296) (lf 1876101) (lf 1876101)) (node (lf 61028197556295) (lf 918836590779252790) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896983) (lf 1004418178912763974) (lf 7986896983) (lf 7986896983))) (node (node (lf 900799099506311300) (lf 105557613084712) (lf 945866977925742634) (lf 900799099506311300)) (node (lf 4094074901) (lf 900805692213231644) (lf 4094074901) (lf 4094074901)) (node (lf 9076798001593970114710) (lf 1008911877701107776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 747672308961034248) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 702640708586242064) (lf 118759604486200) (lf 12013723795)) (node (lf 68723839311931) (lf 963865983540641832) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695248) (lf 1004413776705437704) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3473693) (lf 81366679191564) (lf 3473693) (lf 3473693))) (node (node (lf 33537319477261) (lf 8043600150440423374864) (lf 1044942872938086468) (lf 33537319477261)) (node (lf 7896134315035445444742) (lf 8264961095818015064110) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 882810541465698342) (lf 8255283307) (lf 8255283307)) (node (lf 3342663) (lf 1044956066809085964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 107212047581200) (lf 828753594928267302) (lf 1089541)) (node (lf 57727112241161) (lf 1135006070465789976) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223433) (lf 8265069186607118663734) (lf 6510223433) (lf 6510223433)) (node (lf 8389615707) (lf 14496292944) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944059559941) (lf 927848737299611694) (lf 882803388063383602) (lf 15944059559941)) (node (lf 100617327796375) (lf 918833290499489820) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 981894677983346760) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056865) (lf 7453286321284087955464) (lf 1056865) (lf 1056865))) (node (node (lf 810733704834072708) (lf 6420169578360718196752) (lf 118760409694268) (lf 810733704834072708)) (node (lf 1581247) (lf 112162400288808) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 14965620748) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 108856349114380) (lf 3457321) (lf 3457321))) (node (node (lf 270363) (lf 9298023783451228373008) (lf 118761349333072) (lf 270363)) (node (lf 119310502125765) (lf 1135019267961356334) (lf 119310502125765) (lf 119310502125765)) (node (lf 909391) (lf 882810542271004722) (lf 909391) (lf 909391)) (node (lf 3424599) (lf 81369229508628) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617319431) (lf 98959536447512) (lf 1044926379995037734) (lf 2617319431)) (node (lf 11745419407) (lf 105561169854488) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 1008918479200059450) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 127557845188703) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892722831) (lf 981891933633462330) (lf 990889780731052082) (lf 13892722831)) (node (lf 35737953542185) (lf 918839887569354780) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869853) (lf 1135026966556016730) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 882780298319200264) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 864770297587630096) (lf 7248412732) (lf 14429642887)) (node (lf 565315) (lf 927847081589604392) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 14967046156) (lf 1908965) (lf 1908965)) (node (lf 3277107) (lf 118759604289548) (lf 3277107) (lf 3277107))) (node (node (lf 1269903) (lf 8043744265628499492880) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 8657936465) (lf 122608700391484) (lf 8657936465) (lf 8657936465)) (node (lf 3162467) (lf 828743700665794580) (lf 3162467) (lf 3162467)))) (node (node (node (lf 22541666164743) (lf 112160655302684) (lf 107756703416362) (lf 22541666164743)) (node (lf 133602945179827) (lf 1135020364117164056) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 963882483328925760) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 118756382703624) (lf 1056891) (lf 1056891))) (node (node (lf 10035389081661512712200) (lf 117661435977814) (lf 101162318004280) (lf 10035389081661512712200)) (node (lf 1531963) (lf 8265069172313467502620) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520908) (lf 1008923972329013334) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3490065) (lf 972886380290555912) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 8264925050528321617936) (lf 972888583340376132) (lf 6107144219)) (node (lf 1026932878448541828) (lf 963883575726948392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 945837291984273428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 1044943972181000204) (lf 3408193) (lf 3408193))) (node (node (lf 6509830169) (lf 85769960259608) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768011) (lf 1008918478797406260) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 122608700489796) (lf 16846315699) (lf 16846315699)) (node (lf 3285391) (lf 972885281584218132) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 945837292856688660) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 927837185984806936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 8265006136212335362102) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 1044943972181205062) (lf 16577880279) (lf 16577880279))) (node (node (lf 109960827576452) (lf 13690757160) (lf 115454224498730) (lf 109960827576452)) (node (lf 12416622741) (lf 981870486713860124) (lf 12416622741) (lf 12416622741)) (node (lf 15034163414) (lf 963882483865796680) (lf 15034163414) (lf 15034163414)) (node (lf 2023647) (lf 828737101985300488) (lf 2023647) (lf 2023647))) (node (node (lf 14161436819) (lf 819734300642705424) (lf 972892980581646392) (lf 14161436819)) (node (lf 35738221977629) (lf 819754091852234792) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450596896) (lf 1004418174752014344) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408159) (lf 882786895388639244) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569869) (lf 7084387473004291375120) (lf 108858899562566) (lf 51131384569869)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 105014501408806) (lf 7449960491) (lf 7449960491)) (node (lf 3244363) (lf 747678906030800916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 878301992559493136) (lf 8560118003799113007142) (lf 1409392645)) (node (lf 1333122667058085896) (lf 100063611633688) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12396644407632502259728) (lf 1135007169977974838) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8255266907) (lf 127550328922192) (lf 8255266907) (lf 8255266907))) (node (node (lf 1206980094371930122) (lf 1135014320159031342) (lf 7305793456577180106802) (lf 1206980094371930122)) (node (lf 9076653869361651826838) (lf 810733702887145500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 1135017065582624840) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050817) (lf 8560090965708674318344) (lf 17249050817) (lf 17249050817))) (node (node (lf 810733704834072708) (lf 7084252365015470014480) (lf 108857020432444) (lf 810733704834072708)) (node (lf 1581121) (lf 100063611633704) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 14965768204) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 120952453414924) (lf 3244331) (lf 3244331))) (node (node (lf 221207) (lf 8265042144118633463824) (lf 14496399440) (lf 221207)) (node (lf 119310502125705) (lf 963865985822670894) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449731119) (lf 1044940128856637490) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 1044916484390076436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 107215269134360) (lf 1044926380263669798) (lf 10134560903)) (node (lf 1433745) (lf 1008916274136809496) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 8265123232001670463546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658067517) (lf 14967046252) (lf 8658067517) (lf 8658067517))) (node (node (lf 13892706439) (lf 112163071483968) (lf 1044953872751984690) (lf 13892706439)) (node (lf 66524279119913) (lf 9298023790048298139676) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057693) (lf 8265105228598277226574) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227913) (lf 118756383096840) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301641) (lf 963849490866176016) (lf 127557845188668) (lf 31337759301641)) (node (lf 1614019) (lf 105561169854504) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 12818677772) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 5369200652) (lf 3424567) (lf 3424567))) (node (node (lf 1564823) (lf 8265123208911926280208) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 8043645206227906461748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395038999380048) (lf 14965932092) (lf 1657395038999380048) (lf 1657395038999380048)) (node (lf 3309923) (lf 8560117993903508357140) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40133852274697) (lf 963877533110681628) (lf 127550328635434) (lf 40133852274697)) (node (lf 1089973376620331187) (lf 1135024762163740696) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12618104422856248672278) (lf 1135019269169315904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 666607514460258312) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 138552156905596) (lf 7748515317645549535288) (lf 1204243)) (node (lf 67624059232299) (lf 963856090218020892) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135028616763637916) (lf 9298167939321234718810) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3277077) (lf 945830694042075144) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 6862999522521609830416) (lf 990899676335702084) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 1008923970718318632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032777) (lf 122610043224084) (lf 8121032777) (lf 8121032777)) (node (lf 3522881) (lf 1044946171204288524) (lf 3522881) (lf 3522881))) (node (node (lf 10805813393) (lf 100059182333976) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 927840487338524724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 991347) (lf 122610043617348) (lf 991347) (lf 991347)) (node (lf 3482023) (lf 7453376399873705295892) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 8560280123490093989908) (lf 1597573)) (node (lf 127005875298439) (lf 95665565057048) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998050958) (lf 7600959378354602573878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577650871) (lf 122609103142986) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 123158389325864) (lf 7248412714) (lf 2885787659)) (node (lf 65424633258023) (lf 6715398554930970476572) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1135019269706186824) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 909801896485928968) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 29139004497941) (lf 112159849906192) (lf 1044953873154637880) (lf 29139004497941)) (node (lf 11658900736126696767540) (lf 112162266054696) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1013431976714764448) (lf 1004423672310235144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522847) (lf 118757188075532) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230805) (lf 9297996761853464100880) (lf 945866977925791818) (lf 121506572230805)) (node (lf 57729796874311) (lf 918844286823890990) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250187) (lf 107764957872170) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 972868788909555732) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122437) (lf 963877532305375248) (lf 118758396362790) (lf 1122437)) (node (lf 10994736874783047434250) (lf 1008908577555300376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 8265006138411358617658) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 122610043732050) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973579) (lf 878304194132918326) (lf 8560172053591711318066) (lf 1140973579)) (node (lf 31339772813337) (lf 8264961085922410414108) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 113263388852302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 7305739390291907379208) (lf 3187075) (lf 3187075))) (node (node (lf 1677910023) (lf 8043483056850111528976) (lf 111056043720764) (lf 1677910023)) (node (lf 11806492703664705601592) (lf 927843783054671912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 108858027065356) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 97861903990796) (lf 3359023) (lf 3359023))) (node (node (lf 778263) (lf 981896878617214992) (lf 990910679370924114) (lf 778263)) (node (lf 128106595131529) (lf 1008901982096457774) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 101161445752888) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 7231925398996240449556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 123158389325848) (lf 945853783786012714) (lf 13355835527)) (node (lf 1466419) (lf 117661435084824) (lf 1466419) (lf 1466419)) (node (lf 680005) (lf 9298167921729048674362) (lf 680005) (lf 680005)) (node (lf 68726792364093) (lf 127550597431391) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9346855575561) (lf 1008913531800387648) (lf 882806686598266936) (lf 9346855575561)) (node (lf 66524816023577) (lf 9298059818845317169180) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 981897976518230094) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195149) (lf 7305793433487435923464) (lf 3195149) (lf 3195149))) (node (node (lf 10330320810210796666888) (lf 1134986279256391696) (lf 127550597431356) (lf 10330320810210796666888)) (node (lf 1613893) (lf 1008916274136809512) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 122605478952980) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 891820483057057804) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 9298167898639304491024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 918844287226544180) (lf 129206509478091) (lf 129206509478091)) (node (lf 942163) (lf 122610311200828) (lf 942163) (lf 942163)) (node (lf 3228009) (lf 81369229656084) (lf 3228009) (lf 3228009)))) (node (node (node (lf 79791760533807327459983364) (lf 98959536488483) (lf 945863679390810154) (lf 79791760533807327459983364)) (node (lf 1482805) (lf 123153356161048) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 927847084408291392) (lf 119311441748119) (lf 119311441748119)) (node (lf 909375) (lf 7231790284410349322248) (lf 909375) (lf 909375))) (node (node (lf 3422740499) (lf 1135020368882270286) (lf 882806689282687032) (lf 3422740499)) (node (lf 94905178124557991190806554) (lf 1008892086491807772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778331) (lf 107764958093380) (lf 778331) (lf 778331)) (node (lf 3408153) (lf 74774039101448) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 7600869285471334072336) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 118211393167559) (lf 119854821228584) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542600) (lf 1044916484390510612) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227973) (lf 120952453726220) (lf 3227973) (lf 3227973))) (node (node (lf 15100813457) (lf 13690535960) (lf 15100813457) (lf 15100813457)) (node (lf 120960038027460) (lf 9298122882434240004148) (lf 120960038027460) (lf 120960038027460)) (node (lf 991333) (lf 1044942872669577284) (lf 991333) (lf 991333)) (node (lf 3277173) (lf 891794097328144404) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 118757188567060) (lf 155653)) (node (lf 417827) (lf 8053391384) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 108858027147334) (lf 8121147495) (lf 8121147495))) (node (node (lf 110510650499207) (lf 107214597963816) (lf 909835981346619434) (lf 110510650499207)) (node (lf 3557187605) (lf 819740897712603164) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 9298122889031309770816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105567) (lf 8559955857719852957704) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 1135026965952036954) (lf 8560199078488010473528) (lf 10403094675)) (node (lf 137451705688218) (lf 837765192095219752) (lf 137451705688218) (lf 137451705688218)) (node (lf 1827031) (lf 882780300131205128) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 118756383490056) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 9297969740255699828752) (lf 118760410021956) (lf 1286173)) (node (lf 127008023109831) (lf 8264952088618760306734) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638233288) (lf 860285396503117862) (lf 15638233288) (lf 15638233288)) (node (lf 3211591) (lf 120960775323660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 117660831105059) (lf 1044926379994726438) (lf 1597579)) (node (lf 1035927981531652230) (lf 927840484519739416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510223439) (lf 1008918478931623990) (lf 6510223439) (lf 6510223439)) (node (lf 13872528070710259417144) (lf 122609103372362) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624369291) (lf 138551552344104) (lf 828760193340211250) (lf 13624369291)) (node (lf 101717107957911) (lf 6862999529118679597084) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 9298086864632337252424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056889) (lf 801715504489578504) (lf 1056889) (lf 1056889))) (node (node (lf 83417800140907063963435012) (lf 79172890460176) (lf 891820483057057852) (lf 83417800140907063963435012)) (node (lf 516155) (lf 1135006070465789992) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 122605478772748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1044926379994693644) (lf 3326247) (lf 3326247))) (node (node (lf 120957017759898) (lf 8043645186436697161744) (lf 1044953874362597450) (lf 120957017759898)) (node (lf 57729259970569) (lf 963882482120966190) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 14967046186) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 882786895388819476) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 4496621592) (lf 891803991053746214) (lf 1105927)) (node (lf 11142328850567594852390) (lf 927847081589604376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410953375891) (lf 9298059835337991585850) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 122609640243282) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 1135014320695902262) (lf 8560199075189475590194) (lf 9731956875)) (node (lf 31339772715033) (lf 837755300651417628) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 1135024767532761174) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 8117396129536604045320) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 810727101253877776) (lf 14496170044) (lf 12282159251)) (node (lf 17248559289) (lf 1135009369000722472) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 122609640030220) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 101159096745996) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 8265069165716397735952) (lf 120960775454812) (lf 1564833)) (node (lf 8560262138234951729288) (lf 918836590645035060) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944145) (lf 122607895412792) (lf 7449944145) (lf 7449944145)) (node (lf 3490145) (lf 828743699323617300) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 118759604289578) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 981897974504865816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761877) (lf 900825486644019264) (lf 761877) (lf 761877)) (node (lf 140754468946140) (lf 882780298318807048) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10035389073414974177288) (lf 963880284506996808) (lf 118759604322360) (lf 10035389073414974177288)) (node (lf 12416630964) (lf 112160655999004) (lf 12416630964) (lf 12416630964)) (node (lf 123709890863261) (lf 8265123247394833252438) (lf 123709890863261) (lf 123709890863261)) (node (lf 3375377) (lf 8560172030501967134728) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 8560181070686570725444) (lf 1269787)) (node (lf 918844288368394372) (lf 123158993305640) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959)) (node (lf 3326269) (lf 107759387836428) (lf 3326269) (lf 3326269))) (node (node (lf 6509830173) (lf 864776894657298456) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 927853685504589876) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 909834881834975295) (lf 16577880275) (lf 16577880275)) (node (lf 3260781) (lf 7453367392674450538516) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155655) (lf 3539321) (lf 972892978165727252) (lf 155655)) (node (lf 15302295684) (lf 864786790262095896) (lf 15302295684) (lf 15302295684)) (node (lf 100949364644900102929465358) (lf 9297996782744185028662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896951) (lf 118760544133190) (lf 7986896951) (lf 7986896951))) (node (node (lf 900799099506311300) (lf 107215269134376) (lf 118760812396586) (lf 900799099506311300)) (node (lf 12416622771) (lf 112160655343644) (lf 12416622771) (lf 12416622771)) (node (lf 123709622509769) (lf 9298167925027583557696) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056415) (lf 747672310303211528) (lf 2056415) (lf 2056415))) (node (node (lf 14161207443) (lf 79167521751056) (lf 990893079265935416) (lf 14161207443)) (node (lf 33539064504349) (lf 1008901980485435432) (lf 33539064504349) (lf 33539064504349)) (node (lf 12986944728738600452128) (lf 74773166686216) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 801722100888010764) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 8264961079325340647440) (lf 909835983628353606) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 9297978763947629002798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1004410480183771174) (lf 7315742795) (lf 7315742795)) (node (lf 3457353) (lf 120953527566348) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 7231952430489609371686) (lf 872488965)) (node (lf 57728185999369) (lf 864791188308672536) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750363153) (lf 927841586850152502) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389615675) (lf 14967046224) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887580933094851559428) (lf 963877534318641198) (lf 97861904072754) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 7600869292068403839004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 9298140907827865796680) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056833) (lf 801715505831755784) (lf 1056833) (lf 1056833))) (node (node (lf 85771907383428) (lf 6641530507245635469328) (lf 1044942872669356092) (lf 85771907383428)) (node (lf 1564859) (lf 927841584031383592) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 105015306240012) (lf 1876163) (lf 1876163)) (node (lf 3506473) (lf 111055640805388) (lf 3506473) (lf 3506473))) (node (node (lf 270359) (lf 918844284810625040) (lf 990907372917112912) (lf 270359)) (node (lf 128106595147973) (lf 8265069182209072152622) (lf 128106595147973) (lf 128106595147973)) (node (lf 909359) (lf 97862910869554) (lf 909359) (lf 909359)) (node (lf 3490135) (lf 945837291111530516) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764803079) (lf 98960543219736) (lf 91266713518118) (lf 4764803079)) (node (lf 16040452263) (lf 1135012667535654936) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 112162669264954) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 127558315868264) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 1008913531397734458) (lf 1044932977064804402) (lf 11745222795)) (node (lf 35737953542169) (lf 7600923335263932383260) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 123158993502304) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 891787497708158984) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 900799095143464976) (lf 990907372917112892) (lf 14429905047)) (node (lf 581699) (lf 963875879145439272) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 120952655151116) (lf 1876165) (lf 1876165)) (node (lf 3309875) (lf 1044936275599491084) (lf 3309875) (lf 3309875))) (node (node (lf 1564827) (lf 8265105194513416765456) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 918839889179967540) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380159482921549904) (lf 5369225276) (lf 13577380159482921549904) (lf 13577380159482921549904)) (node (lf 3195235) (lf 7748461254658811691028) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13745036271621) (lf 112160655564828) (lf 111055640952874) (lf 13745036271621)) (node (lf 102816485367955) (lf 981902372551442456) (lf 102816485367955) (lf 102816485367955)) (node (lf 47834326425623) (lf 981896881838440512) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056879) (lf 990866690986311688) (lf 1056879) (lf 1056879))) (node (node (lf 9731956873) (lf 119860459233370) (lf 7305793459875714990136) (lf 9731956873)) (node (lf 33539064487979) (lf 927827293198991388) (lf 33539064487979) (lf 33539064487979)) (node (lf 1008927827197264028) (lf 9298167937122211463254) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522833) (lf 8560181037701221892104) (lf 3522833) (lf 3522833))) (node (node (lf 3959644179) (lf 783705508053106704) (lf 909834884116725828) (lf 3959644179)) (node (lf 1630279) (lf 1008919572671741992) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1004418175557320724) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 108858899480588) (lf 3440961) (lf 3440961))) (node (node (lf 4362346513) (lf 1134992876326060056) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478226456770) (lf 112162266611764) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16309182643) (lf 945863686705791044) (lf 16309182643) (lf 16309182643)) (node (lf 3375473) (lf 8117450179329202356244) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 990910675210174484) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 963865983540641816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 864791192066850870) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 108858899685446) (lf 16577880247) (lf 16577880247))) (node (node (lf 1138699) (lf 117660831105064) (lf 14496170026) (lf 1138699)) (node (lf 101167217918100) (lf 1008892084880736284) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564376776) (lf 981896882375311432) (lf 14564376776) (lf 14564376776)) (node (lf 2023615) (lf 74770817564680) (lf 2023615) (lf 2023615))) (node (node (lf 7748434236364146507923) (lf 837748699420622864) (lf 8117513249515194957880) (lf 7748434236364146507923)) (node (lf 68723839311925) (lf 837768490630152232) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474265) (lf 118756383383560) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 909808493555515404) (lf 3440927) (lf 3440927))) (node (node (lf 85837127537679366701088780) (lf 918836588229115920) (lf 1044953874094161990) (lf 85837127537679366701088780)) (node (lf 44535120453701) (lf 7379562416274619760686) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255266859) (lf 122606687453222) (lf 8255266859) (lf 8255266859)) (node (lf 3293515) (lf 7231871355800711905300) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 878307490117713936) (lf 828753598149492774) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 1135007169977434136) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 8255266875) (lf 7248535632) (lf 8255266875) (lf 8255266875))) (node (node (lf 1206980094170578948) (lf 1008913530995081268) (lf 882803388868755506) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 9297969746852769595420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 963883583645859918) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248821441) (lf 801715507710803976) (lf 17248821441) (lf 17248821441))) (node (node (lf 98966516703364) (lf 918820095554453520) (lf 118760543928380) (lf 98966516703364)) (node (lf 35738222010401) (lf 1135007169977434152) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990891) (lf 107764957872140) (lf 1990891) (lf 1990891)) (node (lf 3260715) (lf 127550328487948) (lf 3260715) (lf 3260715))) (node (node (lf 221199) (lf 900799098364952592) (lf 1044956066809086032) (lf 221199)) (node (lf 128106595147913) (lf 9298122879135705120814) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 122607492759602) (lf 16040943823) (lf 16040943823)) (node (lf 3440987) (lf 81371108556820) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 109964249595928) (lf 882803388063301674) (lf 11208302727)) (node (lf 12953444497) (lf 109959216431128) (lf 12953444497) (lf 12953444497)) (node (lf 6241804357) (lf 981886981401952314) (lf 6241804357) (lf 6241804357)) (node (lf 8389501021) (lf 1044956066809110620) (lf 8389501021) (lf 8389501021))) (node (node (lf 13892968591) (lf 112163273834560) (lf 118759202062386) (lf 13892968591)) (node (lf 66524279119897) (lf 918844285615931420) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369885) (lf 963883578008715342) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 990866690986704904) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 981863889644093456) (lf 14496399420) (lf 18143619751945)) (node (lf 1630403) (lf 1135012667535654952) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 7248535564) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 14496006156) (lf 3506487) (lf 3506487))) (node (node (lf 1826967) (lf 981863891657768976) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 8265006135112823734324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395038999347280) (lf 115455096930364) (lf 1657395038999347280) (lf 1657395038999347280)) (node (lf 3342691) (lf 828743702544842772) (lf 3342691) (lf 3342691)))) (node (node (node (lf 40134926016521) (lf 981891931620196380) (lf 891820483057057834) (lf 40134926016521)) (node (lf 1089971177462849682) (lf 1008926169741606936) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12618104422856248573974) (lf 7896134310629814681664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007679) (lf 6567707497755597504520) (lf 1007679) (lf 1007679))) (node (node (lf 1543675923) (lf 963883583041880142) (lf 972885284000137272) (lf 1543675923)) (node (lf 32439015923739) (lf 8265123215508996046876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232406172) (lf 1135026961187274842) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3293461) (lf 118756383260680) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 7084360451406527102992) (lf 1044942872669454404) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 117655797940264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032745) (lf 990873288258060308) (lf 8121032745) (lf 8121032745)) (node (lf 3547567) (lf 111057922768908) (lf 3547567) (lf 3547567))) (node (node (lf 12953329821) (lf 102258474024984) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 9298086853637220974644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1024115) (lf 990899676537126980) (lf 1024115) (lf 1024115)) (node (lf 3506545) (lf 891794095449096212) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 990873289130475540) (lf 1138823)) (node (lf 100067236438150) (lf 1135002771930857496) (lf 100067236438150) (lf 100067236438150)) (node (lf 1071978770998018190) (lf 8265042165009354391606) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1112522164304265398) (lf 118760812568650) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5033271307) (lf 8053391395) (lf 127557845188650) (lf 5033271307)) (node (lf 65424633258007) (lf 6862972507520915324956) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 7896134315027861192776) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 74772159741960) (lf 2105473) (lf 2105473))) (node (node (lf 1946361877) (lf 927820693310210064) (lf 118759604715576) (lf 1946361877)) (node (lf 11658900734477227950108) (lf 927840484519739432) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564941984) (lf 1044909887320743944) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 1044916484389896204) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682645) (lf 7379562399781945344016) (lf 118760812445770) (lf 121506840682645)) (node (lf 44535120453641) (lf 8265042160611307880494) (lf 44535120453641) (lf 44535120453641)) (node (lf 137454927306954) (lf 122608700391466) (lf 137454927306954) (lf 137454927306954)) (node (lf 3490127) (lf 747678909252026388) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 981891930814890000) (lf 1044926379994873894) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 102262634922008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 864793391090106426) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599003) (lf 990907373118521426) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140973575) (lf 112163273752630) (lf 882803390747803698) (lf 1140973575)) (node (lf 66524279136309) (lf 9297978754052024352796) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1135020369486250062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 7453313342881852227592) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 8264843985735028801552) (lf 118760812396604) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 963872580610506792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 122608834625548) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 118759201587212) (lf 3440943) (lf 3440943))) (node (node (lf 86441664369572614215221262) (lf 1008918476381487120) (lf 1044953874899468370) (lf 86441664369572614215221262)) (node (lf 128107668906121) (lf 1135002771931463726) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040714415) (lf 118760075100216) (lf 16040714415) (lf 16040714415)) (node (lf 3375457) (lf 7453286327881157722132) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 138551552344088) (lf 101159096746026) (lf 11208417415)) (node (lf 63225878437907) (lf 119860458373144) (lf 63225878437907) (lf 63225878437907)) (node (lf 5570600981) (lf 1135009369001230394) (lf 5570600981) (lf 5570600981)) (node (lf 114852675792889672121417788) (lf 666607512983797768) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361898509) (lf 105561169854499) (lf 891813885987225656) (lf 44531361898509)) (node (lf 66524279021593) (lf 927853683893977116) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766861) (lf 9298140911126400680014) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 882780299124572168) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345598996) (lf 6641611572038928285712) (lf 891820483728162884) (lf 10330428900450345598996)) (node (lf 11953940559313576148996) (lf 109959216431144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 1004400583371014164) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 107757508788236) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 1134986279257047056) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 7600959377255090946100) (lf 113813212455051) (lf 113813212455051)) (node (lf 942131) (lf 127550328660028) (lf 942131) (lf 942131)) (node (lf 3309929) (lf 118757188403220) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760605864921497911300) (lf 98960543219752) (lf 118760409694250) (lf 79791760605864921497911300)) (node (lf 33538930286643) (lf 1135030259721961496) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 9298086860234290741312) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138689183988937637950) (lf 7305577260705321746440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570224147) (lf 981902379597906006) (lf 891813886658396216) (lf 5570224147)) (node (lf 138001260109979) (lf 9298167905236374257692) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 115461539487826) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 972892977360420872) (lf 3424537) (lf 3424537))) (node (node (lf 12550627467) (lf 7896017190651223769104) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 127007486189767) (lf 1135026961187029032) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638249700) (lf 105013293449236) (lf 15638249700) (lf 15638249700)) (node (lf 3260741) (lf 127550328799244) (lf 3260741) (lf 3260741))) (node (node (lf 15101075617) (lf 113254932480024) (lf 15101075617) (lf 15101075617)) (node (lf 13758972100) (lf 8265123228703135580212) (lf 13758972100) (lf 13758972100)) (node (lf 991285) (lf 107759387836479) (lf 991285) (lf 991285)) (node (lf 3309941) (lf 7748542319452104507412) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 990873288056635412) (lf 286725)) (node (lf 1482885) (lf 138546786926616) (lf 1482885) (lf 1482885)) (node (lf 44535523139655) (lf 1135006070466347060) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 122608834707526) (lf 8121147479) (lf 8121147479))) (node (node (lf 110510650499205) (lf 107214866432040) (lf 1044943972181000234) (lf 110510650499205)) (node (lf 4094107701) (lf 837755296490520604) (lf 4094107701) (lf 4094107701)) (node (lf 9076798002144061571222) (lf 8265123235300205346880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105535) (lf 666607518889443336) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 123158389522528) (lf 909828287046959160) (lf 12013707411)) (node (lf 35738222026805) (lf 864786790262095912) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 891787499385962504) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 990866692060708872) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 7084369458605781860368) (lf 8560280149878373056580) (lf 15944730714125)) (node (lf 118211393151111) (lf 810743598491795502) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 860288695038050342) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 127557845188620) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 119859854393379) (lf 6789203551122010554406) (lf 1597587)) (node (lf 31338833174537) (lf 1008905279020367896) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 112162400829494) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056315) (lf 115455096930384) (lf 2056315) (lf 2056315))) (node (node (lf 111061010333835) (lf 878301994572759086) (lf 972878686527619122) (lf 111061010333835)) (node (lf 135802102669491) (lf 7084360458003596869660) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 8265105225299742343240) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 7231925392399170682888) (lf 8658034785) (lf 8658034785))) (node (node (lf 99516339626131) (lf 1134986279256260624) (lf 107757508788284) (lf 99516339626131)) (node (lf 516151) (lf 864791188308672552) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 105014500835340) (lf 1892581) (lf 1892581)) (node (lf 3375401) (lf 101158828195852) (lf 3375401) (lf 3375401))) (node (node (lf 120956816408724) (lf 8265006115321614434320) (lf 118760812675146) (lf 120956816408724)) (node (lf 57729796874249) (lf 1008918478394753070) (lf 57729796874249) (lf 57729796874249)) (node (lf 909419) (lf 122610311200810) (lf 909419) (lf 909419)) (node (lf 3359063) (lf 891794094777778196) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006706695) (lf 95660598911000) (lf 945847186716491814) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 963875879145439256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 927853685907243066) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 120960775348316) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 112163273785402) (lf 909824988512075826) (lf 9731956871)) (node (lf 66524279136297) (lf 9297996768450533867548) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 1008926176989413466) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 8560117987306438590472) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 819734300642836496) (lf 120952453726268) (lf 14429642899)) (node (lf 1153027620231119008) (lf 900825483422728232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827461) (lf 14497079308) (lf 827461) (lf 827461)) (node (lf 3195187) (lf 882806686598234124) (lf 3195187) (lf 3195187))) (node (node (lf 1826977) (lf 927820696129224720) (lf 127557845221480) (lf 1826977)) (node (lf 1044953874296258696) (lf 8264979113515059462196) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8657936489) (lf 107764957872188) (lf 8657936489) (lf 8657936489)) (node (lf 3514795) (lf 7231952420594004721684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271623) (lf 878304192388087836) (lf 1044936275599491114) (lf 13745036271623)) (node (lf 102816619602099) (lf 1008919572671741976) (lf 102816619602099) (lf 102816619602099)) (node (lf 565269) (lf 9298059838636526469184) (lf 565269) (lf 565269)) (node (lf 16980590812) (lf 891787497707765768) (lf 16980590812) (lf 16980590812))) (node (node (lf 10035389081661512728588) (lf 109964249989192) (lf 990893079265771576) (lf 10035389081661512728588)) (node (lf 12886417590) (lf 1135019266753396764) (lf 12886417590) (lf 12886417590)) (node (lf 139103322218653) (lf 981902374564741206) (lf 139103322218653) (lf 139103322218653)) (node (lf 3440913) (lf 882780301003620360) (lf 3440913) (lf 3440913))) (node (node (lf 1946378259) (lf 7895990169053459496976) (lf 891820485607211076) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 13691191336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 81370236452884) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 108857020432396) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 112160655245336) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 963882482523619380) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 1004413780731969604) (lf 16577880243) (lf 16577880243)) (node (lf 3309933) (lf 882786896194338836) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 8117513229723985657876) (lf 155659)) (node (lf 1368103) (lf 900815587817930776) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 7379562420672666271798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798647) (lf 990900776048754758) (lf 7986798647) (lf 7986798647))) (node (node (lf 109960357789828) (lf 109964249595944) (lf 1044946171204288554) (lf 109960357789828)) (node (lf 101716973740181) (lf 927827290380107804) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 1135012667536113728) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056383) (lf 972868788104249352) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 783705503086870544) (lf 1044936275599687736) (lf 12013756563)) (node (lf 68723570860085) (lf 95665565057064) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 122604673957896) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 828743699054886924) (lf 3522845) (lf 3522845))) (node (node (lf 51129237020685) (lf 819734305072136208) (lf 118760544010310) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 7084387489496965791790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1004423674323501094) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 127550597431308) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 878297594512916496) (lf 828753596270444582) (lf 1409359877)) (node (lf 1333096278779019272) (lf 112162400288792) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 5436416017) (lf 8265123229802647207990) (lf 5436416017) (lf 5436416017)) (node (lf 8255332443) (lf 120952655151184) (lf 8255332443) (lf 8255332443))) (node (node (lf 9887580933094851559428) (lf 981891932828155950) (lf 1044932977064640562) (lf 9887580933094851559428)) (node (lf 9076653869361651925158) (lf 8043591149838238384156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 1008916275747618888) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657838145) (lf 972875385174114312) (lf 8657838145) (lf 8657838145))) (node (node (lf 98966516703378) (lf 6715317483540607893520) (lf 107759387836476) (lf 98966516703378)) (node (lf 1564855) (lf 981884780365135912) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 105015708942348) (lf 1925351) (lf 1925351)) (node (lf 3522857) (lf 5369053196) (lf 3522857) (lf 3522857))) (node (node (lf 270351) (lf 7600959357463881646096) (lf 115455969345616) (lf 270351)) (node (lf 110514274869385) (lf 927837188803641390) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960527) (lf 1004418177570586674) (lf 7449960527) (lf 7449960527)) (node (lf 3539287) (lf 118757188255764) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 105557411520536) (lf 990910676418134054) (lf 4765048839)) (node (lf 1071961176664227982) (lf 112163608395800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 1135019268766662714) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615677) (lf 14497079404) (lf 8389615677) (lf 8389615677))) (node (node (lf 13892706443) (lf 900827140743299136) (lf 97863783284786) (lf 13892706443)) (node (lf 66524816023605) (lf 8265006121918684200988) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 1135030265090900064) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 909801896486076424) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 112159850037264) (lf 1044950569250865212) (lf 963870385950048390)) (node (lf 614467) (lf 981890277923356712) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 122610311200780) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 101162317971468) (lf 3326259) (lf 3326259))) (node (node (lf 1826971) (lf 963849493148254224) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 7600923348458071916596) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395038999380072) (lf 12818448444) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3228003) (lf 972878684514353172) (lf 3228003) (lf 3228003)))) (node (node (node (lf 22541666164741) (lf 112163273539612) (lf 5369200682) (lf 22541666164741)) (node (lf 133603213615283) (lf 1008923970718318616) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248672326) (lf 1008918479602712640) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1056863) (lf 1044909887320064008) (lf 1056863) (lf 1056863))) (node (node (lf 10805715081) (lf 123158994116704) (lf 7453367412465659838520) (lf 10805715081)) (node (lf 33539064487963) (lf 9298086840443081441308) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135030266232520860) (lf 1135024762164019286) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195157) (lf 891787500258377736) (lf 3195157) (lf 3195157))) (node (node (lf 6107389979) (lf 9297942718657935556624) (lf 945863679390908484) (lf 6107389979)) (node (lf 56630687948871) (lf 113257751363624) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032807) (lf 118760074805268) (lf 8121032807) (lf 8121032807)) (node (lf 3473729) (lf 111056043720716) (lf 3473729) (lf 3473729))) (node (node (lf 6509830161) (lf 95660598951960) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 1135019268364009524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126035163082014898) (lf 1004418178778546244) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3441009) (lf 8560172037099036901396) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1044953870738718740) (lf 1138821)) (node (lf 100617059360903) (lf 981880382318559256) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 9298023804341949300790) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781975) (lf 122608834936902) (lf 16577781975) (lf 16577781975))) (node (node (lf 1006739467) (lf 123151745089571) (lf 120952453726250) (lf 1006739467)) (node (lf 1499191) (lf 85769960357916) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 1008918480139583560) (lf 123159866687688) (lf 123159866687688)) (node (lf 1958111) (lf 882780298319052808) (lf 1958111) (lf 1958111))) (node (node (lf 1220629) (lf 864770297587499024) (lf 8560235107285029503032) (lf 1220629)) (node (lf 68723839311901) (lf 864790088797028392) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890961569) (lf 122610043125768) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473695) (lf 81369229328396) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280084) (lf 8043618164838932889616) (lf 990900776921169990) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 918839888777314350) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 105015708942378) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 747678907372978196) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 112163273441296) (lf 882796790993616934) (lf 4630683653)) (node (lf 1333122668064743432) (lf 864793387331960856) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 6107619411) (lf 918839889582620730) (lf 6107619411) (lf 6107619411)) (node (lf 8255135803) (lf 118761350226002) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206980094371930116) (lf 107214464286772) (lf 7748515314347014651954) (lf 1206980094371930116)) (node (lf 1515577) (lf 6863008536317934354460) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 981897982155374670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304157438144) (lf 828737102253850632) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 1044943972181000252) (lf 1237015)) (node (lf 70922862567481) (lf 864793387331960872) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990851) (lf 107758515421196) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 7248101388) (lf 3309867) (lf 3309867))) (node (node (lf 778267) (lf 9298059812248247402512) (lf 120953527566416) (lf 778267)) (node (lf 128107668906181) (lf 8265123225404600696878) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791)) (node (lf 3490139) (lf 6789203541226405904404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 13691805720) (lf 909824986230177834) (lf 13355786375)) (node (lf 1581201) (lf 1135017065582231576) (lf 1581201) (lf 1581201)) (node (lf 761939) (lf 9298140900131284402234) (lf 761939) (lf 761939)) (node (lf 8389500989) (lf 120953527591004) (lf 8389500989) (lf 8389500989))) (node (node (lf 7600842263877932630150) (lf 927848738507571264) (lf 8560280139982768406578) (lf 7600842263877932630150)) (node (lf 35737953443865) (lf 8265042150715703230492) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977997) (lf 9298122896727891165262) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293449) (lf 1044909887320457224) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 1008885487810969616) (lf 1044956066809086012) (lf 31337759285257)) (node (lf 1663171) (lf 112163608395816) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 14966161420) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 127550328635404) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 9298140877041540218896) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 864790092555223092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395038865129552) (lf 122609640030268) (lf 1657395038865129552) (lf 1657395038865129552)) (node (lf 3178857) (lf 882786895388966932) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40134926082057) (lf 1008913529384468508) (lf 909834881834975274) (lf 40134926082057)) (node (lf 1089973376486105234) (lf 119854821228568) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 119311441748167) (lf 8043708263219759530048) (lf 119311441748167) (lf 119311441748167)) (node (lf 974959) (lf 6789068426640514777096) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 981897981551394894) (lf 8117450199120411656248) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 981870488727535644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1135030259722158176) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 990866690986868744) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 7379508356586416799760) (lf 107759387934788) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 1135024762163740712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047028777) (lf 1004423673115541524) (lf 7047028777) (lf 7047028777)) (node (lf 3178821) (lf 115454224498700) (lf 3178821) (lf 3178821))) (node (node (lf 15100813469) (lf 105557411561496) (lf 15100813469) (lf 15100813469)) (node (lf 121509793849541) (lf 8265105214304626065460) (lf 121509793849541) (lf 121509793849541)) (node (lf 1024121) (lf 1004423676336767044) (lf 1024121) (lf 1024121)) (node (lf 3539313) (lf 7748524305053594992660) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1044916484659019796) (lf 1204359)) (node (lf 126456052433063) (lf 819754091852234776) (lf 126456052433063) (lf 126456052433063)) (node (lf 8781650092016033906830) (lf 9298059833138968330294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147497) (lf 122610043666506) (lf 8121147497) (lf 8121147497))) (node (node (lf 2885902347) (lf 8053612584) (lf 120953527566378) (lf 2885902347)) (node (lf 93694038668630720082395158) (lf 918829991964557340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961290) (lf 8043708267617806041160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056893) (lf 118756382949384) (lf 1056893) (lf 1056893))) (node (node (lf 1677893637) (lf 963849490866044944) (lf 8560280143281303289912) (lf 1677893637)) (node (lf 11658900736126696718364) (lf 981883680853491752) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214564909216) (lf 74774039224328) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211559) (lf 81371108376588) (lf 3211559) (lf 3211559))) (node (node (lf 87971467575444) (lf 918839886764048400) (lf 990902974870585418) (lf 87971467575444)) (node (lf 57729259986953) (lf 900815591039369262) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501035) (lf 6375997482) (lf 8389501035) (lf 8389501035)) (node (lf 3539279) (lf 801722100888190996) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1220741) (lf 1008913528579162128) (lf 7748515307749944885286) (lf 1220741)) (node (lf 1433647) (lf 1135009369000722456) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 9298023806540972556346) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980598971) (lf 1004423677276291154) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 927848737836482614) (lf 8560181060790966075442) (lf 3154255887)) (node (lf 35737953558569) (lf 7379535384781250838556) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 981902380201885782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 828737103596027912) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 702640714760290320) (lf 1044946171204288572) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 981886979388424232) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 860261) (lf 6375997452) (lf 860261) (lf 860261)) (node (lf 3457327) (lf 990889780730806284) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 112159850692624) (lf 118761349546066) (lf 1319067)) (node (lf 1044953874296258756) (lf 7379517383576880857140) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1076488969238724782) (lf 122610043519032) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3408225) (lf 801722102901522452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 85764591607836) (lf 882806686598234154) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 123158993305624) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 679957) (lf 918844288031850560) (lf 679957) (lf 679957)) (node (lf 140754468946140) (lf 747672307484426248) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 44531361898505) (lf 105561169879104) (lf 909828284765143096) (lf 44531361898505)) (node (lf 106115288719541) (lf 963882480913006620) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733389981) (lf 1008919574282502222) (lf 121510733389981) (lf 121510733389981)) (node (lf 3260685) (lf 7748515291257270468616) (lf 3260685) (lf 3260685))) (node (node (lf 10330428896601853558792) (lf 6715398548333900709904) (lf 7748524331441874059332) (lf 10330428896601853558792)) (node (lf 125907840344261) (lf 1135017065582231592) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 882810540257738772) (lf 15638257863) (lf 15638257863)) (node (lf 3178813) (lf 945863679390810124) (lf 3178813) (lf 3178813))) (node (node (lf 2214830105) (lf 85764591550488) (lf 2214830105) (lf 2214830105)) (node (lf 129207314784459) (lf 8265042163909842763828) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896947) (lf 127556167467068) (lf 7986896947) (lf 7986896947)) (node (lf 3342697) (lf 1044916484390223892) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605869319544422404) (lf 107214463729704) (lf 990899676335603754) (lf 79791760605869319544422404)) (node (lf 3825639475) (lf 138546787581976) (lf 3825639475) (lf 3825639475)) (node (lf 119311441649815) (lf 8043744292016778559552) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105595) (lf 666607517010395144) (lf 2105595) (lf 2105595))) (node (node (lf 3422773267) (lf 1008923977362178134) (lf 972886383511781432) (lf 3422773267)) (node (lf 104466155454618) (lf 1134992876326813724) (lf 104466155454618) (lf 104466155454618)) (node (lf 778319) (lf 120959097626716) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 8117513223126915891208) (lf 3473689) (lf 3473689))) (node (node (lf 14698111115) (lf 8043591143241168617488) (lf 945863681135755332) (lf 14698111115)) (node (lf 113812943986823) (lf 123153356161064) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108541542600) (lf 81371108990996) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293509) (lf 7248412684) (lf 3293509) (lf 3293509))) (node (node (lf 1008911880453062800) (lf 117653515862040) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14765629642) (lf 981883682867068980) (lf 14765629642) (lf 14765629642)) (node (lf 1024053) (lf 107764958199876) (lf 1024053) (lf 1024053)) (node (lf 3342709) (lf 8560199058696801173524) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p31732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a62829228a4630cbc918412b80724abc09552fb82ba4be63e086fd900e1bf2389c71303791ca640387288f5b1f1c3d64753900e1d4a97bc175033d4bd610e821f002a149c10652f3a4b21c9a068c0610ad20e42066c0d1019a00a2978c53300420882977c4f90d5e143a820c6af09a2047496b925325d940fe18492ee9f373e6c22f845b1fd53e6e806846722f1113e1ac844e9f3341042338f9a9f2b3e547cc8467207d3e5622f845b1f294bbe26892c2a5db078c18492eb82d2065a8bdc45f22f54ba6233845f22f94b9e0bf80c503b54b9635384fd25be10dc3d887b31032204c3de87a90a1e06b423952e38d4e134496b92e183ca1f240cb870f8eea1c3a961c1f125854b7e0b78637086e128a96ec63f0601144e27c851286d300f41b4448f8a0a140424752db8ac2160296cc7c1100b201c40252d789f20794268850e945b28b496b89f7058627ca96bc2db05922c9a516c2dd058e0b6451652d190c6223444d92d1110d4b5676b8e6f031a3a12968c309258539b69688e6d0322064c72e4e6d9d06063473652d38ac215f2968ce791cc6063c76a52cf8072022295bc3091685113e2f6844e982b305495b52cd958a2bdc57d893f09f618dc0b7927d0f7a20643d884a4a59705cc0cf52c98a0a185c1c08488889f044c22752c796ba4b1652a807113694b0e27c86af0a1e48fc19f52c182d610dc25052bf94f62dfc03889d8a57b14cc010822286070cb418152bb8076015404447398ece1ce21b5c3f706d5305660a82d705822cca60acb53058a305295cc04306d54ade5198a05057e292a95ac10908a14ace00d802101114ac601c812d255f007c04452ad8a0a140424952ab80aa088a954c5030a0a112a953c5670ac61a6a131c20504c54a961ac8109089d4a8e31f8302a54331c4572830918994a7e2c78203245d0d1e3598346a53b0d6422746d78aa601342bc807f0fba1eec36b529b8072023a94cc2b30292023a904c561043d1cee904873a8aaf02fc124429b8aae177c14d8525042a1b343ea529783e613a49494305865a0c1294ac32d0c7e0c12949c17503494a46946928e8b7716ec2db8538a51f080c04d823ca51b47fc36c528b807e04aa944c203014208f23bfc7bb0efd4a1e2a6804304191bd63dd86f48def1d9c37b528583ee1a3433f84e50a394a0e77f845b1dc5192e29785310c9547862b491e08e67048c0cb441b8a02032c20d472186561ad40fe83468dd31ad428e460d8d6619920a0c43103de1aac27c85ad065202fc17587bd0f8620643f987110e76205c37487f12502092407380e90ba617542aa804b013600b42c7853d047a1cdc39987bb10021b1c3e787210026149410a81410c1a06f433e81650c4e0c12940c5ad065202fc123527f8d460cf293ec4f90d5610c4288527b869615141ae527981c626f293bc09b246949d62a186570b4549ce1aa85070a0a0e4228fc6b50a3d49c612780a301aa0fc2937c0a104751d164078744a4db0a4c935c03f0419147e28081fd0a3d49a606580f0a4cf150c2a39176a4cb044c22942a1864e0a82931c03106ba01ec3bcc6d10ef148f6191923ca4c300c41ae525f849a088292ec17702e60fba92dc431084a26e292cc8190e75495e0e281d701e1495627c8511032a494e3df925190261c1a91dc6092475493e31d86390a7149361958346a49718f42708664a49305ac25252478b5a1752922c5ad04220922907c50701aa483a921c4e10ccd490627c81f1247a144491fc7710f8b1f1c3e2523d83e20d0291dc327042216b412481b9054548ce31b816f05ed06a62f6811304e9069e0d381bf035148be29292330b4520462ac804f06f11b4640886d0a45748ac91752398f4e206437c52378caa168a91ac02d01c602c2915d22b223948ce3f0880f0f9548b61ae85a30ef61f8e40087e28e6348b439852318c360534158522f8a96446a3c7c78f245b203c3bb522b8b92442a046c01d002e0232914c61b029a121a913c1e5037a143c38888190f791bce3f586f2a44b1e3c40786d8a44704fc303922182c2487e312921d8e021f1c4054135864e04f430482a30c4a1d4440c8802825f18f425d4093826a0064097409181260054048521b8a02147a90cd2110255485e2c685a2a42b0d4c1db8368a427191c1805211820a040c0ed52018e8a203c3fc471d8af2480438e520f8b7a106a334c5070b7a107a1b2c35306c9199e333867f0cd147ee004800323f51c96283841a8d9b1b34392520d8e461e263dd8788a3e747cc398520b8cfa175440b920990321fb2903c80f0f1d1e0e1a9836a8d771aec3c1520586a615341b552038f06480640787d6a3ff203c39851f78f0a1e423ecc58f23ed1d2e00480010aa60dda35fc6bf0fb11b16362874aa3fb00b40188f5c8f0b1afc3c251fb8b1a0f528fcc35306d147de3f085a2a3eb168c3c791f3901e1f823cac69f0ba91c7e408871e8d931b243ca51f1901e1c728f7c74923db200439951eb8f8647a63f986e8a3cf051c0a58028a3cb05240a28028a3c718f40bb84baa3c30184111433f86460cfa8efc1c1039206928eec17302ee0fca8edc6850d060d541ab841ea3b31a1c342819b033a076a8ebd1d7050e0a0c85251d7a15a09fc87051d58386072c0d251d3886e23aa8e8d0e90b9243aa8e7cc97086226b28e6c42b084232e28e5c1f10679) (ReplayFast.packedGroup 6 0x4ebe4c18b8704b21aac0f781f525be2c8c9d6d39924f94eae309869a8bcf179c34d53a98b66091a9d3c1f525254e963b887c50a254e8e1ea86c98d921c629d0c05701154b7e26084c525be06929cfc63d09b219929b4c31726d14e76348824ea737134c3508510a7331f0c3f891e90f7a496405f85ad248e155c11580e8a72f130426386650c7a2ffa9cac62d05f14e4e03980e8a72305dc9ac533d83e24cf29c7d32b0ba54e3628992f902c14e2e1e5840ca7131ac42719330a70f01cc0759385a3d6144a9c1d32702c14e068f282b2a6ff192425f537d823a05729bdc611028611d29bcc43126794cee2d5933aa6ef0cfc9a280e6902b1bf40ae470f8e1e20529bac16f0c6e0be29b9c16f094949261e583d924922ffa9b8c56126df0154110532d83fa4cb29b6c56104414dae09f8160a6d31a8c19f53678982135c5ff816b0c56128c22f8196a6cb05dc25e53638b5610329b0c1cb01e14d7e0b584cd26bb18ac252535b95662f5c5918a2905d2024c16b811d09aa3f429acc3d90979494e0f29252a6af133c99e535583ee4d4e272851ca6a30dec20c534f823a065a3dcc37b083a19b634884888baf056c38187b88ba3175c33685d0a69b0794288534b83c64d26356833ea68f136c28e53458dd61dc2994c4e726514d0e357833ea68300ec1065253a4fa494c0cc533f8f8a1d0299ec6af067e48fc288533b8182103299cd1e901d14cde3f885d4a66b1dcc3fb53338d721dda998c1fb0a394cbe01d9302a65b14742718beca6574c74289532983ee1472993c7010ee14c960b5862b264710dc25153218b56175298fc511263b1f143fa531b8dda1ee298cc07504a22e1c05f869f0aee10bc923926301d14c5e12b8090a62b16cc12453138ac24aaa988c0e924c61752987c62b09454c3693e930ba3d603a2984c51d09ca2fb2983c77f0e311ce639c871aa60b00fc981c54b04194b9e20183fd07b213ba972c7d10f794b7e0bb8bfea5831b2c3de529980a2014c0ed527f89821472938c6c70e3149be0de87d4a4c71bb43fb52618a960f2292ac37b0911492631587b6a4830304074523b822617b413b5237802a007c0994141865a0502913c4f9244d48b61a5922ca397181c9724c15865e4a6214dc20105351b5e1cf86d69043079492a481f8696498a40ec35724e1206e163923a903313ec960450f8d4e143a409c543246d203e1919240826b0b2409a48078a064b9a400c4fb25bd0dae1ab836a8aaf0ca42ab47fb945a3052374c5010dd11fce191927e8f8f0d2c93047bb8b2e49ba3dbc4fb2491097e102825e86830c8c1a042478652091a11ec203047908ee101823a8a2313e42884373869a0dca1bcc34d06f10a8e19382a2842b080410a42138402084a124c32904910f561a783d4853f0c9c14f424586520912132c20504c9098610282608eeb0c8c8e5433d86460cf219dc32306750ce6191833886bb0d2c1ae4375869a0dd21bbc34d06ed128627d84a0894b13ec252440d89fe103224fc4fb093d1c563ba87148ee71dd43b9475d8eea1d723a1c7750e851cbe3ba872e8e071dd438146ed8eea1bb20dec7c703791c363e3870c8f3b1f1c3ce47678f8e1eda375c7c70dd51c063e3870080271d9c00947658ece1d92371c7670dc51d3e3b3874e8d8f1eec36346e18f761b823f8c7f30fe11e6e3f9879a8f1b1fcc3c6473f8fe61cfa395c7f30e551e9640387a48f57201c3d547b390261eca3acc8130eb11f4640c87d08d97206436547b190321ec23d3c8190f4d1e5e40c87968eaf20643ab475190321d423f5c7eb0ff51d8e3f587628f4720043d1479390021e4a3b0c8010ec11b7640086dc8f97203c3e546b9901e1ae233ec8210cf9205e40d867c8fab207c33e47d3903a19f23e8c8170cf914963e885248f9f1f3c29247cd8f9a14923e5c7cb0a491c6e3ea85248e331f4c29241bd8e3206f238bc71703791c5638d81bc8e231c540de46cb8e2206f2009c6cb00251b1e36380128d871b0c00946c18d82004a35ec6bd00251ae635c80128e0f079427c85110f7e204c3838169032e18b43de88190eae0a1417b530180821e0a17dc32505f50bde19282f685f30c9417c44a389f6128a237c4fd08dd11ce27e847288e313f4238447589fa11d2207c4ff081d0f4e1a783d287af0d3c1eb43d1869e0f4297fc4f90a1d142e27c850a8a1b13e428652ef83e24bba96ec32d25b90da61a98368825f140c097434786560d1a95cc35325714a8e19692a2a56b0d6495a527d83de49f297ec6af24794a262cb9288a4bb0d5c92e52658bda4992919c325246520461a68810a42b152490a5213865a484a8f1c4e123c5093e198824e883f141c20f436786a60d9a25bc503096d0d8e1a9836287eb0d5c1fa43ef86ae0fba1f6c35707d910662838418882f141c20b441d8a0e1072157c32f055d0ace19782b2856b0cbc15a444b86b2112a180c32d06010bfe19682fe88a70d64229444d86b211321c7c355071d122e282848a8913141424444878a0a121a156c32f05590ac619782b087230d541c8438d86aa0e321c4c35507110e2e1aa838a87e30d5c1f843f386ae0fca228c35908a1120e2828482890b141424244bf8a0612fa25dc503097512e628184b8897b140c25e51dd86ae477228dc5010a35146628085188a3b140428e40d186aa0342954c3592551)) (q (ReplayFast.packedGroup 6 0x36146c48d930cc2360c32b82ed181a2d1415f8c3ea887026c05a544185da4a3e2c7928ea87f0e7c2a9943d809a0de2a1dc477254950e623b83b10abe0e3aa1bc039286b04240984d8b87720da2171d2871b160b8c2338d5885c70cb4197832b26ce0b8ca1a8d849b230eec2a4836885c30cbc19582e085c70cbc195803f041a152c6c8881505c6188c6c3543584fe0b846c34271865a0cbc13982710a5600641065433865e0cc4a18c055043950be2d685d2a85b0c9431687d0a857070c0e5819ea6ef1ab40f69376a8531dcc33e49af935e328421489b2935f10c421289aea84f2aa45f183111785179e2f585e6a7b707bc06093db0a2550960f981a4a84715b41e15421818a031c01453d78d624f5a9a2d3450681507e0b4862d05ed1ba60fe86e8a83b186415a541b8d421314288541983f6486a98cc1ef084e4c62a0bc1ef085a144aa0ac13f0c0e11caa09d1e5005209a415842fb84b60beaa08c42b084a328aa07c2c9027a1824151540d8322064c78d540b8ae62e0a990c575264150260a6848aa80f07ac0b0410d822204340ed54058d4e4e360f5938ca8070cb40ba81daa80305d418253ff80e64f029fec4cf2585271e4e384310852337a4e3c9d9084a271a9fdc5bd01aa10729fcc04102611d663ac876aa68707c49a153f78c6e4dca9f9d3f3137d4fd60ba92a2a7e710c466645858ed20d022c1c5830a4e16129f8c1e108621aac26893aca7df47ac07353ed82ea4a529f5c1ef270a03a2960c4f9027e4b0428953e9809608529f3c07302c11d6e3ad8196a7cb00e404553df8b564f6e206879b8f361f0a9b3c10704e14d6e0a68488975f030405f8baea50b0d641ab84b898070f64601479f8e2a1e7a8a6c1430c2249ba603c17b03b5300e33f868317ff12f45fcc1cb0e491d6e386875a97e71bf4388470789a61c1a5f6c16b09452f860e584bc8d7f1afc3e646c9881e10342a986c907ad2f5e0b682f6979300d41ae8b87816228a63718780930708f402586c70e6d22de0d391d5034a2ffc07848159452205445b8983145220545c38431180607dc994851d180e1ad45eb830b25262f224c1ca29102a2fb445bc98303e62fe45f980cb116e300c28e851b0d0610745f083b324d12f865fc8bf3019620540f98a29116e300c28e8683083a49a40d38057253522de5fc8bf3102a07cc5148b87116e10ac5f09269034e06945ffc039010a4f125fcc81503e628a45c3842518064cc42808687034e475490880f1007204c25f6ca29102a2e1c45b8431085e10a45f68c0317c22fcc0fb9329250a147428d8c070d3a1ad42468bd717f207b419f87710ece4e445ff862b086e13248a684a3100249940b28303179128a65148bec96474e0c1a04a298982205427284e91806301c9ad86a1145207ac97f87c90ee62c8c9ed535b902a13946018b870862260a323c6470609492601c9299005148f67ee846722552ace94c8088902b205492493671566300c0fd851d0d624d6c6034ab39566134440a8bd70d5e48f29eec03d06c94d9e9b38beca7871bf43b68340a6cf20545eb86ad26ce13042718c03247b2acc40a8bd703c64bfc3e48773164748f49e18b22a6cf2fb4559881517ae078c603831709824f749618c02a49349249b38666a6b318f49ac5367a492260c5f68b8709c610c46015249980e2fb44c18ab309aa2e1c2148bf326ce2acc40a8bd703c64da43b8876724920ffa9b3d3df18062acc40a8bd703c64da43b8870d0ece0c5c9b38beca7bf2acc40a8bd7276f078c9b487710f8a134c977532d86fe106296fc1e5023a4edc96b481584ae2acc4c181e1170e10c42178c0317da2f840fe87210d6a147c28e84e309ae0adc24684c1180e2ffc5148bf9023a4c9409f88150f692e1e5c393df04ae2f5c59192df2652300c9d7932ca5bf301c96f8beca7c700e49088130a6af05dc26d81a4a5bf4b7c6018b8704ae2f5c9ab93dea5bf2e1c591825717ae4f7c0f992df26594f8609f843708e14f7e5c3825716462f5c5598a2905d2024c16b811d1f954f769b487710ece1c349b353db84ae2f5a9ecc7ab0f814f5e271851ca4ff04740ca4b87a4fe2e1c9ea8beca65b1abc99653d589d2199a984c7b30f7d2e1e6038b8717ae49fc9848c0317da4d5e0fb84e5034a4a4c0bb8bc917fe0c2c2649146a6132e1c5eb86a3130607b493f935706162c8c5e48175060a19245ff84c526592e1e1288b87164649fc4c19309180e4ca460181ef0d564e6493e93af8982199a984c25124fe07d49d78c030d6a4c229e9c1e727a301c407453978e1a1dc298cc0c101cd49fe5f69319180e49fc5eb931b18061abc591928708061304996d3c3101d4c6e2718666a63349fc5eb8ab3130607849b487710f8a4e6c601870d0ece0c5c5f6936709aa451a93fcab304a22c8c5c3927f180e1acc98c932d18054c664c181e10d564e649cb927ca4ff260c1288b87017e2c8c55981e10d3e4c649cc8be12736300c35a81fd0a3e49fc28e848d14522fb426b8bf900e22ffc992931b01d14ca63589328a79f117c0ae53cd8f4e1ef428953cb80aa00a29e4c54b0b014f1e36286c2a72b05a49ca53c582e205cc014539586224e529e1c2d714514f0609e8160a77f05dc0d253bd841e0aca9ddc7b30f314ee62bb807526214ede97c8162a76b1a043448664a767168c9d8c6e30fd1) (ReplayFast.packedGroup 6 0x176c9174ac7a96a393434686850a02071c0e7850329a2197c9438291060a069468782030b1e345c6eb8e3f1b5e195c1768ac69a2f14f41a885db1a2e195c91784571b1d345e22b8dda9a1f368422b8da69a17001c6c094b51c8a342ca66845b1c05342e0038d81296a391468583f708ae3962685cd811c0652d422d8e44893b12741cb8d629a131e04371945c936309ec049474b880e538a349ca290169002628085030011123e01c92af0261001e2478007136100263c0877b0dc61f8c05a85a3030a533a003c0071a42393400485c91c35002629e868d0d0a1404281809d0b1a172400485a30fce1b8405a81850057198427740098cae374a003c02b006a00b40038de70d26342a003c02d006a34842c68009000e393429e94b50e9636346f785db245e195c6e5474b805639342a691f90d26343c3a58d090756345a349c54d06a652d434b868d03b21a1428081cf0d26140ca6c820d052219842f780a70b3a13bc29c8127279615aa690cdc51a4200d49438e029a43382c6908d951c4a371404e834f1aba1ddc3c086e3007e36d4a6a81329b6b03cc08386b9040a36d26aecdc5296a00fc10692870a7635747014e0b9c4a00e46e294611c9a00e404e8089011e036405886e30f02382c70185411bc5382e1dc8e529b8b0a4c6e24d958a0a141c026804b1c2e03446ca4dc59b8a381e0ea8685038e1a4c148924d05621fea6f9c6090fa11d2e1cd874a9bc70d746b6c3a5072e0e847038d0f298e38b26aec35d29d635726b2c1f10d5e0d0491f92ee9abb37cc22d8e3a9a2728a41ae49b19c9a36042e48d6888831ae422087ca893b14142838393074a0e2c02b8d02891f123c6bb8d65093a11846b0449d9c9a35cc6898d6d093a07640e385031ad235746f18d6329b2340c07883a71361378e28185070736101c64f4d5d9ad207640e385030a0e0eac1dc8d631a0603c4a6b4d1386a602741a785050a0649946ae92a9089a0814298852b01e6007c6c592731a06358c6b4802d080e013435e8785292d123e0ec8501038e140c28394e91bc652d470f94f7091e0eac1dc80f129f238a47058d13080e038c4e284c3138553e622b94e8a9ef52d4a7b49b181c626c2a7bc4571c75387e28085050926387a6f1d4e908c2378a3cfc6f902c110363cf840ca98f141428394c6a9eb109c06093ea9bc752d422b8dee9b1b141428385550aa636340688de2a9e70db41e154f1807253be02a808ea9db041c13b54eb8a0214141c98496a9d3393472c85c91c61363e28285070aaa154c6c780d11c21539e40287d2a9cb109465354e3809e15641bb54e18f265252a6fc1eb0d4e4bfc96cd2d90c495376083803f02611c463d58710a9b70b7491154d98a0a141c02b83af0715535e0718407138553560c280b4a9a714d422954d187ee5332a67c64d09dd5336281850707de0fb400b85290f053936280850509263932332c68d0d0a1992a65c1c7039e06929d4c0c3275153261598272a98f0ecca5754c583ca530ea5d8510a9831b7436954bf8d5a16ac0f68429266f4cdc1a054bd8d5610c493e94bba63a1752a5cc6dd0d814cde99b876ea96f141428185d90bb635140848452a96b141428194b2a517041c94554b382121132a58c35924c952be02b838aa95b181c09f86a905b60d043b686fd0f5620140b08475073e1892a55c64903020c12a54c317062228da9b0c1bf26c1084e0278212a94f09948f7928ea94b157c1c654a38c7a12da9e3d3c704c9528603380aca93f038c05b549d801602b2a4dc09d016113ae275817709e952660bb84bea92b0274a4a54978aa60e7c0268376a92b16341ea51fb8aa60e7c8fd54938c7e19829f4c55527d152462a9839f0af1502630d9408a91f0e241c88057079147d604e858d23ea0f52a46c17d05fd522ea2987d4a913003c13254878b1e168a62bc77310192b1e62b8c5b098e2b1aa42c2650e9e1c6aa41c7450ebd5206354834098172ae4608830918151b3636687809a831fe43004d23a6ce360c691845f1a8109c61468270a6cf0cb4197829126cd51fe298852b0b0151f6025815700f151ee198832b04b1204e2c78812a3f701348fd54798e2a1ebca0a51fb880e0dda8fbc58f1b511d2e20391fb23ee1d2aa3bd1f707a951d600a91f8a8e7510439bc7370dc2510a171c2e3286651c6198832b24ae0962a37c2ed1b351c663c487188e631cc41ae546d874a1f1aa35c1010d7151a690e815ca8cf129c2255465809a01faa31c01528c3007c098545f865a0cbc198821d003e09e4298821ea8bb026c05846bf8d7e15e2a2dc58f0f955166197832b0ff5515e2cb83d4a8ab00543c1545389fe030c0de54518f0a1af2a27c9130586245aa26c3af06d1512e9cb8196a893154c1b9544780ae0e3a1ebc0a10b2e0f5aa22c09d2469485604e80b49b270edc2c14d89876e0d8a6c3c3b71b0b15241b14d83865a0cbc6acc1130bda09e2693c3bb007a0d9a61fc04124292b4e0018005047a47bc1324ab78e8619f236bc1570dad0b8e61f8d591a4e0b8c347832d0d0e07140e68d931b12067c6c1818d15a62adc6c3828d0cc2361432b82ed158d2b4e6c48d930d1e1a1c19586610cae2b4a55bcd890d1e0cb43438ab7057e2a1c185866115312ade6c4868f065a1a1c1978ab70616198455e4c3f85c61a3c1968687065e0cac14982911b0e))) (q (q (ReplayFast.packedGroup 6 0x55e2abec2db0fe555ceab986f8a5b313e496c8d8eaaf71eb43b85469a8d218929bec1df26f929462128a50a70f09bc9c3557984de17ba971c11d25c555862689560aaef37ac3aa87c50e02143c232815ca91f523c1df55758f3a1dc2238c45d08e155ce0b586caaae314c429a85bea9b3077ca6c833c8fe704740f4831709aa1fcca6cc76d0ee21bf438694d8aadf0b3440a556d82d249caab5d483063955a615882af02920882a45c13d0c12522aab3c13d25f51cce0b4830d0e6555960ba956384ce0c0aab0c1df25fe1f043df86fd24a25366a6c815ca48b13f4922862b102f1ecc40b455b8ab615f2aafc4d52abb406c18881690eb5556e2ad857a9ac716e46b1555984de0c0aaabc4d1023a143497c815aa663139499855558d321a5c908812caaa748746ca555186b20d54241554f86b60ff2aa6c26b05614bee0f5811d25f64b5a692c13f1a4a117c9e6554b8c6e05bc2515549a3ce1222aa3c4dd0979545e24495170905551665985fd17c5550e66885fd17dd55068d89171072e463aa9fc4bf0392122aa97c1eb027a54ba387c70f032d54f62ff8814a9e70194a79553b829a201aa9cd10f21fa0e5c87855378cb2195c8e2553589c24d92a99d4b9016954c63538512aa5f4bec286552d84ce48c2a95d099074a41e2a94c14d0569549e0fe93d6826b084409a5525828611ca970d2e10a21548e0f581e712ad54863118f7caa3f39a47be83a51eb9547602b8418a7b74f6c109551b886e11ca2e6c42503d61732a80c13d059254040595519891a380aa8bc14708a1545613392a2aa2704f46f555118da21af2a87c60708e954363558512aa1704f40ae55098d56142aa83c4d9097954162108c78aa07182416486248b9b1aac2e6851297e72fcc0ae5501a43a0582a7fc18102f21142a7ec14d056553ee00f808aa127116c84954f99e12462c1cc91988427156410954f783821222a75c1c124351dae0f183170fe506b63d9876a82c71a2c341866082bf058c0d6815ea9b306cc0cb47078d421c1aa6bca4f18be0b6c64c54d5a9aa535c48882bd1225535e16482d512e153564c78815057624924a8c95129a310944ab54cfa4760ad2a66c6a7016d531e26e865ea96f0184110521f8c12487c95454b5867a527e62b8624a8fb017c23f838ea8c31a2c3419460a8db36bc7f7546189c6197aa2dc017003a023aa29c609027a49baa0fc05500a60ad29ffc6a727d307ac28953db8e461e24408539b83e24e6a9e6d2fb0a251eee8ff87baa7970e7c1d29166a7371abc9d28774a5cb05a491352d98c6e4b9205bd2d90a2502ce3048624800702dc00180b28ef300c43bc5391876a015ca52477980fa1de43e3538782ea0c0a9bcd4e70c491fbe40287ee8b9b1f0c3f885cca6d307cc0cf535b80ae0e329acc5dd01ee0992366c6cd06b94d5e07b8d2aa58307ac960534783ce4e1a916c545245934f62618d3c8013026c0045325844e51f2977c02d293d4ae621393daa553079c9ff4707861e1c1a40ec3311039363e0f28d8e9abb07bc6ae4199898e066294dc545242d49ce1949452a4cb07bc9bc524589964c9240cc4cb1031143e27c850ea3c70ca492251918d4e04d2170c29305c1459611593e8a0370c44a0f4eed83ee4d1a774c1e326d13b6e0fb93569ca707949cd4e4589ba4d6271fc4df27211eee10187ba8eeb1abc3ba4e2d8a06478a714c54128d9389604d858f0475387e25383f29c37130c97748b783e622da70bc3dd019e1062705c05707664a6a701c61b26b537be2ad855d0d35349e2a48d269bd718241504dd78a221e6c20749af9bae26ba6f3c1f70a350e2e02f838a9bc7378c1d1839d22c1378e77583951dc1376e0e481c10341375e217842b084227126e9c59907e9372e26f84509b8b016c0ed4db5885610bc4de4daf88c2119c80d4da59b8a36946da839f1b5d36966e28da51dba0e6c7724dc59b9636d46e28dae9b97369476d4dc59b6a0e9c8ae4daf9b5e45d26dac3a3074a0e648c84daf874e0e748b24da59b4a3be41cb8ee89b4b0e841ca8eec851f0a3c0d14da18bce09da6cec5070196076a6cac1e902b9363e26392fe9b1b078c0f681e91215360627c84fd19d535a66b48d77824604745104d6993ca048455349d9977602fc4ec4d638b6a14e26b0c4d707b2300c28e81bf038612f434587249abb02fc21893ef24f9203e357880e9ab7030421485ab081d301e2818c069aaf18fc133830303920ab26a5c1f324d135160fa924c833305ac0cc4d3d90024c24286419983ca066269cc2c3058229ea699c54d257134ae2ee82629a4b1a9c0f593cd2829348602a8d178076023a685c7a71005340e01183f4958f15340218ac6800f045c0038d251c9a340c69e85531aae14f46ab8d0b296e52d46a28351253e34aa681d4b51a8a00fc6814d0b8cae34ca681c45b1a72352c2a68ac7875647e2409c2030a7a516a24ec107052209dc295820c8013064c05a4007800e39346858ac71026356c29e94d11ac200d424e800906b9204e5638d731ab6342c6bb8461102635843f3854d1b161b846b492771a052b1e72680071a162b1c68b8d210b9237aa690cd21255a3692690c0350a7a378c004c58f013600d40044d17958e345c6d38d9d296a11546d04d17958e3934a5a8d1708c2116c71f4d178b1e080c29e8def1b1a37dc1a886551a1f) (ReplayFast.packedGroup 6 0x4740ae923908e559a61a081b90eda1bf49f3566783da0b049e192a8accb16ac21485d2a68b07b49a25663a226116c87a566183da030435685ab08524c42b2fc6070c4959761bd92552cb7074420e5225a9364894a4a5345a68a03a2b2cc13f0d520d043b686fd0f56365422f9414aa1f04fca8753e783ce4f9a993d3272bd1020e3558082acaf0dec9fd56558cee1752041c1ef0862144a040c2db25f9000604180010101594e09481a6aca337bc2bd56498bfa5922b27c52907e9592e2a691f8ac9320542ff8b8297bb10bc2148bdca73b4e7415a55bb89ca379a807c1ed067d1cee2d685d30e76092255bc6a5201d16ce27f83290b662adc12455b5a68a039aa4fd5bb20114dde2af857a939710a49bb4997a93e0d024c5c1c303964da4ad58129284104d631e89d52c9618f4b2489a512d218fc4cb83250c4e1a242d689210bfa25fc09a89d309f225542ba964f0c0e18244e5898b05be0534a5b9231290a56d209ac6a50e420b7c4aa898b0aea04d2a82c6a508565412397c80d0e5e08c2a67c14d1c0648a4a4294ceac9f1a949bc564d84f60b92b25c63d124218f416e8954ac930ccc12c56478d524e960f893a525f9590e2af83b50afd531635594c4abd70c2c54355bb9fce0e5c7fa4acd959a30e41888c7c959f2a245aa8311166d1c3e3878aceaa7354e4af590f9072a4402992c02f2649472e26191caaa9b079cadd528b85224a2aa83c63d2a0d54d630a954caa270b24a8953878c864e1aa7ec63d2a6952de30d94fca90b15a4a5b444186a21102206c4ff08194ee61029484a0a710bc9dc4c11a0a6590c6088c70ac870afc16c8c2698230b1c60855edabda5432968d2d12c8e590c638564785b20b7452156459faa446422e90fa9a1334241ae564385ae2982b20c019003e023ab1fc2350e521db259cca8d16720c245a4563d8dba1d22b1dc72b0dfd58e61bd8e02ac6f4ad427095a0ac6b07a452f555580725552b19c395074244da19cc161264e0ce2b18c0550ac558be05284b303053d7e22f8f5eac5b003c057562b89a2132c5bc562985b229eab13c1fb24d158962ba8ae4ac4705ac0b48b3eac430c246255335a66a57a298fc6ab263e174ab0fcb4716ba0b6c4fc55e5abca57a2b0ec26725b9586ea048492ac3316342c790609d133a841148e889cbf39bc1148e5eac2f0474a6c505396ce2d241618b2a9d23414c78482291d21414e116822720a558562a5855aac272d244078b64ac232d942128b60ac1f49dc9468e24ac1b1a9c96b560ba05608ac87455d796b210945ad5335a66a575a064c0c901e15826af293489ccf399c1cb8e6ea95b07a4a5655e5a66a5792a2bc0a128ad581e0a68492ac0b07e41a35603809e49c2968c9fb16ce0b6c5a44fcd9f8e116c7e6489ba5a2226c0f8888c8ac7158c110525f8ac6497a879c46708be43cab00c4dd030557feaff8e7b08b63a02affc46708be3b7aafec48b092557ee15987faabf32d4454a83091681530e35594c2a09757e41168227209557e6887822b205d57de887902f04563afaafad0f11d7e0e9488755db9fde0e8c742552baa563a5c75083a11d3954aea9583a72bb557ceaf98ed71d960e8476855f3abe60e9c1d29126abe744b41d19148abe314f42a29182abdf176c30055b5891656362f695b4a767163c04d93b301614116026804b20892b0e561958cabdb1aaca5d55ebaa720e841cd90ecab2707a416d95e8ab1b564cac655cd821a1132a82d50d0ae652ea807c5730ba934e669c95cd05b628c27f6d00f08b63fb2630d50518c2318aa82c42b2a0957a63568340abcf109464855e58d5a174aaf1cc1d1837109460d531da63a1742af0c1e902b5577e083812cabbb0e647b555db87464202630c42518c14e3e355938ea4ff077c93f47ef8fde173aaecc1f10d5e144c91f9342abaf1ab42e755d587b21062ae9c1c103a203c2ae8c3c32b360f22237c60708dd573e1aa835307812b0eac981e903c627a2387c70f06160c5c561470f98b60c2457e465d8c5a05a4387865cab9b34e46185411a822337c2108cae98bb565c2884ac598ba0c2c18b8ac498bb2bfc1848c5cab97264c4d555c9861e30daae3c4e30805571691d9408ab87013c10a55bd80e6057a9a7c4d5269d264eade89330622264a082c039020a04b2ae0d2c90a7156fe1bd848aa6cb136c9b255bd86160c5c49855bb83d2077c49955b9a216188c8d855b783e2144a05bc6a70c0e02daadac11308a156061339581060553dea7b921aa89f56d4a2782db0592261aadac9a9124a0b044c755b3837e1472ad8c38700c556be2c6922eab5b0c3c55f558f9dea563c88555ab824e067aa9fc68b0d2254faad4cfcb05164382528d5a914a2294aad4c42b0842299aad3c30d18695696133948c959f2b3c61d83111919568e1858ac0ab430424096429f827a0a7aacfc30b157d567623b83c2ab370dec249559981961062acbc425197552d635494b4ab2b031c031559383e207940f589e49bc7378c77a91710732463aac8cef522e20e948d8558f82ae4012850cfc5050a4282aa4d5512a91563652481df159d561e0839586ab1731bc2128c6898ab05ac0b48c54ab0f508429b82748d2f1a6434586970d06561aac4c05b0719561e9538224ab0b27a40918a26ab07096c919558183920ac2abfc023025955e634586910886)) (q (ReplayFast.packedGroup 6 0x13ec27e8c87086632fa643c4fd09f23302219c36709b210ca3d1c45b1c8510ce27e8415998a17dc66143678f4205b427d84f709f234046ea8415190e10cc1f683f3002e028c3d183671bf633ec67c841d2d0e145c6634cf989ee1a0c34596508f4713ec27c8e50886710543d084ff09fa13e41fb8dfb1a6e33e41c983b1077a378468280e3009a10cc3d1837499f30fdc20a87a10b0637ea643c4151baa34043d0816d039602941f983f507ee37ec643955b0af6157c20e4c879a6e13ec27c848d077a34149b0969e882b375468087a102da13ec6438415039602941f983f519f212342718cab072a33f420e955b1c2533f627d8dd519f212346808c87082a02941f984e319560e8c2728477020b119c22d8d6b020a344267ccdd5190e10542a387a109fe13ec27e84f914ea33e403283a30f8e4d84654877713a65a8c35d806706ea341a67cc4fb09f2375453a8c87082a07243d081b1037619bc67c811108a2119c0ad8701101633c42fe8cad2a062ff415b9535185d33e66ea8d01190e105405283f50396072467c4c879baa13fc27d84f90382070c28b8cd9190e33e6208841d2d461262656c679036206ec337922088231a44208848a990f375427f84fb09f2145c66c81c308ee1074345868309f613e428b8c5399e217dc3308cf2882b375468084ff09f613dc27c8cfd08f610541fa8cd907da005c05184e508ce568467c81da882b33f423b841503ae1a6420e44159baa33f4ac6847b1a0213043d084fb09ee06c40dd84f903b63674051841501a6387c656846714ea33c42fb8cf309d24a8c57a8c53190e057415b82c9246230ba643c67909f619bc27c86fb0e02494440592ed0c4a321c15b83469a0f384c69d83bd01c6341a656c47709f613dc246851509c659dc2288019011632ac1ca83a31a0d32ae65685f7195533f66ea8d011a860fb422d84fb09ee13e467e96871c12331c1ca848d1929350e7118dd51a020d5c3d0816d09fe13ec27b84f908b6390467e8d432d1a336472b83dd2d0e122c8f380392ba63444b4fc0e313a55a361ab848d09ca55fc1fa8e572d0e122c0e8955b08395a1e23f841303b5388e22d84671ad537563d084a7095a5a346ea848d0a2a5a4c0b684f72ca2116c67e4dd59c460f9c0b687a11a025a346ea84a708ce116c6b58e411a860d5c72b969f2d520dec1de9686ad5313e4b558c9700720e8c688569f89f236d493c8c97077a3442711d68d1c46375625384ff09f2135c26e83d919c2116c72186571ba95a3627f84f92d3e0fdc26b84dd07b23804b468ce0ad3f12b425387a102da13dcb548dfb19f65a7c24685152ca155fe00b957ead3f388c0b687a1094e5aa468083572d3e1262b55c3571cae479c9bb848aad534c046c48e4108be35eab4fc37b0f4205b46fd8e57091607442ad841cad0f574c2454e578aba184c29c4d019a020f7c1f28e2389fe13e465c84d92d4d340671185990b3614bc0b684fb09f234041b18e51891a331a711c4ff09f613e41ed8cd909c6337666d85f719b934063d0816d09ee388c24685150af634046fd869b08f25a4a711c4fb09f2331a70ac3db198d35fe23b84a71c3e14d42254d5587665a1268fc25329091e862e4853f2d3e1e8470083a11ca21184233845b1cae35fc7218d1f08ee3854a2486bb0eee0d7401a8d549a3f042422684a707f91e866aa816d1ca2362c68f83a72d3e13fc27c80e308661e8435d920728925a1c70a8e2307560fdc8fc8e57008211946bf56a7997a17dc65d56a588ca35c23d1c7a30f0d5a7e699969f0a7e13ec27e8e011aaa00d4b52845b06ba39447118e430eee118435d8e572892129c70a8477197d5a9601a96870f1e0d72b51c4ff09f613f427c8ce506f63362b50c6b128315a7e0b6839307420d8c700569d8d6214621b2c04306c95a6e23b8e12a6b70e249ad8d1508ee3442b4cce3d08ee391a0b6c54d02d90ebe02b83aead2f007c09656958fc2485a0b6c16d1c02152c2e48dfaad1f005c044416d82da5a3c2e484611cad5a3e0b6968f0a5614ecb4a803508b60d743bb86bb240e5124b4385c91c8638547118e51094e11dc225569582da17246aa5691891a147ab43c4ff09f65a1a0b6c16d0a963474b4884611ca95a4629d968f08b63904295968b256a119c6bd568b894e38843e38777240e5a2c72d416dad1e14ac27b816d0a96340401d846108ce116c72a8d7b1c824ad4ad084ab033a2aca0b6c0d90a7613fc27c969102da0d72b48c54b2d215a3e29383930a965a3c1d183a1072a34747258e13288e11dcb49c45b1c815a4601a8d50ad1f152c6fd839b1bc20e9c68280570726345ab46c6571b915a2e27f84fb0b1a0f421d7c3af011d512627f84fd28915a2601d8088ad0f02741e9568580ae345ab37c3f71a6557061a9835f2b8105b6b378432813f47fc04f823d02da1ae2b41c02d00f95a061d683f72b3159fe2d584d1084a53129ecd50d27b211d25f8d3410a4e4dba397c43108522fc2059c2110e5e02caa6dc1e700e2536ab3dc0612cf559f683a9081073e3a5ab3dc569071959e630b8488a72b54f4aa2475b82d21d6c9ca553d8bee54f2b3bc5e90bca1a6ab3ac6130d3617a4245567383be078448d5671949e26b40388b56acdf1e8c3bd5315824e04a40664dbf81864c526decdbf1b7a076ab36c1f12cb159ae33b8624a473) (q (ReplayFast.packedGroup 6 0xd9c0db810519ca33641c38477082e1a0c3458c52870f0d9c0db84ff09f613e40828cd909fa33940d896a319520e1c39280cb085e274a34cce4108b6117c6a1438789f204140db84fb06ce13f467284ff19b206c4b518ca9070e11fc48187a102da1a6421789d314f236743c68af5278a00ec6a5478d89f613e40db810506ce13f467284ff19b206c4b5187a102da06143c64a7983e61e360b184fb09f22bd467984ef09aa39446b541b1882e106434881d1091504161b387a10f1a04140d88cfd082e106434581cb097d06c63c6836714f2105c1b3878d14f20d640db816d18fe06c253cc10507261e841d883ab076637ec68e854708c25a2c72a46fb89fa13e456b8a7883631e340db816d09fa13e40d8864199da17dc6c041b186b21bea082c78d036e0d9c0b684fd09f206c408283590c82310c37d8cec98871e341b381b703620414320835902da310c63fca7909ba1bec6434c4386ce1e340db81b1020a19042dc816d09fa13e423b838f002a47e46608af189ba0fe2320c4fd09f21c9420b81cb08ee33b47228cc0820b06c43c681b706ce05b4578864106aa04146644bf98c7a12fa082c78d06ce06dc0d88a6d09f2041465884dd192d04161b3868b097e52643c681b703622bc43208a6d0f4205b427c842f17f2137408289da97f306dc0b184f495e329b427e84f919da2b5e26e8cc0836306dc248836717f205b43c6864106aa33241b3878d17f2190423e8355132e06dc0b681b109f21a2ca4c8af115ae310c6b185ef14a6096c08e955e95e305b40db878d0f420d9c57884c117f2265c320835508fa1a2ca4c84bf085e31fc082c1bf24d201941b481052c8637ea63fc68b036213e449e89991ac6248c2f7811d19fd2fe60b68367036e1e341ac849108ee110c5f0cd63082d2bdeacc842f13992bc65368a7908ee124253cc41708321a2c5f04a6d896e12e43458bf88f1b06dc27f84f90f1a270e67085f719bd265e0c0937e8f1b13fc27c81b706ce1e843c687a389ba32e23c6c4f909fe53f4575863d097a06fc27c84ff14ce047466f8e23056e0b6c1a38c788df7110c6b143a999ae358466241b7836e1e8427d84fd0752339c53685f719d24ca43588af1023a388c15b82db18fe07f492643a9836e0d9c27e83a90df6358420a46fb89fe13f468243a98d6232ea0dbc7a102da12340db85831ad506de651816d0f420d9c2468997138613ec26b84e51956327c20d841706da11dc53c87a109f606dc0d881bb19ea29dc57b89d5023a01cc0ad86fb0dfe49443c6934f0752195c3d14ca382da1e841b3848d132e270c27d868326aa556c6b5851709ae32ac64f8a7914ee2bdc217811d13aa35ec065955501e129e63d084fb0bee29e46838b7c993f13fc27d8cdc9387138c9c493d70dd235ac0e18e131386556c39249c389fe13ec64f89c319b6299463b807305b632b24cbc48d06ce05b44cb86b11946556c6528cbb89b256cca834ca589fe13ec27b88ed196e105c392847d070a075c927869a994712340b68363132e1e8427d8d6b1bf6136422d8c951c820e54b4d499782da12341b387a109fe265c34185151ad615ec2af84172d4d265e4cb83670f4205b427f84fb0362328c7768ca5197629844788ae519a20474a9e84d519921a443458d632af2110c2f78c4d19ff096caae4cc9882e1c9423b8385039610cc25f4ca58bee298c6838b68994733242fb8cca932f123464c85f71935191665185f719491906a9f841688671904322853886cf0d9c4cb8433091a160c704443386ce1e8467f8e55086611846fd443386ce1e8467f8e55086605b43c18465008235ea67fc43302da36241b38d011b9213fc27c8433197213ec66383e7132e0d9c1ab816d09ee11dc22284b30886358c7078461083a35d467f8d4d0386032c93c92491a31372622d84611c7934061b384331bea13e46e486590cce333a4cbc43309fa13e46808cc08cdf13f427c866f05ba2dca337c4fd09f219bc6408cad04ae27340388b728cdf19e40d8866f132d340624a83670dd210cc3d084fd18d6330c52d82db1c46119470783b71ca910ce27f84fd1bc210cc1ec836719aa13e46698e131a01390e16d8e229bc3378424685831c8537866f0843307b213fc27c8cde9ca338f422d845f1bea30fc6ba4e439bc210cc1ec83670f4205b427f84f91ca2337a6f0c43307b20d9c3d0816d1bc2390c728c48d1ad5390e27f84f90bee199c6704de188660f641b387a109fe13e46f08583076e299c7078e2305ba2db2707c46708ca37d26f0c43307b20f7c1b38357091a05b470986e90f4213fc2fb8de118fa329416d8cad1c460e747074e138d6218f432f4de189fe13dc53593d70d6218f472b81c528c21a6a219c3670866378424685831c25388e33c81b1037619bca344e0f88ca117cb4c8e0e932f0b6c4cb4e1386ce10cc6f0848d1c131e840b68d6a9a0f01dc6834de189f613e467883670bee199c6794dd5819610726b5ce5508c211946a1cdfb1af6344602091f8886713f427d84f919ca1ba463f87a119ce13ec27c84fd19ca19e40dd866f0bee33a49948a6d15e2047416d95530c490d9e27d84fd09f20d9c2198d1119ca138c69dcce91a6f17dc6734d1189fe13f427c84d707b2334a683c2dd1959341666a8d018bee335a67ec3ab07625a4c6fd4cf989f613f465f443386ce) (ReplayFast.packedGroup 6 0x5a3a283c0d91c621404283840324b619be2148cb88c8b51746d3464188622db228dcb870f8d12f62838e311ada0e541d18e4d1c224e4468d4449a90a0354b3d4445810648fcaf444438986386c9848800883705dc0fb84db03451056264880087cb132c5f643bb8f661ea21d4d57302b90e3e35884d90a3105ee0bf817a870f07ec28d4367856e1c821b1c2df0e4106de1ec83fc82db06043248302820b05b43d08105036e0d9c1c383632436070c1d4838f0e4a1064725837b2ab50ea61b3810506c606dc28c84d909ae0f921b1c38706ce06dc082816d0d0219fcaa883630752146c0df81c1097a12ec9648489070611141dd43a9836e0d9c26b83a90d620f9627f96a686c704141b383a90d621e8427f83630c8a392c20d939113750d8e08281b706ce0e1c34083a90f4205b41b191f909ae005428d81c10912529472543d18d061a04b2e43a982da06dc3d08105070e1a0c1c7841706f61e321c3c367036e13fc27e838719aa3584661438786ce06dc082816d09fe13f41c385f70752146490d84d90386335c1c78724875317dc1b381b709fe13f435883a8871f0f941dd438786ce06dc08284fd0d06146426b84d908290d9e1c784fd09f20d9c1c3837b14de36041c78367070e0dec3d0866e870f0e3c08281b7070e0eec1b384fd09f2105c20c869103a2495437d8640870f0d9c08287a108860e1c1e8444382da04140db838f07ca0d9c3d08e4b075a105c20c869103a2033c0699255071e0d4c1b381b702da13f427c8d63089200a41b08cc087a305b408281b7071e0f941e88a6d260235241c78367020a1e8427e84f91c9634541d6968101c61a5c4e643e587b21e0c02096a51c8e129c1e8cd7108be38e21c7c367020a0f943d1838f06ce27141d684ff09f205b43d08105036e13f466988f907ca1a641c984fb0866270c22185390b0e383468a8e1d009a0dd43c3879307a1271627f87a107ca1a6468e8e211aa2396c071802d2449270e25f81c9090a0eb4725417b82f600a234cc1050f42392c0b6838f07ca13fc27c88f909fa334c1b381b7020a1a6422187a30a7211141ef94548f4713f427c84ff19a64b24ae98a6716da27140388d148d330d9c1c783ad07ca13fc27c84fd19a6041424295d3138a34540718d48888b111422184a70a720fac01480412d4a391a1c7c1b7020a0e3c1ddcdf108b6118471c84a71c8d0e3e27f84f9138613f427c84ff19a606dc1dd88f906ce04141f283c10792157c0b684430a720e3c65c43bb89fe13e40b68105036e0f941b383c90782157c47c8433077612da1f2c7a1020a392c9c8836709fe13e43d08105070e13f46698e031856299c1f28e0f19be0b2471143e589f213fc1ddc9c3036e13fc27c87a2871f0f7c57843878776392a1b3c10502da13fc27c836719420e1c20d83691c1a0e7468a4387870e04143d0855f1c950e1e27c84ff06ce3284082816d071a00541c391f91c72116c6f84387871a0054082816d086a47e49ad83a31be10d9e0db810502da13e41c38359071e110c1b38d630d320e1429c83e50e4a072c64b8e45196217dc65746999ac6105c20e83e503a259e429c4367870e06dc1c7844306b204140b6836708360d8c1ec8be0883737c41ca8e0c86cf106c1b3838f836e041427e84f9194e321c1ec8699071e106c2af944713750e3e27e84f9194e06dc64383d90d3204143d0816d1c96157c1c7469989fa13e457b438fa8ea0e3a1c3c1b709fa13e41c3869907b233024ddcdf10746345234cc1b70f4205b44dd84bf03961c94aad8698937706dc27e84f9070e23fc3d0816d0d1610cc20b855f0d310e1e3d0816d0d32041434b8367870a05b42c041b789f20d9c27d8105036e13f467284ff19b21a5c3d0816d09f613e427e8ce509fe33641c296a3070d1a5e242848303a21a4420e44f78592487a1b3c4fb09fa0d9c69d8367036e04143d0816d09ee327c1bd83850af61a6219ed39706790d9e082851f036e1e840b693290d62146490d84e3038233e491484f7090e185c1b3837b0b02106a1b3c4ff09f631dc5748a651852336c08e82c11c4506de08284fb09fa06dc1b3869719d21ac428c84e3197d1a5e27e84fb1a6e0d9e08281b706ce1e8427b837b193e13ec27f83670f4204140db84f706f61ac428c84e3196d13de28f84ff09f613dc0e081c303ee1224348841d18ee336c5328ae9023a390a27bd21b0d021a0c35884892cb6327a240c37d0b72107220dc1050f42392a1b3c4fb06ce04140db86970836325421789ba883713dca0c81fb0d061a1c358851b021a327c279844d08a2106c20e8535090247740ed4367836e1a5c08287a102da13dc1b3941903f61a1c08684510a620e1a1b3c1b7020a13ec4e985190d620d9a4e9c1b709c613ec1b3c36719551e361c283868d2f041427d81c324361ac46558c9f01960d9e21789d50bee275a0dbc4ff09f613e466c84fd19ca0d9c1c281b7020a1e840b683878afe392a1b3c4f909f606dc27f8cd906b204143d0816d06ce1074aad8e4a86cf13e427d84ff19b213f4672810502da0744b3c84890d22184c20b8e150a7106de27c84fb020a05b466384f909f613fc66c96a327f62edc27e8ce51c0630bc1ac8e17036e07448f3814b083a0d8434b83c100722de41088f98836f59e492a86910c26105c1ed8538820b13fc27d84fd09f2))))) (q (q (q (ReplayFast.packedGroup 6 0xe848ca48238a3e13ba3ddc03528ba1514689446d86a60d546f1846c8a5b099c15782ad0d122fb2236cdf51bda573c23692bd0f76208c296888f20a2089c674452d911e08b4115852d20611eeeae7888f10463a3c78182290a5a3b0a236d5cf111e37d43dd846d10463c0c2a082291d1e4bc411f8e6b1e0a3a7c01a87311c49208eae78df088db0d5477595cf06b250244728efd08da37b476182df11aa215447381e90d522c8a3ddd5cf1bea37b4018888f10460d241aa83591be21eec674852d222643fc7a5911d20ca154c04d8e290eee32dc409452d8a5a49b46db47bb86a60d5c1168227213a46948e390512be21f1c9788777047e1eea6fad5cf111e14b41a9853311ce16042ba91829be314b4299857e9bdb14b400d820c9bc316b42d58dd9915235b44744dc983d20b5caf44dc78ab2570a6dbc35306b23e6a6d8c6890cc136ae46294091201369e26e88689b470d541ab959897f30d5c1ac8bf89b3b02fc6cdc1ef01cd36261a9835707f9360e0f793ef0a2136060f78431263d23561a9835707fa235241ac253106935ee26c88689aeb0d4c1ab84e9080135c635280c1085216ac2ba93109adf0d541ac813d027e35ae461940911fd27364758c29120f502445e48339066502441d48e1837e4932415d3ff1055236ea5d850a91b31a94355890691af07d41a3483584a220d2439c865281221ca467c6a50aea536a434c35706b2528a420c84110d122369b193bb0f6d214e1a9835707f120d64468d6d11ae16ac41a842901820d4c1aa92b311b2238434f8d6b10a603a482986eb119e1fd4a1185d491b34acc41a8d6b1ada235c21480c111b2273446d485383ce214a4e6c0270042009400d89cd09c60d4c1ac8edd1de6115477b48d99ade23640f780e923d21f0c261927c9adf0d5c1ac863d096e137446a4d6d8b7a0d541ab80d5083d35ae41a885300e222326a8d1bb08b6460222ec35306b246ec8c0845d20292106420839300420d4c00d882d011601cc6a88d5f1dc611747414d5f88b2115473d4d5186a60d647408eff08c63b7a6a7c17725090a3e35981f5051d19a606a8668851f0a3c6a241a382e2049c0d14d4d89aa2b8a6a4c2dd05b229326a3d3090f6d350e7e990f908ba445a69dc26705d12d662128b589a6f45c423390049a6b079426392e09a3b04f416494069a370b5458b4d19886224ea68acb531a0f2d0c1858b829a0b19fc2f74d01894e13ba1f4c0cf07d11c1e218870699ff1acca494cfd88ce406267dc03506b933e60c6800299d333a4233901699d30a4c88d44f1894e13c2673c03706b9339606580c507e1337e35884e30a31337611f948499b70bb4a44823c87d30fa43924aa382d62a8a66cc1e5098e144266ac4e9080533260f79530801b177413f800c997f186ca944cbb894e563239bc737251d32e61bd8dd4996f01341a886bb0d7210fca1f4cad8a9649b2655c59b095a0fca654d67708a1329e2538450994b09ecb244ca389a2203a650c3092695327e16095e4957b57149184aa383ca131c28693090945075e16093c0838b071464f928701f507160e28db11b0638dc22f93671add071617181d30d1e075c34381c5039a0cbc1958dd915460a4c6de82991c9e198432b8c33182e0b6459a4aa39ade37640e281cd1a8e067c0c68dd905c61a3c343832f0662393c330865715322af41088aa2993f393c6a3845b1c6e376432b8d831b6215146d1948723e6510264ac54b04f60832643c53508a131fe3b8879d085216ac060938b07fd314e28293aa988710a4b0447b984960882075c0cb2ba61ee2072c0e5035e03aa617c6a50eda1dbc40287f12caa1892614c327027a1c52604ca5f084a29625f6c1c90605272e06089ca97c3185415982b504d60ba25dbc511261212925c7c6432ab12e261bd9598970f10c498e927c95ef0b6497e4af185be52da574c5dd05da098256bc5ad154b1aac041843129752a76254844a94f343cc7e64a6d8bee2c92532ca65102a0b7458d4a6585a20b545b34a29aa7a550a4ebd58d2811274e1dc93dc939b2354014485790ae00a24e2c5750469270e4e1956f14c1270e16782db144526ee0af87b383d24f0a3d4c6a30d5233423d0c61b092917860f496588bbf44b4893839b22490cd61d083348af728a400145078aee15cc5b34337806a49ea19acd1300050c8616b8a7e85c314bc294857c850314bc294857a84fb380ca4294b684e309a4156425f8a92157c1d6858084874f140cf40fb8f4236ac1388cfb05c60cb4190832f06560a046db82991a6a1ecc6e38dff1b36302413e9441066a0cdc12182410e6a1b1412f826101fe03ec2f085df24dd0a063d08dab05c2357c07b828104f617743d08dab0f6637fc6cd94a71a690a061708d5f0f4236ac19681c5039a1ecc6e3819f1a6a0a040c68aa484e31ea428382711b55141e3d48dc705c2357c19681c5039a0cc43d985071a691ea63d487a11b561ecea378dc68f5336dc196832f06620cac5c48b8f057e2c123d1c033031a02d23d0c32d065e35649b38ded08be357a322c311186d141e0cf818d1539098e0f481ed124500362aa8299045215e43eb91f10e8a08540068262897b53a472c8d4f0f4237dc25e803524f61e0437186450a0e1e866c98e48897b0e4c25e86fb1bed1e36101809b0d711bee021964a8d330804b014697803a) (ReplayFast.packedGroup 6 0x362441d43498d621472112c35506b22324a0488ba832f216c28588f30a16065c43c82251212139442942258a16065c43c822511e23824192835506ae13e43538533120a05bc26184b70f7a1ec43e89373094616941a4841711f50d2621c859110520d241a983550b62102c2fd845b245e459a299c50b032e21e46a784df11e512de28781eb10b908961ab83590c4e18dca4c8904832f14dc28582eb11e2009c01083530a660d640b4885b10d212dc48486a703ca4bfc3de87bf0f9249443b988170eea20d4459885904f223141128871032e045c7ca8211114921c61a9835905e60bc482a845b20b5216642d850b0eea20d445988d511e212dc48481e50d4e21a497f87bd0f921dcc40b862706ae0d6431b8905097e072c0df87bf24a21ccc45c925905be2164179924d23b64ea447d485990b6142c47884b7121205a4971885c8eeb23c4285885b096e24240f286a710d24bfc3e4877306121dd416c88a4902f079435384f91c120c943e885ad116620d4184833e896f23c4285885910b612dc3528816896f0d5c1ac86270c6e241426b84b6902f23c4192850b10b2216c4348e0906aa0d5c1ac887111f635b46b088b3036223f448285ad102e2402438c4ff11e20c94285885910b621a4704835506b216ac33e87d50e061d9c42984d7120a20044809409118a21741648dab26f921a61ab83590982132c268890512124a1425b81bf0cfe147242dc5f711e12166285883b91e217dc479450b91e2142c6bd8869098220ec42c885b04ae23540f1830905b24b0c6b585752969216e41d850b10d213041ac8e2d1af60bac12b889a90b3142c1ac8e2d1b4e21ba41dc50b06b238b46d3883b10dd20f6a88807e907700942858da700362fe40e581651af60c944788027004223bc41b86a703ca4b5c67487c91076215c27c835506b24b044e6483b86aa0d5c213841911d120ae3038817902e200227bc6a50ae613da413c1e92bd1142e413850b26520fe441586e910762352417c6a9105d20ee47886a9004e0084012801b10de215c2658309105f0b6cb0b482b8a160fe4994886f0a16209c478882b106a20ba41ccf5d1067116c7bb482f8d4a13041fc816f0c6e13ec19280270042009400d835506ae0d646f088a9105e1d9c40088eb281206c442b88bd11d2077ca45482f8d4a0d541ac8de10faa181c304890711d520ae18484c10a160fe40138021004a006c9a587710e1a4bb408e8856904f142c47683f986a60d5c27183f88a1737cc46c864d064a23c41a4850b104e240c71b84f9105623dc6b68da3115e20f42d681ef0862020c56b87bd271e15bc2b886358fa218c431a922e905713e471b832506aa0d642d5842510561f4431386310c6a20bc43a81e502d24b5c3e4903f106a22bc0618859258230a46fa482f884a16ac413864d105e56dc3e187f103e20d249c785d50ade38c2417c4e90c1a2352415c7bd25ae35d443a450b91b20c94478835506b213ec31b850b1ad637643ea8767105e230ca0488ff086e20aa417c4fb11b237644788d6b0fa21be4412885b059204f49be482b87ca209665b88528ba710dca92450b91b223c42e988251b46142c2d585ad1156472c2618835117e0b0c6b2450b91b2174c412882b084a18dc27d832511e2472c261850b0f7a1f4430488db0aea2252415cda3064a23c48e588bf0c124b646ba8870904b18dc27d832511e20d541ab8359239620ec4198609104a1f443de882b084a06c441c48258b5616b441c8d6d105d174e0b78637064a07bc2188d3d11e2020c3de87b1086207bc27d864d09862edc2518439114e20942e986090fa216ac2d688f51ada22b22e9c0830f861fc43de8431069238e43e885d3297a18142c68e318ae248ba453c0830f921ef40f7835506b238c471c87d10c06122c09b8715017e03044534e398b5616b4453c8bf1ada229a718c0830f7a07bc30487d10b5616b4718883505861112718c35506ae0d640d888aa9be7236419288f106aa0d6471888ef1bc223b441b91cb09f2130c31b927d1be623aa718cda31c6223a271bc35506b2181c3048df49c6313fc46c832511e20d541ac88ef1bc223b48e584c3084a18dc47595091be750243de8df3117938a690194909c470d541ab83591ffa400c2038ff691e33624478443d86de10f49384e1d83d64f326f5c83f1a2613ec6f687510d9638746f5816f04b64fd44664e2191ae235270ec8771bda20fc0b58d130d95386e97c850e905b077c0f3882c9c130d541ac86071c110b4616882dd102938560f7930a9c2716b4a824e118aee10ac9234d6b86aa0d6430386091ad523f627e84fb11f9344e06080bf1a25383e2ba965e9c1b0c4497548bf86aa0d6445f940911e920ce1aa8359106536ae1aa8359027e04f46d54e098c1236aa453c35506b2229ca0488ac912b0d541ac889528122212439c35506b2181c30488729bff19fc9264df7810223526fac8fd28122302621c5ab188504062f181009be31a8c9a24ded86460ca441a88b09bb316ac2d68d1391f235b44584ce9818202fc6ec4cb790ee13a44774beda896403a242d4eb0909239e0f1816b032d23963ac901a88bb073c34d445986a60d64472845d08b2118c8bc48e586a60d647f5900d08aa4052080c10104cb0bb413291ef25111e3e1ca840719f61e3ca4a488f82ea0bfa42ad541072a)) (q (ReplayFast.packedGroup 6 0x32b40034a9da9a60fd24f1c0e30a35270e2b98577152d24264848ada8ccb19944e185010a060fe44f184c309922bf24f1c5030a020fe457c84cf15e92736024883c93871304a654997938631c452182d51799262e4c58997198d19962608664932f1324667498b899e130c6654909ab3e2b22308d4a913c60c2c4f243038c225492045c2df06065604158867f0115241ea428e02920b50fc1168e28920718f4a6349018db2510a47fc6ab0ba91f6605f88ee8ed713343b543d787ae481c3ec48fd8d6a4d5202fc05f1b8923ee355934c83030604324956291f3232c0d048f78f921dcc04048f581a600a2479c1b902c11dae0b5930f035a1daa478c16b03ca2eda477c43103de4c32476c42929a11c6638c83768ba718f43304433808250d2109d20d042508962e982248037006c21948eb8036395a0bdc01b02f5090e00d824291d3006c9e248e38036262a470c01b2629236e00d938091b3006c6b148b7803622da46ac01b2841233600d94128b77006c2dd48cb80364922464c01b249d231e00d91e4918b006c8f34029803600a229cc01b0a710ce609f833891870f6443248c1869633ec01a9332917f15d461748bd8a8a207a45dc0f70bba4ee219cc1e90671219e43383fc88bb073422e48b989260f1a0cbc1e5032d14ce16c85328f1f15143c748b585062ba2222c1f1088922ce35795b6916317a454e48af8c7a551a131c1f104c509c60a2827087d316d41f44105820a359a456c1051bd122ae0828d0c9153041471948a7820a38ba452c1051b75226e0828d3e912b041471a4887820a3862442c1051c4d21fe0828e0490f3041471540cd8036033243bc32728a521d60f58d248cbb0c4432e487383ca4b82438c1df2aad21be0ef934e8b9b16ac2e64869885a4d1a0b8c1712b55219e20184df07e92196065872490c71ac49cf485d820a367a42dc1051b59216626387b685f318f4306423985ee08e417c4857820a37423c9c79328ad214e0bb84df284921061d88580907f4a248ff9694907700d4a214837842215d48c8483583ea4efa14dc4d70dd108e611c829a905b08448f192f3046920a62ba85d4904b07b4af4481789ca47523bac4d707e91b360e8824e8d3307b462145d3877620022dbc07102bd16c615782ad0d02022a2c8c5b7049d14ce2ba853286071a2434088e106051616acb8ccc8a6f0e642a3803105321b346e3453383e210941abc5ab06ad142eb2f8d0b2a1d139e18a8ae6890b08ac7ca446d8ab21a6222cc6570b1e102e018922c87f3132c26a84d119e50d667a99147031e3f6a1abc6ad266d0d561aa8ecb073e44b21aac399072e3b5a1a9d361033d0a860f493271b290a3e35793a4844b18442e9419789a21cca045c1c12499009e1d2908680431a8497f401b91e2008400d82db0909006e1ac8357032e265c236802107f207ac47886a70116009c1a9801b06aa089409688730542143c3e086fd0ea620143128f9b09265024432940f1a3a08ac4314225832e102c9fa825b0c7e0d641ab899700420fe40f588f1044a1164ab2828f11821dc426187c50a1d11660458537004e006c1aa8359026209d4b0d8db6851f065c0ba840b27ea18fc1fc802111e2559445e84e9051e37da112c1eb027a55da0cbc46d00420fe40f588f10116102c0cb835506b2231c43382251b4e13a446584c30a1e1f0437e84e702ba045c22c84931bb64ed424544e78042102c47882b705b63882112c021032e04f409f822488db23c401084e705b611b2273c48508db23c41fc86a70042022c1a9835506b24b5c3e0880525f64b7c09b806508da1264249848b0c06508c3124485906a00840cb88f1056e0b2416e82d5110a4bc429943f98042022c205819711e223bc4668ded1ade369c48183f9107e079c689848511aa1acc27383a9056e0b2416a924d118622d40df951489cf022c47788250815121604583f9107e344c01081e7081623bc6d38903032e233431f8d6f11e237b435482db0bfa22d41d488772aca230c6f58584875313ec1d443f98116102c4778da7120613ec0108d6f1bda065c46688f11b464a5c47c887703be04740b583f905b62fcc061825311610fe6045840b11de369c4818197119a4a5c43b816b004204740ef8da311f213ec6b78ded106a235445886b303f2030c92682b717e50a8615084c309a221d2150c8770996240a012c6b30cc100860138021004a006c6c488568117102c0138021004a006c04583f910ad022e1aa83590b22102c35882a10116123424242a186aa0d642c894090816065c4789389118e22f43ba8609027a0b2443781df023a057437c87510542096c96e408b86aa0d642c89409081623c404584e309ce142c45e8837105a21bc27d8327027a0b2467483a9823a0ea2045c40b01160fe4471408b8042006c04585b10816065c013835310a6231c41b877500e604b440b8d5f023a3a0a2d8c40b07f216c240bc027003604b442047758c7e1ac427386628b631644205835506ae0d6499481b10ee9164620583f9265216442d8877591d221bc0138021004a006c42b812d023a388a2d8c40b07f2142c994886f02d616444758d7b11fa23c40138021004a006c1aa83571ada566420c88a9106e02e419481e110ae04fca3c4591a3a6142a299c8870a5a21fa285c19706ae0d64463899711d912dea60807a8817) (ReplayFast.packedGroup 6 0xea228dc0310a3502ce16380b2993f16b464f409f8406027a91cc13f247121d63538874a5f31a9499043358a820cd2979c61b299d1d6e188875aa5e3483ca4252b398e217dc639518185ba26a27f5d18108ca3faa3bac77507f93ff67fe83fca3cb507c8f24eed918e0ac269cceed1a714a5e95992991aca4a5a976c2db15110fbe1f683ef0a5e007411052eb85b20b5c5344eed9dda0b5c16e8c8a9a732d445bf82db1405304e69c8c12a5c3043c0ed52d9a1b643841ca90dca5af09bc18052c995162d7c18b8b46959f2b3c9644c17982e2932721ce43140d2b3e567831706122d12964ca992bd62a2295ec26d05fd4ace52f8c6f199e1fcc57152ad8fe6333a953c6670ba613b28bdc3091889303e0f58a42972b2d1c5ca8211181d38ee71d917b1a152f8e5548bcb062e2f8a654c10d19514a6626784d115cd4a5e6398a4315961a8496f52919dee055c8034c5398a61a32942c1e3068149e616582d910294956ac685e508a1493e093812900512c8e09f8b22a49307cc078523fa6c25092910d2211dae089c81e5221845a08a47454335806a0cd290fced3073a44d240fc2e3103d48766c88402920f241c65f4fd19fa2290416c8a54a43340b41158eb8a42307ec078520d834a069c01c88e8a407072405388c6a3e7113c7cd51ef85fa043c13c51e7957a124a8f2c32f118e00a40ed810f056916ce06185b2982f2d541628c16a3bb280c5a882c11661476e34d812c829f2ba40a751d389a2133c54c51a59706281c5aa8b7722c30b6c2f04855803a0e421cdd54110aa45841cd91829e332d5c78c8b9aa32b332cb3c8538a2c70b448b182cb05a6292a8b1d1631029464601e83ae8c2f185c2b54e378c2e38da8b1c2dd05b228828afc9fd16960ce45b55131865a076a88ad12d08ce3f7a87bcecb08ce39e257cc4c315f14326afa905ba0b60e9c1d190f8a10f0acc15a828d05d1416e75c83a11d8d34ee1598d3b0569414689384671fb540c646382e6a01f27f45b782db16953ff61fa84af08053fde052817b07e93fb616e82d715a13fa681a91031f9a441a7e8c2dd05ae31927e6c5970142101ca3b874a9eef52dc24a4f198422306277ecbeb1aca2f32236c34d08d93bb6b148a489dd72d1c1478b5a9dc72e04aec8b549d33186c0a682b3051a32fa747d12f08ce3f82741c9f113ee0b3c5024e8193f62d945b388f7169127b630889ec9cd70b7416489469ccf388c15a4e5b8236205272cc2c905aa2f0272bc6a50c49074e34a81d3091139463448e509cab3f2c23390f09ca316747114e4f996e4a72726c3dd0e49392e6a7821c9c9300fcac34e479c461a32720ce411cce0e94aee4e45921a0b044a34e4385822cd2720cf5b1ec60e7c7324e3d809a154c9384e3b88ce342a629cc530c2e14e271cca2705922f0271bc3810ad538661d2839f22be115c8b14c13982638646454e3583d6245a482c623120938ce086929c9c5f3c4c22d8f189c5b119423390f69c5711847e84e2988ce11948c04e279fa2117c88a4e238c32185429c459b8b361a32710c46708ca46226f4cde91c423b341ca8eca9c430e741d191249c330b2452445df8bbe58cc8a4839722653826a7c93cb1dce0e5c7774027acfa38240138e989c130e5c1cc8ea09bd7382476b8deb1da138267049137073a4522704ce091bd70e6c1d38ecc86ab0d546f591249c130e7c8994e07aa423d22702c12711a90036311853f001937de1e1847f079137d61a6834f226137ce0ab8fdc9bdf1a24348859c9bdb088c47488c703b5053e0a781da9bd744dc1d28ecc9bd344cc7688399224d378608380289bb70144a8e4dd99bb22444091890a9bb30474090892c9ba34a44a2e4dc5814a076a6dec34d1b4d36ee13d82749b6f0c7c6d6c7630dbd36ae2c387cc9b4f51743c686d89b47166c1fa44b5896a11726d0d1ab219242548a281012339367eb1f83409b13101c9124d7b91aa00a42298d7582f60f84053417d82fa35ce0bc8028822b051408a4d6f885622ca216c42d051d35b646a80f091ef23dc9ff4d6ba95656326b3c07103ce0b5c9c1882496b3359c4a68b5b1baa2d626b3c42b0842255c6ea8b6c859b048416686af06265582045c2670115358e2dd8d5f819a093a6a7c05d00b2076a2dac1cb24ba47742da841c9a7f095c1734d3d884a248a4f1c03113c534d613d92869a4b58b40924d1da96e113a689c28526ad343601181309a173fb422b84611fd133ce3539503243a347225dc1f525ed017e1f883ef0b3612ea003c00700bd2ace0038ab291f3001c47c4ca9800e32a2674c00727c5334e00395cc9997001cb3a4cc7800e368265bc0072ced310e003921897f3001c6f745e7800e179a5dbc00728050436003810c9197001c4654ae9800e4a6240fc007254d1a6e00392108d1b001c34d41db800e076a19ec1e306120cf4976468585b23592332c00700be0e32002c00f000a02c22f2c5310bca4dbc15a43d58a420f52282c2db2cd9140e2108cd28a0315643e544bd8e96101ca70878683b3038c40f41d582d634d20e7c3c1038f157c2be402b8a5615f2003c02b039e4c14003402b8056071c2828501092635cc28182952962117c71d41c7838e00ac70341c783aa00ae0e38ae90055073e0e3802b839e067c33284bd0d1a1a142808503005507560ec81d5038e073c9568dbc95d3))) (q (q (ReplayFast.packedGroup 6 0x8bc174829305ce0a34129890701da34cc0a2444d959e514c2ba93f4828b00ec1df9485210e051490193cd1f350f76117948905d20a4c173828d02fe0adc699803b01de02141218253120e03b403283bf07ba4a5c33381631f3613b4253886487bb0e4429883399c663e6a117c03b291203bc1748293010a090c173828d24aa094c0bf8907041203b415b83dd2322254454e880928320e1cb50869d0d020fdc90181db210e0594107833900ca2b3c117872b0ede2be49fa844d22bd2be6a2995e91f0e434c80b909d238e078ca3c4a9d85ce00ec70b8dd511b240c4b188be092a305ec6ba94229013082412980ed00762544333816309820fdc9018e51210e083ca258ac300ca20246b294030a1e1f04394822f15122d2c212937e901357e4117872b0ede2024af48c8b19021a94707495189de0ffc1e5895126150f7601d80ef010a094c48380ed077e0ff4a429381210e47940a283dd072214c46bd8f9a86d32a742a68368953b3ff41fe8529153a49b47cd49518e1e25443d0c3f9099e2be2393d5c918e50aa61838315189d05fe15483b902fd0aa6174828d05ce345c3d0941e82ff0ba41048293051a0b9c6aa948904a603bc076803b056e019404283bd04863144246925502fe1ac49c481630cc2107434488c90ad6083c1549114889b181ca0942a996724a8411794130e4e181c92c8ba51b7e32d20bfc03b05ce0ba41469489010a4954628848d01de0a4c12183bd0412355412980ed056e05fc0868145180e44545678d0b09e64c745f08f9526ae3fe20bfc03b05ce0ba41469489010a4954628848d01de0a4c12183bd1aaa094c07682b7005211346ba817f100e029c154911527be129c9848daea7bf3e549ef92b2a7eb4fd461e8311191d11362269461222b3a3c82885c9222951865678d0b09e64c7470b8f951ff34f7ca0185751ff1500ea018c82a7bf514c5628ff9a5d2407c7fc8fb30be617dc2fd834d0ab24a7a92ad5a51ae60bfa628d48901de0b9c0768c51021a38ec2494c51810a03bc01d802918a2581c4034c5184a6124c0a692551c752546387895118a23594a8481b927be2b324a8c0650e1e31443558d6512a14e36a308c6706322b224a8d38d12a1522601d92bb0112014c02882e705d20a349ce8258a8f300cca395477865e0b9aa3ac14d2812076c22884ab09660feaa37c40307fa12b46d1546d8aea3192a34cc4f18e60c245735461862a0c4c56d545796be0c5c5454c8d98760c3c64654558c86060aa29cacf0aea2b12a25d1552896454a628cc510e1d512e2e49144a88f267c2148c68a00b401422f91aa99c3511c4ed842919c1511e21284311391509601c819d03362acaa11d03103b50ce6032833922be500c3039413284317dc5aa5413938a15d439588091cad500e63d8b9919122b4452580c306524f128afcc85067717dc641433980ca0cec3b687690e5249648af833928062714a03c5f72349500e5348dbf1435457e3b492590ee21c343b6872900ca500c4e2915f1b7e2c2aa01caf319de21bc53848b58e8a22d2628cd6518a1048e091812113cd139e2738bcd15560c5c5f744e789ce31cc18c8aca89cf0c4c27353f5958a2b429f7d58b137630229f1c37d07b614e296bc1c925ad47762188d3c965b47742128b2ca47310dc91c4b138d22394250fc815143e205458982c913e14b864eb8492890f231424383b30915042e08592e09c7748a41d9940898670b146194e379c6e2322685ce3b08ca342a898ca6513f5287e16e8a1e9c3f1a44aa44ca99c3e14d465344b5896a32a2087c10f021644c4139534d902a15cc2ba8b188a0f141c9a6531f8b360fca15cc2b914650aee16882bb166536bea368daf263d166e2cc859a990f321c1fa525b928a10c4590466fa4b619ba9eec8d91ba94f36253844ca797163c6e8531d89c64c749b753c5827e0ea28e6cb610852253a64bd1cd192d25ee5f2842517d51cbe397897b084a260297bc1f325ed4f0e1ca8ff89d0752bca2385b910c9346e8b18e831a364f0616d956e9a37346c5a94d3d9a7a247250fc2c7143d4efe48d843114bd46564bc843117d519b633691949c8f0cbc72353bba28e3dec0c69006857f0b5c15f8a34a7733e140c69014a7574a747cd4cab99561a329d2c4e1034d390e7218c16a73f124c9cbd231197650229c8ca7b058a30c29c5d45b29de236a9c0c6190c36388c1ed839086430c84647466f8cde26f29bfd0051ef206348a253738d221a2c2f788d888db03dc04d858f08d9325eaf38c968eeb1dd4201402b8a6200aa596c9fd165a0b045a5536386162d029adc9f50616281a61ac317186931462128acc92a3184452648ed886210a4628464192a223b4320535791b210729a7c94f08622d929a6cb570aea3262684c0351a114d1e25884a907f54cee56e842515c54cde01e9538a6673f44b0f53218aee15cc5a9531f88ca461a32ec1df023a135432e531d89ae145498ac64b103d4c4671188daa61f48a4ac68906a55f0064957530d8aea26fa985cfdd08ca4542984d2a10aea2ce296bc1c1033d278e1d189e283b30e8c0ec48f1898e23c264fc1e9193d48e60ef92389c930a4472445e58bda179224ec03f0939190e32192d6a3df10a499d45eb8bd647ba97ec4a707ee14a41f980230a56114240fc20f103d453627e914c97db07845f643a983be) (ReplayFast.packedGroup 6 0x39322ddc26b1c460acc2dd86cca51b0dfca65502594f240441148f948b6f0b742db4d19a04a277a575c1c903a2517a49bcaeb086224dc575426f89a2130c68c426d84de09b211dc09b28864a3411d51e791d206921acc3592775437686e948523cd53a69188492a9c313940d354d3a22a0ac2a68cb7f16620b2450142bb83d60aea30ac5310c2a55a2111c01d0445533e5f78bcd06162f1213ac68104e91a4e01a8692a50727bc58782db160d14de1138536839f073c1e450a1a1ca0a0c8534d6b9ad64a0a13fc27f2141310e01f8c42a98f43941458fcea78b0ca405f93c49337548c15d4993ab96264c4cd8309128152a62148cbca93f0df42dc8416a78705cc0534dd18862267a4bbd4c712ed25562328457200523662cb8dd088bb483ca42845c8e4b23643924359a9520d624a4c95712aa472c4a451ada35a117c80351bba02a117c8dd44b588ce527c1d093c288f70064a7d447988f611e425a4ff7839610747fb54cb819e1072a63c42f08562602726c029019e3932a5dcce9033d3aa60e1921a872f0e5c75454b59fce40241d28e7e99c710a467154b188522e8aa57c6070fdd26864d089a681af016c06b54a98322064c78b54a591c250aaa51cab1086224b2a4cc1f50485524e5c18b7f09a62a5aa13c44b1f354a4e0fb84e5252540c617390310569359e09f8d6699571454655517b97022d545c188f7140d399ea3b8c4e9787399c1734aa997862f2c1848aa88ac70c1c543445d8832105c069856285fb28640388b0c854f52aca4683f2854b0a9415382fd08ba076a61ad427186a56b456d4c3586320c346224909921245ec61a82eb06222422a45c36d1ab55226659831915b126862128431134151e64a6843116b549162148c789a7b34f42148a6691eb08444b545bf8b7e1a32067c0cf11e9473e5e68acb061a30da6f1c307157d36d66da91ce926f109449b4617a83a0b9a1c2c3850c2d2f7e19485ad0c121a94922497792ee10c45ef457f9bc615faa3bc19d0336076a686c0171a19207e65f923b281116fe40f85be8fdf1a943f78e56a8c307cc47180f0a8bf029c46254558136146aa29ca4b14fe0c5c4f542fd83b60bf419c5423831a3e2a98ac42918f938de3458e36a3834c5411051879abe09628bed57b2a1d3546230917c991b32346a8517d88ae45f28bdd17b18cd3b7e8c3845b238135ae23084571dbd32362308d6a9803130c2678c0098b7323418a830718b54d8e5c0936316a1507ea55958d06020bfc2f494fea48f15d42e851738aea491a57ed1ad08b645ca57acafd09922bd22f5d45f0bd509b61368d62a82701c44dd516f88ae45ba91dd58d295648ea2f5c21f1c9617ac40f5403822258ba9fad317028945a6a2a8452981b41e485a9169020245ba5c9cb93168a08446064aeb927a10a457542758d121a4434a8c52821f043c13a53dfa7f6478465a517985be0512334ccb523c219a26b5c45722f130c66b58d5893b330c45dd89d923c54bae16c89eaa5d3053430d84b528112c56637962115c529169758c7b05ba2912541cb1515060c2458b5011a5d2404422d8fee9ebf3294536ca6d102938be71784671ebd4f26878845b22114e3617f8acea6b7135454a4d4d9dd22d2a144d2991a9a333a13fc28904fe3ee2324cd590c92563298ec8c90cc1199600381db0cca033c014530ba6f62d32849d09320f14bc62688d649ae32d9c6b889fa90ab0fa442a45e196922d5c5b389fb091a17845b14e4384d62f82639ce4318e539f61ca8e7ca52f2d4418a8b80a4072d541478b80a3cb195c32c9120a307256c4a5830b12913916722894aa263052c898518180e627da6e7c6571b9d457e4a5939b12ad44c606995b08427084ca714be3a71a2f8a716c94b12520c5c4ad4e2b9c5a38ac7e34d07abb24d6c16d8d06a22b07449015025952e0b245424e899d1208b4113902494cb29948988a2305a6298286fc6a729e94376a5b84929f6f0a0c1458fb6a1a71a242b5509da8422d4a50fc1e112450aee0f781e512150ae615d82b9143d40ae6d79332a02f4d6c4fb4ff9a0ba437c81590e11f9a4372760c45f1d8132de65b844a9e4b32ec53c4e439c860b5c8c04e43922e0b644924a45a5d6291215dc2bb143d305e03088da947f157c9e449ed886e450a308c61113da29341848a3e958b2b149fa42bf982e0afc7214f21923610a452c4ee1858e28ba064c1fb01910e26b3d8388857b2d7459482bd1631397e1c180629bc7157c6f144b5896a076a728c54925a50e2e71182b2871352dc1c4838b0aca0aca65ac5bd196936beac88daf1e060e847704daf874e0e8c8c14d7185922caa65ac0d5049d31ce486895905b6252a4a8c9511cbe08b41138f24984f0b146134c51a43243e2627c0152d2d2f8671182ae95f315042a2912294ab15d452a4a9d9a3a35624a8cf4d1cc208ac7904907821609e2432c07103ce35c2404c2c714610f7697880d085770aec50282bd13e50aee16a82ba86d316b49c74339821609da15cc2d105a60ae2117c8d9082d05fe5bf843112b10516a3b948901da03bc129817f05ce0ba41468293120e05146c8802b06710516173948904a605fc174828d120e082414980ef01da00ec0a2945b2c82345ca77903100ae2ba4a0f8be10d22388c7289357045e0d9419c422f87be0da20a2d48902fe0f741c394190d02)) (q (ReplayFast.packedGroup 6 0x4b2caa082428147028c270958d07d2001ca7b8a7887d3028c27488d725a1028e0d380078cce04a400385352c6e06740cd84e9024e071c46b94f726520614051849909260fa46b68df704b223848ec43e980ca38ec1f488cb0d2a121a1f4c3930a5214bc08b809507d21fec98e869d27de43c47a481c5a4ce1a4a051c52f014607141df805700520fa4a4792290ff6598a051cd6d29ad001e0ce819b09d2049c09481c711ae53dc99481852a7e028c00381c5838a516c46540078146138427494f7038e0efc00383ed06f60df41048291296614e4682931c800f061499481c729ee235c094812709d20674a9f80a3077e015c575819b000d2bae4719688800f04a409380068147061499481c729ee235c094812709d20674a9f849907662bac27084e907e60fb4051816308392bae0e394f711ae13a4994849325a212640c28129024e0674a9f93512aba238c575555d8cde55729a8c0cf26a155766dc9424aa7f35b4a6b849909260e4c1e1838306f600a4337809525a243c47a48af90d25535e1e48daf1b6a535c8854aeb82522bac8ec4007838a001c9e18028a91b0d4ca13c1f3010e021412151d98cce51dc8ec948ca74b151434940e781ce366c50f4db18d0236c2889c2e92a2a0b9a0e3c54b29ee54fc9d281c72c86160c2be802b077a1574a1341c7aaba071c889555daa7e4c0c00c81c725ae4e94a7b93290b0615f4015855d08a2122c24981cea22754fc96b93a52652081caae958d051a235c170857d25a60e2c2ae87fb0916124c889845f1f9d557696992d72856018ca4c82950c2e15f2a9fd305195a058c46b8127007e4b4c8c3814f260a199c0ce8127007e35b2a7bd3d51a65509ea8b9426a74301cc4a7465fa56a18e432f532b8712502241dd32b10754ce6a21932ba762521a152d29d1919043e152810e97ff00ec9d043d197fe0f425dbcbb72a7d4c8e2178d7aa5f305ac9914c2f985e209231ac5c10c6948763e181b926713aa616b8340905b0b1441643d1891a0dec1e88ea90839386e2338e7e9af7079c03986a905b659a49a24c1d8d56109499592f897ff0dec3418691091a53da1fdcc1d0f79006e1ec83fb17fe527c1af801a91d71aac3528b7e890707ac70d815c829f053c1f0c3b50b05053e2c18393029e4dc46c880d904ae051488e8f4b21ea151401a8cfb0f021b8ca2e9064829f053c12b92d08503302416b958a829f4dc46c883fd2aba0f8414084830056021c04282e107ea008c6bd814f1b223e6a241d55d07c200ac17083f500461144241423d8b1e08f2241c2e10906152c47543e184ae0714077921d1b22053c1fe84af15d20f840a280ef01da4cbc01d802902160a520a7c14f26e207120a7c257029e4dc61de85828503516c14083f4829f03bc1299371028a03b434d955f007255746c8854b05220ff4ab08be12ac600740528d75029e23ac241802b2569558e7fe88caaac30a041f180850051557e01c9302aabb03b4b0a841caab7095c0a2555983d6056c37e87c10d564bfa472c8e51dd130763d893f6981f303cb1a8c6e981f07c46074c1b94a231841608c1d0856306a60eca51058230ac60e55578a861b143a285250ff255562b786009a3b34746185359850a4d62aa9c4e9034d26b64d68429192138666b58e191aa14c2e9858b269e07126478154e5827a578a682c6811a093276a728c9ca81b07cc0d281270252378a9dcd553281a4ee2aa9cfdd1eaa063c8a855518d624c72a66c6772999551e2828adeaa87369c1235541870655028d6c52f0ee90d4e0f98352871b0e34246839092ab25548d65541918a5652a9fc339056954c6249959d093154460c68f64a1a7058c8694de391aa51da5f1c63f15931ac43304aa997c64a8c5548ac90626378a9ddd511191540e68a4903904563b42545d3bb152d270e4e18a8b0aea2b62727c1cd0396393a4ebc9d72461393e0868e4ea1c7438c22d90daaa5301840145525a95633fc27755219df608b48dc551d8cce4b74b005511884a31eaa83c45b222d393e71995711c9d0fae1f584eca9ff09d424554fd8a8e14fc2a1918aa9f70a2c7f84ac9ab4e2b22a79d21329e553e61cc8ff48c3b14bc29a861d0b3551562a29454a9eb471432b9150985710846154c2f8ae630baa79c6430a7151b6990946ca9d710ac8d8548d8d1e198271ac6fd0f564daca79950e84c7098c71a4a1f84c652340f389a69337266ca918a02931b077c50f412ba84a04aa393c56507210aa6154872691eb263447a8956a68f263c9a3896ca91b098c71a8a48a8bf01c411b935bac76058215dd67305762b8a9a3c21112b1434e33090d326394cb67bf900b031a452a94bc3df0a714916841809b1ec9397601a8e5c9343268421892449c6b07bc71a50299f260a1481451d385060a2c7c84453a68e114a242d5ff090a40428a6c01f25193e066c689e49ee317dc6704edfa3a64d6c5c0421b843623326b9d29716412fbe17f948d1ae504060808f548d1b1a342b5801a93272fac2678bee8f431844038899287f30fe43d046938d2633ea6a8cd511dbd3cf61be935682033cf47988f8102023dc2708d42b278530066008c0509922ff22dcc6ab1c21034e069932c870b16e41c2443d86a210f211cc67104711c661a6871891770a1445d4af5864e45323d0c7a115e94eee5bd84c716fd16f62de86cda51a) (q (ReplayFast.packedGroup 6 0x218ca0c8c6d091a31ac3039238860f09f495086a516720adc1a4899f00e2233c4328c6b18d20c1c1e892df16290c1e59c827d133e01c4984814518be160c38442fb864a132c415427da5420d240ef821528d236c430286a516724b44984864504fa0beca5b82b318d6488c03295d285f7181498492d11672191413e834903be4a8435287b5060e370462f8c37064a1d1c1298b9705f616b4635860729ce597a17dd4852a320bea3dad2d1072601dc2c192231d8e31aca5b8253290a4cdca77427da5420d24184827d107652b410794b71891191695086a50692077c60586451d521db440295028e8f0854a34862715920bea302d2a106922ce4968860506121aa413e839300ee02444dd818d1cc118169688b39042a51a433384c12542267c03888cf0c8a31aca5b820f138a1cb43e2927d0e8e31ba183c21528d236c4183814f04124b4cae982b284fb310410a94690cce1304950827d132a2ce461b82db0d520d240ef83410ee21f14467886524fa312462383d1189509f6129930916724a8461b82db0d520d240ef8b9106821db43b48753100a496440d965f1816312413e848d05f50d2657289e715960b6c0f486ad06821db440287b515c6458456f83490cee16ac72b8add0ae621021a4cacb13ce1ed45718ac1042a51a41a484d915c218dc30243498fa624d456589e70f6a2b8c0fd8215069251a2302c4c1158205bc27d89e715960b6c0f486ad064621ac436821516724c2475493350ee21da42a185f30ece1f4425286052b5d20ae31b84fb10552076356832305861824a1488248fa72ce456587d305ae279a3e9cacb0d5a20943b6876f100a1fc495087d326122b8ca5f881d15ba17542178ad507a2597c56f484187a22b5241dc07703d21ab42bb963f1d51207633b86ad16724c2416c862518ae20923e9d2a113ce1ed610a946902c623dc16d8445126a10ac2128ad515ba32e4aa34307a39e1ed4560830715551ed6184831317890bee6078b15042a51a4953866709824a8428787c1100a1a740b182fb056e2ce49848d651cae597c5658a430cee31ac96f94bd00ee267c62f84839972307463442fb842a51a433384c12542143c3e487730f7e49443de87570f82201437e82fb0102279c1848a3885f74a8410a94690cce13044698c371596290c0b4811d24fe1ed459c930925a2537cb2f848325be19c4635813b027201bc9188da705f51ed62db8b388e8f03649508b392612219463483d118be160c0488709885e3be2322cc0b027a4a843048c11159630dc19288d111a60854a3486a50c8a218c63685fb0be64df41d486fd099618dc27d8169064a1c243da87d324fe4fdc2d585a70b52025c9d1464598164a84352813d18222b2c97d8b148baf083ca5b457b827e077c26592f9023a175a15cc5a724e9085610a95a31595085618b864480fb445458982b2801b003474d90892122053c40e400d81b220ec811804b001a08549439077006215ec847822b00fa1b3c8f89165052e0b9415c90608af700349439077042a41b406c93051e5a3ea40c690910a8a15ec6734215872600349439077074a0e648478a3f2109003641d9023042a0a4c830829120ae1d1c006908f108241dc61f908c9083085414890571076408c14990610e8e0034847854b0a6e42142af884121191d1e10a829120ae0a4c830883b20460e4c10486fb20ee0e9429b908f26ee421210acfa9042a418414690571076408c3a382971a7d1d1e68987470e3e4594846908f1b26119c83b42159f520adc14a8abd211a0a5c10a4abd88be30c484542159076408c06c93250d9e47c4113804b22ca371c10a908f210a153c2a5884091970a4c049483ba1121f74848881d8b92423a3eec54b25a51f6e8bc92aa8ef30d7434ac2730ef504ce07981328cd3038c93b94c12d0518ee3bc800b0a3518e61c986fa8b0b152c243c55f10810fa610e917917e109ce04d91ed0dba09ca19ac09b0fae1f743ed91ff0dc209ce3f1928f016a0c44a434223a8820bb439a87630639082e1ae87c71cb9071e1f681c7223a150ca7b90f51e9619340c2883b20c9071e9948499038e52341f681c72652124c0b1849919724f5400381f304e6082c34386670982235c0cd822303b63bf472491d70bfa1612111c1f303a20cd407841c784e64ca40e38db109261264105868702c64f541f6800729ee088c1e18335091606a41f49195286e39521f4d1d7007619bc8a68088866b07240e081d12975088e1bd8477044509ce99484990926490c9ea83ed29ee48c4a5b89d72b1a0dec68f82238cde4f22105c66709824f541f6800711ae4ca4330863f0c72082c11182531dfa43741394223a652082c33086390c7e4f541f68007044609cc24c849324622af4a76837b0cde56a2139d0a129da531a111d329000e235c1f6866709824f5477e420b8cc2088c99488d70cce13049ea83ed29ee001c0f984e102c6071c6d8863f0c7209cc77e90a10932124c65c825301b2061497a8e3704160fa4a1a848723ae58446288951066a541a1f4d42707d1138668692ca8447490c9ea83ed000e235ca7b81c72652198431f863904e618ec33384c102c63bf48508499092613842938259044619a433791d68447207411183f289c3198498e8e3707024aec1e143ed800e235c68d40a3a67e4a02003c00701460a521f4c25903e6) (ReplayFast.packedGroup 6 0x42c1558dc50051001e12b82b701de03b40428087072651643fd8d1b052e06ac107810d05d6001c053811505ba04bc52282530a0a2e649b794851b7e159c3a088cd0ece0254011817d190604fc1198ad111d2071c90681db191e1304121929d0556045c20a82f51a66322426d84828467077cab64115800e029c525857501da06ac1078d1b0ff60adc03282530a0a28349b785271e7a29146df873d0e5208ca053c007010e021407680ef0ff6516416c82d7022a27ac47481db118e029c183849b010e03bc0768085000e0b6416b811513d60adc0d5810d05d604bc12981c7241a0fbc8e084e50d6d04be07680850356497c68f841c822b001c16c82d7010e021407680ef056e51643fd8d1b0356043408a8a7109fa1ab41928ca10ee21da43b3812f0052231c4668c070c061a0430c8a7726de18dc3e885ab14d24fec90783b30796486c42c8d38825f021c04280ed01de06ac0868ca10ee21d9c3b48309000e0b6416b82b728b21fec68d811514e21ab4097830787ce29da097c75709fa0c943fd86372466096c097911507962062097c7fb28b20adc0ed82b1014a180c22e87d10b56291208ac61b24620534466825b03b6201c0b288e914ee04bc4f54007810e021407680ef021a346c3fd9459056e04544fb800713fe186c918814d119a096c0ed880702ca23a450089df025f18dc1848ca10eb20bda003c253022a281430384fd0d4a27dc043808501da03bc0d5810d041e346c3fd82b70a0a4a0c9b785270ace3cf446689fd0c0a36fc003925913be1da46504115810e021407680ef03560434192820f1a361feca2c82b7022a2d4c35282530a0a4a0c9b794850a4e14bc2b38f3d119a2d2c0618dbf0e7a1eac0be8b4d0c0e04fca0a85b3086a189c31686370b7e2d545a780070d6205ec0978a891a721304972417daa76275a08ac087010a03b407781ab021a0c943fd82b705b61ab408a8165039205ec4748b7b152e13ec31b830919421db43b487ab0eae0bdc12d923105622dd43018619027e1f449b785ab16de4fec1b68474822b07a416d80ed01de51640ed81370d5a021c04280ed01de06ac086820f1a361fec15b82530a0a4a0c9b785271e7a2dbc6df874124b249cc3b48169067e2a5c18581c717050436086811516862cdc16d89f4822b346c3fd945902fa076cad288c6821b346c3fd9459060e099c19080290d3604340bc81148643346cad287fa8357346c3fd82b7010a021c13880292b4a0dbc0d58307860e0b5c16e8c3c860f28f416c8a3683570dbc1f181ab0bee35220d5c36f07c60c8412987fb1a36021c15b8271010a00a4ad283e3296e03bc28285cf03562b1412192a525a20bd604280ef241a320c0a7885309ca32242498437060e46f20d5c5cf173216b415b87fb296e320c27e8a4b027e18b434f832506de346c0438271010a00a4ad280ef01da18543de87050fda4b4432282af0c061a04348867d0faa39343a1875d148a06ac2d980c327520bd411481bd0baa077c9dd935315a11916525864515a21274121464582d221ba0d5c62d0d3e03bc07681aa8c2b16b415b87fb296e320c27e869f1a3609c40148757285a180c157825b246632241f3cd7525a106ae80d923305ee2b4464481ab278648346ba83e68b9f0c2c1b782d7010e0adc3fd8d1b04e2021401480ef01da4b442e78ca1268627ac69c84e52419173ea5b8a710ee21d9c20a8d7514ed0dbe3fd8d1b010e0adc1388085005256941f1836f17062d0c1298b530d3e28140f4830b067e1da43ab87710f8a0adc3fd94b716ea13f407780ed250616b4a168603055e096c4729233152e2dec9e1920d10a60f9e26d83e70982317469c436f810e0adc3fd8d1b04e2021401483e3296e03b4352861513ee2d345aa84fd0c0e094cad29283166e0ca42d6862d0faa1eb4a0a950f0b9e0db444588890ff60a5c2d0859f25a2385c5a585b306de371c38f8d750f9a10ec5a745cf8d4a50b43f686230b9d18563528087056e1fec68d8271010a00a41f194b705b627fc27e86070c0b281c68d87fb01de094cad29283202e27d42d6942d0ed232849a189df1a7248341f5c4e525a10f8e68d87fb056e0f8c29a852b1c850f8e68d82b702c6021c3fd8271010a00a40a7820900fa0fac71183e325a115ae192882a87d7346c10482b7000e1fec15782910cce15acaa8853907c60faa2b5c2b70ff60abca5b856b076646448f9450584d61852241c4830a0a0a0614096108a0b450c22d91268907019406c84830502499c28245338cae088a282c8392126000c34986d9116a42d2241d0172ab24d8a183d1bf0b9246aa13ec23f04410856a15949925ae018a05bc349042a0c2405b8a42842b28e405bd2a10d4a02dc13e82150ed909f613e82b70692077c1a0421596724a8405b834906121bf44028215132a04742db4215842a51a459c827d254202dc1838483162a1ac41a483090d4a0adca0c9309091a597c624448386920c24352827d056e0854a348483132a058c2998505188e32e4624448380e226ec0c88d64860f0d2405b830904fa4a8415b8b3918821a9403b811d137502de13e814516720d2498480b718be160c03b811d11963a1205bc21528d20c1c0b1827d26124a843528b39056e0d240ef8605162a02dc2418c6a816f142c05b836d1baa562a302c27d056e0d2410a94690d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4211949a8f9f0a4c3ea8657075e150c1468f131f763f947f391f5040a0d3c2c69217080e48bc3f38fe30a9e1b84a228e7b1aaa0f843ed8f990aaa3fba2c0c28d0526152c2c092db0a9e1f3c10082051f2121067dd88591f490ebe14987d50cae150c13d886b075e2164420858d1ce63c2c2d187e70dc251147d5484184f60a4c3ea886b0e7321647d443af852621ac2ee820500861f542a1828d04f60ebc6c888411e2a3ffc7d48ff30b1e51041a685530e7121062ee82050cae150c1a7858d10b248bc42085531f4d21ae149828d0faa3c347de85430cae16342d187e70dc226344208293051a21aa4c6c09d1b2239d491a8fbe91970d2c2ee82050cae150c2c6929b245e1f943f59554916b0a4c146886d9f8221ae2e48fbe90b3195c2a1858f290e1f84414d1ff0e8a20a2420cfc11ffe3ecc41fc2ed107d20ae1d187c69053177466d48139f6211847d247d585260a347dc85dd040a150c78887d50076204c7eb80351056023c02b80551fb23e4c7ed839506ba20a43bb482b8526150c4098fd71e2200d41c9835d0eee1f548bc828d1f7217741028fdb0b923f7c98983e11f263f64414c5010b1e3e8a409c7d505263644403cfdf0b923f6a3eac2931e2239e43ea80e31fb51f5614987d51fae3c447d1858f1cf20a347dc85dd040a150c4038fdf10261f747c9850104be3f62280c34d0a01204e36c92771fb5201e31c802d0bba201c7c988130db25172409d1ff1c4a08fca428fd9069a154c4094807809608ac3348fda8fab0a4c7888fa31cf2026c2a189e31fb51146717802b08a1073e93081ce8fa72ba468b461d87fa0cac28f8775091a18723e6d48526da0f0a3dcd2590ea2206a3dac5ad049108d6162821104691eb635288288ebb4a1c1e14759831e0634016907322b6455c3ac8d3307ee452489f80e3244a101c89b8ac722a51d6604d818d225a15144f191488ddf00b409286f10dde1b74368949d00f50d4697e8783002e00646544265851603dc2ee8264855f0d44157474789964be23a1c0071d0503ae00380ea8043133c010405980b21ee21f4c05507d10fb615b83ec82f305e495e4263943e1424131473d83ca263238ec14f012110f6683828e86e30dc421e44b586b612d2088c11122d119b600e8d7483a7074c336469b802a4a32153d213054d0aa615494ce8c8b137c41a463b9a9637548c884028777128c1dd94148c631ef492c87c906521c541248137277900860f580208c334874a0246158d4a1a7c659460583be07840f189168bcb001c0474503800e126201ec007192e140c9fa80ef01da094cb208605065e0534a5b8389265653bc2f2803d28e91816003825718c2294430282d703d2019430a842b185604f49c195e88c2b001c12b8c6114a2181416b81e900ca209c3b686fd29ca0582302c00727ea095c28195d70c0a306cb42800728b6053c06c8b592a721a4401e84992a91181600393f50a0652dc1c4800701b2094cb188b588a07140c003825714a2318416d94108a0701940038a510a06095c63081e926d61bf43b688268a07327421585028c0703a493188fe8bcf3a141d08e7a8bb710bc91240e783de4e1407345cf8862318a2d9c42b28f1141632a933889f70e942a0863a89b712dc93b448384f60ba223ac04d28a250fa21fd0bb26b23fba20acfd300663d320d0c1cb038606821ead2070d76013420383d506ed0fbe46294fe855f0814a3540d181a20aba1f3d1111fd241a20a4c14905590bd617a82fe87c74b4c1708be086df4bb454b433f867e281c59a82c917050cfe19f8c3314fd0cfe16e82c714690c868f290e70caa43aa183c22b0e3a459212ec63104ba2f5a17ac32d037e072c0ba8c4285570a44a6e4243a2fe117c7f84233a1c2188c8a441ab8bb61c620bed5111fe1043e5468ae52c4a2a7c55c810b8d4a02ca003d55b000d029e19580ef01da33a2042c5e7021d001e00380a70772447405383b9010a001c0a790a71e96036408585c920ce43a42c79441026347fc3f0927482174a1c13d90e120c60bb42c793cb0bba2b4a053c14f000e029c7a480f983563d32053c007029e0e4c06c80a701f243c487d85c921f1029e04d9063010f04c48334085800e03bc0768085010e053c06c8393014e0ecc8c8817d012a00a40858d2f0136365a0becf4b21ea03e657c8bc8814f029c003814f072603e483390332202448c8748203069a15642c792750cae150c3f0922f0d76176c408911708d6113a07cc007072603640a780ed01de029c0be80f9035717247a740f9800e0e4c06c814f01da03bc053817d01f204c62e4906881f3001c1c980d9029e03b407780a702fa021c04d85c92206370c81a834d009e042c0d580b11b4e1b6435d881108d604c47ea80f9089e4462098c291026106ae01a803321f604bc7ea417da22240bc87e8db91e92443c831853d040215541a6804f0136163c0be80b11b4e1b6435d87cb1022176421f846b1c6644220bec035006643c47e5812f85224a1a053c25317e2029c1dc80072216029c1dc8007223a053c2e4911a821b3f2c22f9108814f03bc1299431010e4dbc2b38085119a569407682572866001c0a7810d014e4f0c1fe80b7022b4744870410d852a03bc129936f029e52141df808524be021ca18856729a62334a19817d01da107424991db23ce136c27283ee814f) (ReplayFast.packedGroup 6 0x1574052837507ee00ac11792d32c2a0114a388d9300c606bc0218009051a0a4c127827b0a3e02cc1a2882317f212a41084375851a018c05282ff008a51c46c9854b00120a4c1ff8375068a15f45fc864b0962168a1bac54b25a6029402282e10086152c146857d2c2a15740e6824fa30e008c81841cdaba62f0a031c0a50df601140528d93039206bc2a58009051a09ec1279361039a072c0e481bf0086152c170802b2c2a4b4cae093571c66018c4748ff704230844132424f9b26147c2be92d30c2d08567698eaf1e0a216474f41af8c7202920cfc02f006e39920a3c8591e5104d62fb8a72821f22c47cd410b849e0962059c1f5033d02960228583039e0ff41e584030982043c1d782df06560dd42a592d32c2a15f4052856d00120a4c15b820704ae08541a1834504a22fe4256864b0926042c05c81db08f2051c0d786270ada57fc2288f9501b623d49a381350a1e1a9c6a380b282171454299873d02161aac97f846d0f7a2494487890d0f72244a085ca31143229ec0858a0288db11b4218818d20a114ce48589e915ae278228ac11d0a2a079c0f5893c8a2b4b3435280b30a2a04f4304945f29be2a5228aca9b15ae2aea059c92b125e02cc494446d88621aac6c143af8b06152c969804505ce3a6424981ce86eb029414682fe83a7195c7c4410f814a152c14681d3065607f435a857d27ae2fe420184d7021d074e052854b008a0a34170857d2c2a160c1e084032b8e145426b82e71c8e043e17f864a814b043c05283fc822357b433b94de821f152c08785310af9043e2a581cb26ae0b847fe4089843e0efa022c293051a043c0a2820904ae1a5c957803b06560d0c559859301120144022809107264aec10f8345066645e4004827b02224dc41dc840307fa12bc0e984ef03061874321935683a70ff420194fd030a4d54249846b03a6321c6e584050bb2119c1ba8f5120d644bc89290ab206e00cc236437586ea42f479c90550cae0eba1bac4b30a661e2c1ba45338e9e1d949ac831f05da195c84144b3a2ce41d42998f5a83a738bc019846708be090c83d912928e642da088c20904ae1a5c957803b06562acc2c9808900a2087c13d851f022219140d381d31f360fdc6ed8da11ee2271a0e9ccd31b96184caa441118a3e1a5c957859300760224029821f04f6074c6c8859507fe168c25981108b4711948dd45958a3e0fdc4118ddb0956512c108c101042236820e9c1d31f3634047144593aaa65472088c183022259e4a7945819eba063489343e983c652021d7c0332671099681d9145227a41c47e691348423063449b410f9a66043a0e9d23d08ce42e48b5826520f9043eaad81450412043c01d8293068a024410f8089255e0efc029802b05c2074c9d5410f841245e401d8009051a0a4c13d93711aaa0514195825127ea095c1a1834507d20ee40448697255e2acc86982a701a6043c2468e4f20223e5418e83af239a52c410884290aea30b2087c66f09d6043a1d7d05108ce3032087c1a706b2043a153c5b5054e060ca0184af1a150c76986894e843f00ec02b9685000e0222078c4671d95037611f821e80130a4c06e83af1d0e3c7c0168fe1051a3f0c13d80f11f6a0bb46998009203a0fdc805900101c62362004c659032600246d6831c81e30ebc1498f1f0526037407883af1fe23a1c80f853f1f6a12d604d89e32015082ea5a95db296a0e9c2f340ff811e001cb4440dd85260ebc06e93f50772406206ec0f1075e0a4c146827b041635540a283331f863f8480f8ff129fa402c7fd83a10aa6095cb448f1f1f6a0114176834b0bba081467d809b0eee1e04460869317921aec3a287cb0eca03fc0c580dd06f209842ca85930636194c57a420b875e0a4c67e8ff081e30ebc149901905260ebc0788d931fe103c62c29371052603c40ecc4b5074653e2078c293075e16142a5828d1e3e4dc42a3820b0eee1aec1ad856d056e3a1c7e18d7d1ff6402c10285dd009a076401592d305c215f47ce855d0a021d2ca7188110b5e400420285812ba60ad41738343068a03c45fc80c528de33922c0c13f08d6402c74380e305421734a5792bf1352116c80994670dd112d673e8e7e875f0ebc3ea8293051a09ec7df88591f550ebe14984230faa195c2c080350a8617241d7882b06ba0e4c21793b30e72160c74243af85261f5432b84230b0200d42a187770ef61aec3f182730b46148439c84b508460a4c22d835b075e152c015857d0b06157c1c988131f4e3eb4739804d06f211aca33473985263ebc9b884b48b030a4c2c044238526108c2c0c27b0faa0a3478688591e15108e21187390df60edc3ea8293051a09ec2c0473985261f54146827b1081108e14987d5051a09ec211884105261f54146827b1b22160625a885910d912d67d585c91f65108e14987d5051a09ec2118e7510b239ca211c42304f61f5442c82931f5d108e01682930faa195c2a1828d1f7e038c9d98f9e875f0a4c3ea86570a860a341d784b50a4617742d18f0d1f7a3eec3f3809d23ea00d4370877f01620d742118fbe896b0a4c3ea828d04f612d439c8fbc896b1f3c1a582930faa195c1d785430b1a4a6c3f387e30efe1f6c25a820b07261604a5a882b0bcd12d614987d50cae163413d8d5526e212d445a922d119600d478e47dba5361f9c3bf86e10a8634dc78d8cfb23ea)) (q (ReplayFast.packedGroup 6 0x9ec0dd83ab10b23cc20ddc0090bba195c0c6853f04f62164795834d0aa609942c68f2c831f195c0c6853f1e7e17749dc8ac71ed20d342a9929f1e650586004824f016102d600980b108a210fc0a38063008a002414680b50b92451c1fb913a816b02d41d5944a816b02d4080c5c91da102d604e858d069e00cc29f85c9215a44cc10280f70bba38f2058c147072601140048293031e02d48978f591db20fdc019932d2282038c04e8413016102d6146800904221774102818f0a7e051c1c98045052605f40c683f71efe11e4738401382020dd4031828d002602d47a08f8f1f1603862a1865707ee3dcc41f8f34816b051c1c98063008a002401980b51e1246e48e480e307ee46a404e91c7015e0eac36c83d5233102d6004806311520a3413d82b7075e02d407081bb0db21b7c37187450fd61fa415c81608377195c2a1800900664ce4031804525de3a820b0c5430cae17743008373064a0bc468986090b964de2070d0d707ee431205ad1a107ee46d2009c375028e0e4c0228009051a09ec15b853f08da00cc0098657075e02d42e48225040a03dc2ee837305de0bc419281610022025c25480e10b8e0a8c0dd861f053a18049008d2a854709ec004878b0e9e1d94689831f052e0ccc173429d8cae0dcc19282ef0bba03dc29f86790c120a7436586010ed21ff43ff86f50eca0494413831e81c3055407086ee837700cc15181bb02a219f409287730de21d841a0831e895315441e9c589245d0a8e206926f292e21e41d5887e82c309ec00486570f461b6436f8763063e0ccc0b04225a1960fdc86141618e8a0024689829705cd02d61d78657006614fc455822501ee177405a860106e60c9417882a302c21e8cb1e8d2a8547195c1b982f1064a14fc2ee8033016a180407b82a302c20c7ca418d2a86e755ac9ac42a38646004429f86570bba00cc05a86010c42187c07b820505e20584695874d2aae1bd429081250c6a1da441340b58ffa1ffc3708765016a000c18f80970d5a17249a241618cae00cc30f862102c2049437886dd0ec2000c18f85c11039058609e816103ce07a46db800282c3058437c85c10fa1089675883f71d55004e0048147008a0a340098eb51e0e0fdc778809d05461b6435d8745240e4d64689822507563c12112cefb07263bbc2a9840706e608941e942a3801200cc05a4013912a0024019853f028e0a3413d82a3219e46dc10280f70bba0fdc8d1834f013a004c8d983ab2326154c38d859721350a8e0048033028e0e4c14680e3054643641fb90c7013a02bc36c83d521820eac86a42a381c600240198147072609ec15b80f70dde0a8c25483f7238a0eac8cb834d009a369c84f44a981c6469c1d5918d069a01346d39090854705540a880f7040a00cc29f834f013a004c05787df0db21d1435c93591a26012c023806b064a0bbc0de87550546503c307857888db14fc0a38393008a0a342368f431ce23e347bf82050bba0fdc23ccf7508f23db41d58f8888f301342a984070e32165c79b446d88da0fdc2e48f7a88db0dd432b853f051a172479d8f6f107e3cba1bac06306ea3d647ab843f8b923d4a1bac147072601141ba91591db20fdc8a5914101c6000c04e84138db20f548aa83ab22710dd6031837507ee455c2e4914686eb002401981470726018c022837522923b5c89f80e3013a02bc36c915307aa0eac89b43758a8600240198147008a0a3413d8375075637d42e48ed1215a44ec899820501ee1774209437580c6512a080c10106e9104e2c6809d0aa6004c38d437580c644b4228912e8203018c0808f631eca17247ae4101801201140a38063020246241fe83c9078603ec22f917f094e11dc22593cd0a6a008c1fa841319a6145ca98410180120114031828d052609ec15b81011bf63b941ba9174875f163404e927527621e8a080c06329fa002402281010cae4ce423c8e96828f1bec10a83af028e10fc228c5c9224d051e21f8657001211b41d78215028e011414984791eba0e9c2288adb06a626dc5af807114ad11e6017853f0cae4ce42e4907888db10fc1d78215008a1bec2e48edc887f1bec02282151dce0ebc8bb83a7087e051c2fb8ad9042a01147739177074e0a4c1a992c6887f0ebc10a8147008a002414686fb22ee3b9c85e83a708be10fc8bf4451a7aa270a21fd12f2106507c1768abf27aa31121d7c21500c60ebc37d918a875f08540318045075e1bec77243af80c622a410a814700120a34149827b056e1bec89691751ec60dd685d85dd0cae37e42a192ef0db21b7c37187450fd61fa421f8d130c0249d417886090d4a18942c494e6828f1bec0a3821588ce00220c7c18f032206347c6418f9eb2063c8ac4147842a0a3479c82151ea20a4c0be82151ea209ec0a34265840a48ba127c5c90b0108560318009031a160489785c92259004e37b86e3024a52840094211a16206347a141cda8162d7a0d7c1af0322063c7ab41afa846455a0cfc07114a50406019819e80c7018c2af80a58a9615f2031c063035e02942a5804500120a34149827b1b2608446d886672aa64c6c26e92a307ee0b8401592d32a2e112c10a81cd049e09940c68100842b545c2258045051a09ec10a8da101c60402127c931127624fc49e91cb1271074e0e98f548423152c022828d05c24b4c10881cd84ae0732108c54b0afa) (ReplayFast.packedGroup 6 0x2fe213bc0b515d1076e05a81da810b02d40a28343010a00ec5594085816a05141a18345014e1a5c04883b906064abc0e481cb063e0c0413b808525760b9419582b484ef09340a2834303920244053831f05ca1a441dc83450d2e0c0c9578301056a0cb413b852b02c10cb625d94ab02c613ca195cdb114510c0605a81cb09ae4d547fe946f07fa060c2cc808506010c7e04883b90d2e0c7c7fe852902c10c7e0a28343068a02441dc830305ca0c7c24984ed095638ea18fc1cb02ee0c1e05a83b309264b849748cbf049b0934b18430380ca1ba40d384030cde0d6449a8ae515ba437c57140a7828a0024053848e85e310c4aec42ef9aa2342c9f28d6b074e0e948b78afc85c7096c08b817c8573079c9c942a3a8f216cc217895683af07a40eb421b8ace086a14ec57f1b5d0a4e98887fa851b51b49908b4684cb290c0388b48849f077ca85424383d6077c5714225aa0a15cc21594cc842b096c0be421183c6290a0e9c42f084226e2091c185023a048c51141bb87b2107a0c7d3e30e4905f6004829482c300249a041559fc205547eb81611f8a05f41c9818f1fbe36441db83ad1cf23c447ed8df31fb23e8c071802d009a136a0c7cfdb0b923f820bec1550df63f5a0b0c423250d05567f0880702aa39e49b88fdc82ab05547f085451e221f1c3c086e31fb649dc7d1415587463f6a0a3c5490f05050e00395d281f7079c99393e681ef155418340f18f66365205ac0f10df602d2078d471000e51ea070c6052a9a3e02067c3f706a102d605a8d230d0e1a3c33082e3065a0cbc1988d311a5a354c694865705da2e4a05ac0b501f6151c343868f0cc251c407080cf28b2370a070c0e11b5247dc6ef92750fc2119c8ff8d7928824d9c6d940e186620cac0708d990cae0964197832b2ab60afc6cb40e1806a1724a3d80d91b9e4eca05ac331065602d412c40cf8656051205ac14f24ad02c63569284815f0154a788007259d02b6311822d292101ee004928680c7033c20c4011815a00249438cad225e53ec0318011015e42f4a9e807a815f48ec12140ad88ce018e004932f195a4a1c7f885471f6a3c7c74384b51fe100460048cad265e00447438f1f00c6038c8054063995a00447da8cad0022002478f9287265e3a1c0318ffb0b0a4062031c09b1fe20e642a3851a808b00241744013ace201d403b891a802300249438cad1d1e119c0be40098012004c0228063015e02b40c680111b0e074a008c045015a0854008829302f902b610a801100c602b405891670b0a4612056c0131a6603c4026834d042a0044004802f016a03dc1028f65248a1ae436c917701c602b2057c0131a6608540088045001202d4149827b02fa01ee0709082802300240588467016a011400480af0ffa1b84031854b002203c4794807b20f102be13d8009016a0114031854b002203c42a18657005e15b42ee80f7040a004c15b860108ce1a9469985830afa0b8496983930a9e157c05788ad028e050c2c485c30b56411438c915c828f150c178858b1175050e05785430bba08140928d2b0d8a14942c69075009a08140928d2b0e9a1e243638377287a0254202860707e237949bc4125864e18249bc40af869a41d2008c54305da163c9ac874923da08f4008857d0a9e22ea031c1470012004c05a80f1008a02c4233918502c2063401780f7040a0a4c7108243248a04948b3806308ee45b41a7917707ba038c82180af009652e2092c27b02c2119c922845f231638046fe818d005e03dc102834d009a11d436386bd0d861d343c286f31a264d64a4b812522ee0c0c0a182ef08120554388416188ce3d920a3c0b1016a0114004827b028e05842338f6082c3195c0c6822308ce41f20a3c0450cae02c405a800904f6051c0b0818d0446119c840416188ce3d8a0a3c0450cae02c4a7e80b501e2004c004827b028e119c79482ed049e0dca0a3c657005e03dc0c6845f0446119c232907b20fe051c1d79076828f177410284a700c612cc0a3846b279a112c011853507e5051e2a9834d08ea50fc04a87851b560fca031c47700c501ee0c692ee808b0114058807b1bd201ec00480b108ce0db40a3912680f700240588467052606ec896807b0b0a48f203dc009016a03c40b080b108ce449403d802f01ee01341a6906b0f1a1b64977912680f702c400484670b0202c4149923d02c203c40718009016a02c423381bb225a063c01780f70b0a44941a6804d00f61b3c3c6906a837702c400481bb08ce11420ddc0b10012119c89741af847e583a0c7c11d001105860048467002634cc7a8414781e2004c1c983a706ca44ac8928585225903c60098045001203c42338d331dcd03c60098d33008a051c0788008828f02d40098045001209ec32b84671a6639940c682231d2d03861768372816b004c0228009051a02d469984671d4d02d60098d33042a002401780b5051a42ac0a3818d1e7102d605a828d0026002486a8d8701c1051e32b85431e724ce482a40e188ce42f205ac28d0026085405a8d33217902d610a828d002634cc85d85c9216902c602180132409018e9e680231afd004e10a801308ca0022009c063008a0024149801301624b5405a87591ead02d60048063035e0a340c68f631e8203847c740b1802600241468293016202d40c68161031e0fdc0a385c91e75051e004818d028e))) (q (q (ReplayFast.packedGroup 6 0x1c343998a228d1b246c530932907da297c9df80830f821f0c40287f108a227ea329c0930ca51a1eadc8ac48cfb26242188c248cf3048c1c84665828249f2331c42f133d0866293852f04322f8201ecdd50079194e09181548603152c180857c8c97125c1ca41d383a626b22f8c5f10f95090612081bc8c87105c031810726e518e637d83b91b22512a31acb1329a50f6e49b811d0c4108be1ed822e8b9b173407f461fa912205202dd43b0a62187ca1c805b083d179601f8009286914ce299873f048d015601d92bb00aa1792135c26b02f918c624c83948747024c6b48390872b442c1ca911b0b9244721cac3a31d860e546c890f4872b44742a283a31d86442c915964321fe0e547a590e520ca33ec01a8694874701948858ec31e964194872911d0b1e0e8c93b4621a3ba34f230fc3b128f9004eb388013274227ea25ac6af10d10d964e98d8706ca0e4c25a461d8862333a1b2c3ab06c9185e019802f1cc5184e02185e68c1f5684227817c8c0b29f467688cf19ed180e32a91468bcf002498143e183de180a1d0cf4920c64444878809b27490e467e583a11f8e0e4473b854d1b163f3a1c8cfd51f420e447e2858f07471b8c3f4927487433c3c01a83a11cee0e8c2f343a187423f4c01a83e11f920e542f343a1874200d42f3cfd51f8a3c3c7d085658a8a1de21c8cf0f24ee3e821a4d1fb080e1e4c3c343318a561e7a183c56900c20cc2068d2310722159406842558cae46da121cd49140e0b6c5aa41f986d601f20ebc13f2a3502065728a8d01022b7c0eb8935119e279a0ebc1d715ca020456f8607151a589472b880d0ee607e412b8aca83f3075c41389e683af179c572408195ca020456a857303f22b2c4f382db03ae2ae430d814d151a160c03b883b041e52dc69d814506923b5a0fcc60f15ca179c0408ad515ca279c217860510161c043758a8d27ce06e49e941d78102279c572860915aa0b242b984f71cae24d44068773104e2b2c12a8ad515ca0b2430485731cae200c3a8925910362a32040c9e703ae2b8c040893515ca16bc54641d7ad2202045728acb1b1a1aa44f382db06821db437e81f9048654640eb8ab88487087c0408acb15ca279c16d86a903f236341a0876d0e522a34121856d046d090e2468d33079107e604089e7126a01c454640818c2602043418cb90c2e4cea040c613060e4cec65c868b15ca279c57182430d4a001c040850f0982095c56586630c3902064f38ae50f921dcc0408acb03f249a2309cae513ce187c30b8ae327fe1f044028a8d0c261eb230bc48d2d42185c573461f93ce2b943fa87f70f8a1dcc9ff8ae3060e1ad4ac98aca84ab095454f461d83d20b6caf487710f8a2b8c94c92fe8c2f17dc57246138cee589457282dd1cad183e12b89348c0b18142b986a52a062ae42fe83631555181657182430449179e4f382dd151912ae06084aa8353113ca5b81a88bb32d2c5b789fd22c22daa2e6c05100a6107a2e5cb5b25862d1a2e3c01d182d017e92e805e8b830b7c97945bf927e27743b589d48b671b6490a45af88621a9c03882dd280a06e49f545a384a22c022a8d2510aa1158e541856315120c3459b45638626158a2cdd1eb010504160828630824b04140924599820a4de22cbc10524dd16560828bf28b2704149054585820a30a22bfc10510ed154608287128a67041438b41bd820a06f2295c1050d95149608287148a4304143e845159bc23bb227fc431248d13f688691210b92447a27cd3290931115e7f58e2908c2405211dc58f0475041644d84fd112a150c22b88a708c222b42a68465020a21e461f8ac71b1622a443f88ab120a49b44524457912a115c442854309fe215c32b91f5110e32ec42d828310b2217222bc45b115a13e444384572cde229a27cc45b115a13fca4a87910f0a117c0828879187e1bec45483930756512443f437786ee4ac211cc5ad017e167c2d084f91aba23bc93e802d0f7a49643ab92810f6a1cdca21804b285a1b6404f823889e713cc16e8ee089e7309c53044ed84ae4b443fd84ed000e053c15b8fd10aee13cca5b85151a72125ca754515800e1254add44f389da001c69044ed84ae51848b1400d8136027400644db94ae0b5c63343d5813a0f5225ac3651b4912ce41295751ab512c60169472895707b4ada44a98e42096223cc531256911462ba87ad0cee395a183c48d28310bde0b482f6854f168c8dd84572019046e08d8154814f2d4c1478b7e810b00240a28257014e05141a18091255e1a5c1d983b9010a0c1c2018d0b2d1248ec13b82a701a50dd62da80b2860f05141a1830700760cba183c145068602441d980850392072c20e8691049a0c1c0b0852b08a20b92183c08501220ecc0e58419028a0d1420e86910d2e12bc1ba824d03920d0c9b883b927f6029c15b82e5060e0ad424695272b1a404423c8575102a17fc53f44798aea20542ff8cef15fe27745de93c519e902d605a87d288db02d44834451816a2eda225c0b5281910fe05a8de2825702d40954423816a1a3220fc0b51ccd104e05a85be881302d465543f3816a51da1eec0b5196d0e9e05a8664867302d419c4377816a50921bac0b5263d0dce05a859a86a302d4629434f816a392a199c0b51a9d0cc605a8dec865f02d4559432d816a23e2195c0b519a50c7e05a8cca860702d46634301816a) (ReplayFast.packedGroup 6 0x736355825715864bfc3e087bd0f921eac3d8877304ae110c0e689f7169e14045a641cd9aca32840e68b3f167a14044fa444395122a4c54884431aca0734543416d84ae1304277816d097e172c1ec8b888b972dc454793b7169512fe96485ca82db1aac12b8ac325fe1f043e487ab0ee612fc1ec816c897f2dc46a68a8e82db095c07e959911860db43a186910d164d84ae984bf089e05b415a8acf26924c2a123c5571306091a2e3c43110e206e447745018e8e19c40eb44b585020dfe3fd82e707290a061408007055b01ec1e44281800e0f241e380d90a9a010c28085df296e4a1c12b84b504f609c446d88c700521a0434482ad06fe5064148826706a61984589828107ee0f7c1fc904f202a0e547c28f0107aa4542140c5c70bd20a041ca45e98d0e40e22e3c5c7014d177e0038d1f078d140668f85008b8f5844adc4501aba60e2a25ac52f10a911d6340851c850b0a140aa82831f810a16142828b215d114e359924a889707c40f789a8887b0a0c42c442da6020eb470b43d5805a055c0c693250daa1b4c37986dd1a490e761ce83d4875310c46ce433d8d4a45ca0a5c14b1cbd02b629f80ac867308042804313850e3eda122c0170cd9090600a85c68423077c108401f803e1a6a11cc2512909085696c8ff883c70d3423a41a38bd2114a0bfc26724a9057e2178c2e8283112c9b440fd87b2117207dc721092503de0e081d10671029e0538b7f01ee1ad450280fb102a1c8416f825704a20adc5998959161e0c9c09e80bf16ce4d5454b86e90752135c5bd40fb994a03dc0538b7f2a4e2d9a07bc0a716fe2d9c98d80a716fe03ec5b380f702be56ec2729293091a34540d38edb16ea52cc4f68b7a81f72d9c0538b7f2636029c5bf815f01f634549498b6681f7029c5bf815f16ce13940538b7f0b062d7407b8de7229203ec4ac923f29c218e470585de81ef029c5bf80f716ba10bc210895916ce2dbc9c4815f26621394341863a81ef029c5bf80f7102a03f49948ca481fb20545a98a970626024c346815481ef03dc54b815f16ce029c5bf8a05023a2d4c356938927ae337c4ac81bf091a10a45ba8b6f027e35841508b7b0ff605ac2659515256e2fb207bc0a716fe07dc5b3935509ca1a0cb2981a30d9a2dbc21488b712b1029e053850901ee524c5c18a9701fa2d0c0a0817f04ae25620bfc16906221a84383843124fa205443982150f79050607b80a702bd03f605380f702be03f458780a70a1203dca49889f113a095c332895881fb03dc053825102bd03de0538a970a1203dc0f1817f02822d4ca558a8b101e4cf418980fd102905060f1895901ee18fc44f889d04a22c3c0a0927d098218320f1c25716a628140538a9703c60b3440a41e384ae2d4c0538a9703ca03dc0e695e90ee21f146b78b5d0ed249643b687ab04a62c3c2d6823903c65874173423984a62c3c3b687530ee2073412b8b530646281494a92dd2c3a059412d8b33053e04f412041e382c609149d4820f16de355c6ea8cb916660db49bd8b74839b095c07e8d1a81ef029c54b84d1168607344ac927d0f921dcc07b8b5306124d0a07bc0a7152e07942688b43039a256493e87c30fe247a43de92590f9214240bf816911d628141288b0f017e2b5c3da942f11de0ae42c2853d01ed07365a180a7152e095c502904116a503f6b0e87fa814f061444f889d039a2e0c35081e3014e095c1288959161e07bc19480bf0b5a2d9c3228b7b098a506c6ae88ef298636043de8141005a14f411c92590f622d0c94087b502de552c04d8273009614ac07e86c0814f078c0e68b8316a6029c40a8315099e4cf2053c0a712b22d4c0f181cd1706133c9328695101d029e5a981e3039a14240f980a7056e346c3fd843d25ee05d429695a50666493a0f1c50902fe10ac2128b5d16de001c6a541cda7aa2d9a0aec7c10f7e1bf4928815d036606520afcb8316a62a5c77487710e1a28145c18b53152e0c5c0f186a3023a13546528e0d29b2239c40a87fb168606045bd40fb8ae610b40af93210cf24ca40e686ad01b2024421780732cce2ccc07d93c1067a4ca468a8ed081f710bc0398df1037203ea216c42f0ae610b44758b7f282e1f0c8f4868f0cf110b625a88eb0ae62dfca0b87c90ee619e40f39321085a4d249e083ed0d2b1fec19e8d14896b23ac2b98b7f282e1f243b987c323d21f0437e842f0cf2079c03989c30d2a4c849a484b5057206340dc95e08d2b19e42b988eb16fe505c3e191e9085e1a3a0afc42f0cf215cc390868f0dce1bf415b867900e64aa40af8b3302420b7c9a6468f857202fc1288b0e8d1b281472d8a968cf328142b989f88ca715dc52a459984ee03fa10ac757022e085480d443b8ca602021b8c43b06e10cf60ba826705fd02c60588a630bee2982058c59925a2290c33384c10162359452f40b18cf2199c260859925a2290c356932910c62f8c0408a5d147202dc058833d0ed2045c3ab958302f919e62cc92d105d2071c2e9c081012619e22ccc9fb0b3215d4530459984ae246c2e98599149e160c04880130e11174e3908a5f11ae0204b02891b27e209445084599856e298433384c10d66198431385d314ba33fc51c85750d1a020495385992ce6181c3478a5b07a23c822ccc3250d4a166472b85ab101629643b383d11002296a347c6770c121eb451787f506c6)) (q (ReplayFast.packedGroup 6 0x34cc2a68041041a0a440938105116e050c21f4105940e256c0f3888f168a0afc39082510c8a35145c080a711d62c445be8681010602fc2d6863702de04142bf8b34857f256c5aa82590d5a16f45b885ab057e2e0427282cc857f4ae414783cb0c6a0afa124c581008204b40498a071532077c45188a101e605e45678b450e42095c12881691dbe2e044ad8b1111f6171c56b80bf1aba16b43de87c9005a019c05492590b0a1af4124871f22c9051e09883d7044604bc0a3807b1b62029cadc83ab29ee0104699931b040304b4ad081032bf9051e3338041028e13742a4836b075a30fc728857d0056153c95a918f233a46cc82491ab069a16342a182011a1d160603d8581187e45122c0c233014d04be09782558b020954301458184aa452a097c12f0b0116ce32b91488b0346cc32b9144855f195c870412f8262088c1eb82af0cae0abc1d583b707264524899834d0aa61534020836b227616342c0812f215916068a4853d040a177435f926d04650abe8a582af04f6172c14190ce855f010415791a30a9a0daa157cd330756464c1dc8efb076e46e40208f7f055e04bc86742af813a00b4026834d0b02061426f92150db21aec157943f0dea46ba2c0c09d2b4216048d78311055e16ca2c0c2052b4204b48d780f30bc64f1a1ebc6fb0261095632c82548447088c098807b0bda07e494382910586179c1eb8581087a54821ebc3d72221179e2f390e08bdb364461f8ef5187e4a1c14885ed044e1f7482445eda222418c87083d7887a4292130cefb0cae3b42111c13104c24a1c2a6804300f607e411182950de217b40898d6285871b1483142238fba0b0c03d81f9044646e2161c07b03f215b41119111045a3bea130c26102620b0c1eb46c5a13208b474e45e79da208b48a445819d5a08b486643d787ae444477d822d044e46e4728904c87af4a1c14a822307ae482461886f087af088c943829504ce394454e86f084470bb418d853d045a43841c890631e921abc0178222863740248a4909907ae00bc0c6854304450bb677c8e7f1da23a74734853d0066063411142eba09657dc74682291df10b0e03d813084c307e4098cf5d22ee449c83c81311fce00cc2c092670447195c99c4131a2ee41e42c791271eba00fc93386570262179c98190f104f60a4485a944105da177441487350ebe1fe4362831b0c020b0c1304131807e45dc83c858f224e3d7438990f1001204cc85a849d05d604c494741338cae0a0c17685dd0446529c0c281328e2745d48bb91270cae499c83c858f050e188c38990b50e2b17744148d408e2745d43119127050e0a4440a4711929646045a346f780e22da220cd1ef0f3649f21bbcd3908564cca0fcd28703f20a44021854d0c7205846c591f9000e0154b4486f306ee0524a7b83952a6e0cfa0fcc0430a9a05846c591f9000e0154b4492af03f2461c12c8691002a0dfa0fcc54d008647e400392871b1651340b0829500aa34740e58d330a3e0e540fc81a707ee1064213900483f315340b08d8b008647e40039287289a0a5402a8d1d1b2234cc28f81cb054e0fdc0fc8419072a109c9bf91b1209208a468c46f588d652ca379c039189e03fa378c10d0ddf1bbc1138e7f08be3bca377cf9708be411a36fc9770e5e0ec49fd42138b5a084a213c4270c811b7600e801701fd1b562798d7087c316b405f843107c11b2e4f78ad712191b0e53e807113b51b06ac2811d02422ac2357cf49031a438234ac5ab0d29109e31082dd138d039e060842701cd1a8621b83ba8d37020408e83908d2f16b434ac6a50ba91a3e1db8394854b0a94646810908ad076623381d88cfb137c0d3466b817e4f422b2c2e907210ed60f595ec863319ac33985d482370c6408d43a1812637641c84399822e069a1cbc42924810cbe19783971d650cbe1cc83a5217d08d64f292eb13bd084601d85e7029e1c741de82350a3e0ed412c93fb0726349c032856d065e159411b872d0e561bac3b7867d288e31a44cf83a10422490233ecdc9016115965b0894f2cc22d22197c51f25a108d6058814f065e19bc6da83b527f601942b6934f0aca19f434780b1058a04f44de896303d64d6c11a468f88622e9c05f882c8acb053c1978db5269e02c41de93f305ba0e548bc932e865f053c048839326e2349c2b291708397072c0e1832e8d1b03042d583e08acb45147bc9095236600d42b24595827a1652343c5f7014d19b60f4917d2901005600a801d042e236a31fc1ad14ed18ee2d586ab25710e6e1c98da5012209366d2955b04ae54e43fd82571b4a18eca9c839b0726516c1268dd504a64dbc297877525a10e6e1cd83931eed18ee1c98499073517a646480248bbf10bc21589228a33135c28c459782d218b42cb4501899e2bba1ebc54d1e6a3e3c7ab858f087a150c32b92751e821f8435d92870a023e1c78e845f1f062b1c69986fb1b1617b4089929d2b1a3dac1c98e6f08d6126ca1e83d70a9e4a5c7b945cb820e4fe2280cf571e6a3e3c148843d1e81063e0c79356849f0b2412743139c72205213fc31304fd12fe2fe8c9885ab0b5405344439af6280a166cde7091a46920e6c345028906b677481ad26bd05b612b84c1085610940b684dd039a0b345a393331ac90b3612b800726c2110c1668a8e8887058c65c42cd969627f481f82cd1aca2cec58e95151659) (q (ReplayFast.packedGroup 6 0x16a057c1f9000e556c6ea805b015e52dc24a8156807b00f40039317037b0ddc001403d8006001c36e955b0a06192c10f803d0076387a0d7c28d172a40ca0c4d6450b92350a0c3cf190a0e40ca0abc39504ae001c0a793330ff60e24126412b94a60b74657408d800e00ec10f938b0d223752044c3531c0a492203cc03b01fd011e32986788003011c0aa812b00f2023439080890c723b5c8a48f5701c600b4000915b08be11948a79157019e44fc91284050c41011e044914922a61534023412ba292022431c8ed70a9a01e4874815722a60554023cd331a220eac89b804720e618e476b8f5701c600b48ad927727661b6432a839d22ae0fdc89f408d9eae4524044915b0c723b5c0008259035e41ca044d15b225a45241ac8f570076151403c800101122ffc02a808d08f644dc1cd903d0f1e33ec89f87770d76538c20281d3135e100c26b87211ba6461a044c35901120e4c1ac9149225a15141d9913720e63d5c6848cfb08521ddc35d94e300aa40f203ccf57229201e4004800100f649b4896853b20e6026c23089e322ae04ac76b407980f201ec896407988ce0552023c54322b500067ab83350c723b5c01680d900f643a41b780012442347c83991371bd6517402684b6800341cc1b783350c7200041a981551dae377404d8203005a036412b945d13ee21144ef86d90db60c6c0c4818726961b443b88079008e06f2000c36f066a18e42a68ed7005a0364839945d0db61b44688839300010dbe19a863900f643a42a68ed72292055c0aa91531a220eac1c99137009a0dbc334907286df0cd431c8ed700f643a40ab81550a9a454c68883ab226e01341a68043005a0364276812d20e603cc6d34335a25a45241b78ed72be600c419a915a86df001caad90e9043e0e6c12b933286b33b5c89691492be600c419ad27b0f021b8c7ab927720e50af6997821f03f20efa047d02d1e8e43b425e90ee80b701542c1805b011e3474812405b80b6023c0488257057a0cd41c384d72b1a3e6a19ac37707290af61fe8495296e029c5168f250805023e14a8335007609fc0478815269a015c0a490f907362efc16382bc866b0a5401d827f011e205402b814907362efc58c82c708ce0e4218dc04901ea1ae211ac2351fda0dba176d37103f234da02dc003012100be18d8f531e5e3dfc176941f0b1e3d24017805b1efa150470384670cae0a1c78b849d0e2a3cea18dc02f05da119c2f28f1685db20cc017405b805e016c65682ec80b700bc02d82ed88ce3c5a02dcf49005e0d6c1768e691ef220e42308f7b00b63d9c3ee8f230a6e3cec14881a885db4dc47bc410580721732017cf791eba00bc2a6926d1eba00bc0a383d7025e088c082402f9e2e3d74017822303f239a46c986fb07563d9c03d8f7d0a7e3d2470386d6805f00bc0fc8e6885870ca429942c1abfe038c717426184c23aea157c0412afe56841f782a989260e52130c4071d79064e154888f09cd008e01180171abd062e1ad83d6815b04e409d86c6806f119c22d90028017021470d40038016160c00586fb006e03640988637015a000c7a98d0920dd000e01b82570016036403281310c6e02b48fe95d326c20d743c0877b0dc61f8c32c818b000617b4797400380ca0364684800309f60b0c0c2818d032600247d59097001e2aa20c5cf7d1a124262056d1fd026201941d2952b2a3e46e42d993b2806f00dc00583d6806f00dc00593f504ae053c1ad80d9043e18dc1cd93331e92342483140378a8e0364734803504c23a749d98efa8017001c12b95d326c2002c0988223250e050401b814705224e342c04037800e574c9b0800b02624a1c0a08223008601ec0568359006e277cac789550cce183c2468ede815b001c005813100f6574c9b092870282088c05689df0316095c157825f158e0a043fd42af800e002c11180ad2ba64d8409892870282277c15783b726fd0abe003800b026201ec943829504b6574c9b08141044602b44ef932d04ae27dc69983f7072603641e382ed012e000450386cf062e23948ff906f251244ea056c00b0262001c03d8d3307ee574c9b09287028209ec111854d0086094c12b80d92b1e0eac1db959906362a245408a8f0d5a030c1608097153209840568f7f2296402c39d83d5222102b605682ae858318d454282c1193e438475f8f4920c612c4852431b801604c4003807b2b1e0edc1d5932d031602b617680ad0635062e3578390815b14f40ab8f171f5605547fa802d066a02b204bc3ab115e36c498d958d2bf900de88683592522277a005c0370015003e01f928b020e10fa005c0070c6e0e4c06c85e7001634247a98f7f08b239a2005c0070c6e0e4c06c906f21363cbc74e8337006a146c32b87770f021df4005800f012e026491687450dc61fac45e85230b12162c001818503164a2c82c82831a561804352857e806f18dc1c980d9006e339c3c086e30cb2180c673877b0fc603642f685e28cb303647bf945d213518de1ad92668c0741bc67c8f2e8bdb163c93a45e7800e0e4c06c900b1e2e3eaca2a8e7e8bc700dc67387810dc651747a945cb99822d9466686ad1c1d15867a690f91d8e2be428d809b20cd14c629885612991163609083908aef024c36083908a9f02c4166c11d01010afe19b87c71cc1092601f820082df19dc3d641438ae615dc05341058492) (ReplayFast.packedGroup 6 0x267a04bc00313a1023e00189aa8113000c4e04087800625fa02dc0031241015e00189d4803b000c4d2400f9062000e001825700890036000822d0009000e006825700060e4c318825700060e4c00681bc800f436c875905d0f763d12001c01d00b6001cae980871a36003400185d31a9625ec60481210722015c00793050326045202bc05700b6021c68d88b70ba5021e02d8d1b00b64a1c1fe808700b6022400381f306a6214c270964f24d5022620184c100b600341d18d650aed021e02d801d010e003494392e680b70224047805b003a031400680032676562c04b8c08818b001ca304097a5e24ab2047c08900b6007400680072ba64d840478403018a050408a84ef2956025a062c08f003a001cae9936102820ff4201800d09de12b435b8300811f015c02d868f011d025e001870f084a2b3497885011ac9023e02b801d00b612d404b836111c6235408a8179011e041c089844d0722117c88b4097800e4924006801d0d6e015c1af836100b6124c1d5808f2bbe025c1b58003000e03140638ec9224641a41a49102818f000c06c85c91e9a440420a8d88818b44142e49106812f001c924805706be0d8412995d30112016c1ff80c507be52ac04b827529fe1a2c2098a9c818b015c1b095df003a00341fc958d1c4d025e18f83df048a09d429c94ff06a2108c10d8648811f015c1d5800d06be0d8402d801d052a080415786890d2216741fb83df07f213f2044c05b003a015c00680070196021c04495d3011e03ac1bd8cb917121044aea8d0125ce0fe46c984fc811f0034154408980b60e5402b801d00b6021c044800d0925022600395d3001a32e45c4841109e20a24b0a84fc810f001c6a5405b80b6001c3fd95d305c201aa01ec2e1007901ae104803d8fba0e2a00ec01d1a36016c3fd8209007a0b84711401d838e00741d181c7001a021c2bb401d80ae00740354087a75e359200ec395000e4d8494a8163001a071c5618003092632e46d8801d0d561094333808f098213741e58d6525fe02241fd8c76803b058c00684931972001c9b09295040e082412981c70cce1374047836b010e0074abf87cd052a024668e8a78811f001c9b095d3038e00341fe8097158e09240be4087801a000c00380d907ea0dac17083c323a2347c04395f880d7071c0408057001a01ac6668c6f07d21db43b487290ea6201492c8253174e2d942e5881b0aea08c42eb8c2480d7058c0e380810162003400192f12b1631c465c8dd50d5631ac1b6850b0aea2d2202bd3330c62003600686fb00d600343908003000e015c1c4921126c203142c1824d01224744047938928de205c1828908811f001c06c85070ac101ae003962680af00343908003000e1fec02b8a3f20b6589c90880c92cf6562406291ad030d015e39087fb001a000c00380d9242203240638583043a0e6c0c38115035e4e2440b808728ad00363908003000e0e4c035962724220324ae980c7018a073c3e6800d0762152c170877507160fc43fd83e7042a015c0478545057d015eb0c877b0fc649d2006c0072422031c064806b0f9a073c06295d32c4e0e4c39080d90786015c1c682b30a5e1fec3ba83f10ac2178490c895115f200345e4406b80d60eac12f8721096901ae390928703f6001c0218d6d242203249b080c501de09c41bf81fb00864a1c003921101924d8406280ef1ada05e407995d302821c8406c8d33076e4e2402d8115159e113430889512202419c763806b005a36f2077c05904360d3a076d48513ad0246001933308422914807404f800e0242002ced102b203bc080854b029e040476c8ed11d2a163c73181571d4a17742a1803f260609ec6568eb7040a0a640768c3f04be3b3490f834d0ab2013c19c871b0e321b643a78429000a34aa076c1571d4a17742a1854b040a3b2c0b280ed1da615642438ecc82cb0e4c14e84871bd1055e0ab8291007e3b4498181598002172476c415781de040676c8101000103be87b80ef1db2152c0aa8ed100863a54731861704be3b341b58ecf080e176c7e6814fa5a63a2a077ced91daa055474a8e631cda185c2a1850481db0d2c983833681870b2c16780a6816b0cbc85d90b3073e3a9a057c61927fd02361938594811330ec2128c38810f53f44a890c918a23424043405b8ff6016c0de805b056e001cb13838926661bec126405b856e001c02d81fb0192484406380c5040e35b446682710ace088202dc007040e08240448007000634e421295d3056e54d411a805b11724f74a968a45167640fc5a5405b80064b4469c8425056e347c140807d07564f8c2018a4502d9015e23e8726807b001cae9854b0ff64b4c84340398b3e17c2003c1f9029e001c10f824c800f07e4003931704a6556c0a78065266600f44fc8b470d5a07a41a0876d0dfa00e4a188b29027a056408b805b030d00e60fc80072ab602340578057007203fa046c03d000e2d5a01ec007262e4ccc032803d011a083c2838c990162317c35481e91b3d0236076803d000e556c98b933304a603bc03294b7016a023464980b118be2e6c0b28c91027e07a419180c3066103b601e814f000e556c98b933304a650c40c3403d800e556c0fc9317007a4cccb2086dd01de03b468b80b507fa100c02984af09ca107c0c18391283e43ca057c1f904a6001caad80af0d2258c460a80398072))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c1c840cf83f200ce75f800500660e4476482ab1d4610f47494033800a3b242a180cf1d8a064432d8e6100664ce474940cf82e63ae406780410a9a1bec1b580051d7a39840b98eb91d92150c2e486571d8e47d41d68260819f0e440b98eb904723af40678ec08473398476483af000905ce764835b1d2608e40b983908473119c75c417385563a8c21e8004822305cc08841db84720f0a0b9c7dd15e1016616f923104d22bc40a6861b03ea04a402c81db02e605dca9492e12a91044615d850715e20444122831d029a11ac14b822306b602c4038864d06660da41cf433389ea13ac0fa81db0666092c02a87cc86d3133c231836919990e7e02a8ef6863b17dc1f342bb848a02c4038811105be2bc415d84e108be0dec22e83e7272e0b7488f91230cb6000215dc0551df1091608885f70461044616f83bb048a022446b80b101020aec2688231063a0b741cf811087770eec6678cd10b5e02c21ddc6b305be235c953439f88be1384b2b85f7011209641cf85fd09790e7e1bd8af105be11744eb939705f10da6352857505ba01c42d788650b9616dc2fe80c50dfe1c0439587f110162714312820f0cee1eb42178369073e33045788bea873f0e7c1b18be6873f2bc4b48824686d3308c6128c2107a23062132c42f057109763568bec848f08f412385fd085e08c2123c42f037908f625f8bda83af02c4062c16725664b440628b4900e2079c11e8c6b18e2181c9b586f90f4e075c123423d84ba317c5a480b10a6631c4968823c84bb02c4638816707a231a406288651691091e4318c6c847b059c06288650572317c1e88c6882cf31bc06280b109fa09940f7950d0b121f043e181b9017a02ec37e91e902b603940198c6f09fa2344469811910e254ca04fc5ad017e0ca40f7950d0b120da456b83fb0f7a1f24033806d24b24a042ab858f013602b404f8167120102b62c2852b22ca02b43914167817e05a40b3824680ff163c04d802d00fe20f436786d323fe1f2c139825d0479037e51080df073e2c5c432881481bf0e7c2b9843117aa037c994843e81bf2a9c5e785730b162f2c1cf843117aa0f445e88bcd1ac22f4c21b84cb102a05ac0f08607144235dc09f81d707761ebc33a87030a4a037c0ad45739a3620542b98a2117aa0e7c2d78b168ae72f3c40a857314420e7c1e88bd1119e2c5a2eed4cd154915ce40a839f1796288415cc5730d4a0ae43fb880d2cd62ada15cc6ed0e060ae40dc93e6887f54f45ec434d8a0210fc6b283090699176e00980048baf048c04045cf82a6489a2cac0930b291736671815685fb0bf418f42ef85b619b2117c529045d077e1c982ee82bb077c0ae45bb8b762f8222bc61d0111099613280c4821f043c22b45cb85ae504a17ac2ab05e908be29a822e8b7f0abc03a8a0683b34ad423b81d88b371234add43fb8862166c6cd431387f610c4189434d91da0d322d9c53714051676217842b01d5165620981548b1710bc1cf42edaa7a0e8a0ecc2ed03b10fa69ef83e88b1310c470a8082889f113c952817c8b0320840da8d828aff173c14e41d983b204c22bbc3b327f5158696b848a827b4ffc3e087530d4e0b2409e951305c638722acd3fb082900de01b81308a8f0ca405f85248a8b08841a8866d07110f6e5af80710531000e00183da8a83000c36f40e78006039a29fc0030e2114ee00186c284df000c137453780061b2a213c003084d035e00180d68397000c0e545338006198a1d0c0030741112e001844a8a5f000c2ef44a9800612a2291c0030b7d0bbe00182ee81c3000c070410b8006042a18ec0030639146e00191868a17000c7b842638006098a282c0030e790aee00182ba8a07000c3d045018006268227ec0031ba113ee00194a289e3000c4cd44ed800625da273c003129113860018db4897b000c8ca44b78006188225ac00313b10a8e00182a28963000c72244ad8006457a24ec0031c59123e00191828027000c009448780064b1223dc00318e5119600191cc88c3000c670445f800619ba22cc0030e5d1136001925a887f000c49b442380064aba210c003269d107e0018e6a882b000c320441380063762208c003289d101e001952287f7000ca6a43f18006123a1f4c003135d0f9e00193f287af000c4e343d580064afa12cc00304b107fe00181fe874b000c4b943a3800626121cfc00312e90e7600189708737000c4be438d800626021c5c00312210e260018952870f000c4a143778006253a1b7c00312890d66001894686a7000c49443518006252a1a6c00313310d2600189148673000c4b44337800624aa19ac00312bd0cc6001895c865f000c4b743278006258a18fc00312d50c6e00189c88597000c4b242bf80062472157c003124d0a76001899c8533000c4db42818006253212fc0031231095e001896084a7000c4d9424d8006273a124c0031311091600189bc8463000c4df422d8006255a110c0031219081600189b483f7000c4b341f38006243a0e9c00312d906f60018978835f000c49641938006248a0c3c003123d060e001891282db000c49241658006256a0acc0031321055e00189dc829f000c4c34141800624ca090c0031215044e001892e820f000c49f41018006263a079c003122d03be00189a281d7000c4d340d9800626a2065c003127103260018940818f000c4ca40c58006) (ReplayFast.packedGroup 6 0x55f45124101814210bc1e8939481d30bb4050d31b0d62040490d81bf01d24ca4b4e84c1071e147c4cb80a12226174a080c0e902024ca40498081024607f44cb85648203040424680e90d62147426c84c1265202c404086b1029233fc330843b0c4e05542fe8be917ce05ac3504155902a0c346264149a6522f8c050410181d24ca404986b10a3a136408084951b0a08f4a3f824703b200da080c0e92652024c358851d053203fc11e8365041503fe012804e814302c4040811d014103a698d866726520204260886317c602c408e80790143075c05b882f0462315412e407980121c8200dc0d900ca322c218844b00f2323c00d8ad11ca6134c3de87bf0eae4944a558c3d158a1c1c31682f71c1a0b8c40a401b80ca059c0bb8079191e03640328c8b09be133c93e87c10f4a006c20c83cb097210d4200835b073211a200dc4df18f60f6471f868b0802006c37d407980f2021626e866680f3059c032cc7100ab52ac61e805502d23b6c568405581b2292c0f394ab187a218c6b08c7b0b560304214832500ca47bc2068799027e494464180790b36015203cc079191d019603280d91496218c6478d6118f652ac61e849b11be23741e5936515a22b1406084290b56079c34f84d5023a1974437875b0b3e16842fa87050e1602843cb87f10d92175203ccad1158a21ba032c67f1496218c6478d6118f652ac61e806519060154246851880ab036452581e7191e1a7c2d580c100a9019633f80d9018204fc06c81e7064a4d5456884d5023a05a42a88e0c80ab319482980a680a7060c1f08a0a80a3534416e8808807705b41628100804b00ec07f805308461b7410f8055004a001c02881cb03f201941048295077e08442ad803d00560b840b08403031e219c085827909525492032c0070579014600380090579009615581f90076001c02a821f020a1bcc1f880ff23be4754004814906fe351441a81f50d0212241958c8c800f0ee41d9806500f2100c082803b00aa058412c808500f20ee41d98065007601540b084a904b203fc0288403020a0ff400385290a6a083401284bb03ea4e7c2368294804b0ee403283fd08060ecc01d805502c2096436e946f000e00941ef8079095213ba003c065000e1b741dc8079076600ec02a81610952100c08283bd10ce055400180e882ab0e441cf81552011058607f80510dba4fec128859110ce3ff43ba81fe82ab08a47cb40078772001c098863700ca0e4c201802f020a00d41ae877b01d2402c0aa82731f5503a61dc84670261001e1c983b900ca01e40748415091a100c27184e5000d05162ec842908f5001e20a87210bb210a424e847b000d03a62bb825900f201941d983b908060414042c721010a10740e1942b068e4b9a042c7210d0635140b192e680f301941dc8085028a1b74211834302c2002403c803b08060ff42948277095e0fd436681631ebd019607483b9077a073414480b1059a12341ba8065069620540de88cf17cd0196058845d04b2075c0c480b100ca045c08289bb0cce1ea20c4c3911c56047428b808108365294195818888bb1ad43748d45020a1a6a1bac72125a10b36058828901d20b3416e83e6859b03a40e682cd020a199c1908456859b03a422f85770766073412c80b1072201e46ed837505990d2e05883f10b190a260748421039a11942bb84a8839b03a41d983bd010a05140e6842106861ba4053810508ca15dc2fe85f7163608240be8b6905be17ac86940e9851202140a282b7077204c41a583bd00ca02c4448837703ce0944584809f017e2d94074848d0dce029c71a8b6285130a2412c83b907264b44098802f006a18dc1ae877723fe08fc8888e2520c50a26144832d8d66235c39092a685130ee40988637005e00d41d9839306ba1e0437187210512041427a84eb01650a2621186dd005e0a240c281f5065a485441a85b51316467a144c0b10de60a24040811d200d110e9fd825887b7129ca3393cd0a6a340a1ebd20f04b10d9e28583d68533138c2eb4173944e10c41c540ad847e096204dca5702e602b404d8cb106ce05ce1ed81730886551430a829903ce0b7c5af8cb3183e15d4a80444387b6026c6588c670d5a26ec08b8c9b023a538456d417387b605ca056c4db16bd026e14c8431196633243e487730d5607bc5af939915ee110c5d0404988621aac66c87c30fe247a43de875724b21f240b584c703de0ca42d680bf0a8e1ed494083a90fb24e64a1794bd0092155404d80ab0a7a02b403f444384a2319a21fc1e906821db437e88f326890eee2e6843f07760abc2148a6a887f4c5404743bb83d20b6ca409161012e31fc66b435799a2075c058808903d20b6c21f8cbd295212cc1ab836d0ada0f1424683ba887f02c41e883bba2c233121d7c0b10dee02221d2ca9508620d4a109c5ab04250e7e213800307210e261d28431178d018e03181090c850da605384e70711094e1038209043614e20cfc19f04a50cce199807700ea08e40c9964701e50cce053853f051e110c116431d808a00ca02bc24d01b2015c21b852285770adcafd40c98bee032214bc5f701b109861a8807701e507fe0ff8598848b02f4074423980ee01d40b6419194560e8c0388b2481a303448f04173809e00ca067c0cf0066417c09890fb0b1e3d1c86d809b0b9243e4997843d24ea428c3f382910dc2)) (q (ReplayFast.packedGroup 6 0x483c5a5967f087259941e68e30809b0d4421880a7031a52ac5a7927d0f861fc4444888b009a19cc315862f0c660c647188d80809b0d4421880a7031a52ac5a7888b11121994583927d0f861fc48f487c10ea607bc0ca83930d4a23c455183cb086a483c5a580c10b56375c34a931924820f3c1e6836d009a15c4055844106e21b3c5a693db28ca5024a078b2681530d4421881ef032a0e4c05386a51112222c0738b3729562d3c07a927d0f7a1efc9288151151207540b58199015602a407f80051b9a02ba0a8c0e7166e029c9f6942081eb039c59b94ab169e131c2628a8927da2d52073c1b71512134405386a506a206dc5448169064a10c40f7819507262224445927d10e6494c3de80ab015202bc07f8004815f036c295815101ea2732033c25906a210c40f781950726029c4fb83ed038e02bc033806d037204e409f83fb169a06c42d580e6836f075c34393d516a906561a88b47085e0a342c1853f0233013c77c40e7969602661bd844280cf019c1a88431056e1aac9f487c323d20ea458380a710ea2d341a8853f0d561424073819480cf0d44039843103d60adc03385dd014d019e06d806700da2224445843103de0adc35593e91c3a1ef43e481190f2e029c43a85710ade026412c81b1969a036c5a384310362027431d819483632d344448b4703c6103c0cad6571695026633d85a70a4a17cc04c92708147028c041419386f6385c1179131070a0f0c1af83610a720fbc2238028832310d40d8418780a24e44a68418380b612ac5334097823a1fcc150813f012d031606280810fe602220c0c0ff1d21048613f812082fb125c77a417b8076107c02d416da3c20f0c1f4412182fa002a079c00b05a20b52074cdff0609037e045800a81a729fc0508a7a80b7037c15780a1032605b402d80f3036e1a14110405b81d2060402d8191024202840c9850502da17f4b06800b0f821f0c40287f1044205ec0c182df011606541a48c1d04be472c15f80d3030d06de0c0805b0322048426384cd03260284157418181d202c405081930c7a137430681b701e605b40c881210bfa328c81f800b082206041a441af89ba06ba0dbc4dd014212dc0d7cc031205065612882210b7207ca0c8c0b127aa03a615780df8bee05b2069c37b13ad021e16784448017021c00580d3014203a406f88fd145105561e8809a80170554a9e822306b6034c05080e901be147c515809303220b440058e54824702847af40e9902a17dc0748123104a021c06980a1117e2c92091c0d32a7a048a0b9c0c10b561ab40f683230ee21da43b786eb0f3a1fc41cb840f2cca019c2a985a10b3e1afc2bc86290fae148435d860b06f1055606980a114d903a607480d382aa05cc06f80d3010e346c4074189823254ca0b9c25103120cc45048b0102aa16bc40a40d381a6055426084cf098605cc0de819482e7055426184cf01a6037c0b981af155e0bc422294ab24f2158a0b9c155010e037c45987c90ee607c40db8993074630040b983cb07b218ec5fa41b781be20541f694808313034c0aa81890982130c05681b7037b183431e8be927aa2aba0dbc0ad02aa062426780d3032b264c55a864518010626043881502aa54243e187f1067a1ef492c836f2502080c43e809f13e1034e069881480d301a412240d382aa079404384d10a1a1f0c3f8818906de1a1419e80d301bd06260aa808709a206342fb85fb031106362b785a9298906260aa81e5010e13442868189031a21f443d84d10be6188c5c383d3298906360aa87c30fe2021c16884ff0f5a16a42d385f70be617ec426884b245d06260aa81e5010e134428687c30fe21f04402818908a20dba0c4c15503ca021c2ee8575031a0654112887d10f61acc0c4815512062c7c02485a2832b05540f2808705da17742ba8a6c831b063406f418994ca05540f28087037a06242ee418da5e205520c4c575163505ee30482c70aea395a0b9c4df02ee069c25c843308010556513815505a22c820aacb21071a021c0aa80df144e1ab40b3c071087d05561c68087144e09445c280bf27a61bac3fa833d102905260128032820307842cb4087902a0404074808681a70944198408782021a94069808702ce0bb427684bd06be0d6c1c684c308b253dc27d960d02d607943de87bf0f6249440a481550796527cb0687c10f4a130c0b9818d263a11a43418437082e0dec1cd417382d64b8c1c5416782ce040425e8cd505d9059e080838d01a6021c25e86a509f658343de87b1029205861e583fc82ab104c0ca414982d60e34261845909da2064250839b086a0deca0481730626559c1ce40d38202116425e83d907fa13b422c84bd07b2034c1b0817b115e0bb2080c431020212f4276845902920f64069816106c205ec457815482c312f40db84588293040421884bd02924f540aad53d1809052608084310292289c22c84ed2cae2e1405f837b17fa13ec0f0816b0d820554b1c861b029a275c97082b7056a113410780710b6e58ec4e241559cb202345e04149886204045fb814922c205ca0a4c0df086204045fb8bfd097a1a9421b953d180a1acc9ea8cff09f60e24265856b0b4a16b42e185c507ba2e148df85412385048e0509279164904060808123014254f45fd88cf1649048e050953d14550406050842902022f745fa8be52d22123406f95bb155a) (ReplayFast.packedGroup 6 0x25c1c980ae8183006c21588f72c8e576468d87fb05b208d418b830922f658744fa40bb8376275a055c251162101de0558143072609440578075054616cc039822d070e16b41da407580ea01dc02d40af8b06013c78140ab8726160c0a18029009e3c0c04bc3330a5e01dc1514081820e2a8456b8afa80af029c0a183930b06013c11c8f02800f123400380ab04a2006c356805707860db40408131012e02bc02d847b049a07a41a0813f0eda03c43d58470815f09441e1836d012e029c00d86ad015e0b5c0b340af84a20f0c1b68097014e028400d86ad0a1202bc2598a69241e0f2c06780c91ac2030406540af814e0054a29800c812f04c4050801b0d5a025c05780bb0bee090a05dc1ed06821db43d580bb08b611ba05dc8bf13fd02be05082db087e0bbc0388b770fe62a440648b62812f006c02d847b0a8a07a445f83408103001c055805707860db4128801b091a028404b80af0102016c23d82ef01750206050848d000e02bc00d808107fa100c1e584d701a608d416d824305b206b450040d381c2006c356940706821db440287290aea1894303813500e208da040c48d01420202057c0c9014217dc1ab409780ae0284128801b091a02bc23d8097019208c2057c0a700ae094400d86ad091a02bc01480c9019f07b466180b100e22c8a064c4e5080502be05380a104a2006c35680ab091a001c06580af0192514a057c01b014e028406580810d5a1424057920f0796358400680c0819727ac6b38af28183030406980c9823a172a060c7f30c7d02be00d80a10182173421480c880af0944055848d01420eac9fd8043015e015a064caed0fe629a204bc05b012e041a05dc0970195015e1ad928700f6015c30780ba80af030406780570bb24744214849c80af031402d801b23a2140ca558056818b038c07c40c188f605142148a448177006c11180a7234a08cc0978317046a0432057c48d04a20eac9fd8d3306b6028401484e500f60c848d283bb044502ae12883b127f60b841db848d014202ac04081f7015e081c51440af84a24c0c3ee961502e2146a055c01b091a001c05083fd08061dd426b84e507b655fc01b82c100b611ec02bc057012e0322040d2d10162006c35680810a9e03143f989bb00e24692047c01b273612b46ad8b6c80d300b411d4029802a00a423d9333085e050c2c191b0805300a400d80c30016005415b87fb093212540fb841b296e4b2c4eb8449040e0c1a014c0150036030c00582b7024e04a43fd8029093212540fb8edb0c3652dc0a689d7048215a447483a680530054999847b085e062c00a8583009e40aa00ac0150036030c005806902521fec01482b7011e477c8ea82592a6a03fc15582090c6a0ac49ce83e3054a085c6999381078d023e00a801b0186002c03487fb056e041412c8129024e03341f988c727860aac10482190afa0dac1e440158036030c00580690ff600a415b849307d604a412c81f723ce11d400a40698036030c005802900d2124ca7092d080d3069c1f5801b0186002c3fd82b725ae54d423d80291a7210c4227900480530adc3fd847b0c3652dc0a692310052123469c8431055601a424583ab006d01a6ac68007091a1f741558207041219f4032c7832a6100a691882692452380c1c182ab040e069c0148cbb1c210156aa78222809b0024005401d817e162200dc0550036292402a801b191603ac02680ab119e02bc047401b803a013435580c103d654343e087c3100a1fc400d857505ba05bc312401b803a03040f5950d0f8647a43e086fd009a006c46e88df01b201a4644807127a6130c07281b90176171c032815a818300740268a4b00b6213c42880830aea1f0c55287f10b4e16a42f985f70bf648bc923408f81d629244328c78803b039c02680c1086203642ba84fd00aa1404055826300b617dc04781af003a130ca6f850f0ce2181c30487bd27aa03bc0a787b102820deca04843507c9039e060843108f5030602a80eb1916013428080ab1492233c057c099190102ae02a80ab0b3a15fa055c055009e0a342c1804d0156036463280751e0502ae02a80ab01d634e463182b9149102ae02a86a504c6013c14685830a2657b43e08677100a395c99980af1e0501560558055009a02bc14e8071148102be026807504c102ae02a80ab18ca0364217828d0b060462055c055009e013405582dd063902ae02a828d0b062904054c70900b5019e2d5879480cb047c0c4405580ce17dc06c80670bee292c032804d00ce01540eb8d610bee01c4644806700aa0f440eb8d610bee18ac26484370af62b440fb84e52b76001c77f94b303420caa032c06700aa0f4419d405580aa001c246806703ae0134054806518ea320c4328a4680cb17dc63d80651912292c214862b099201c477b857b09ca2b42054c29700cd01560eb95bb00ce013405580551912036463d8ad10c5610a406084cd044602a444640ab8bee019a054c35b02c1019e02680a1191e0284526806707a2023c4328c7c80cf293404788cf19090136053804d16a20284a10404d809a019c2678b5480cf4ebc026d09d014e0134544835124fa1ef43cb843103de0fb403385dc809b02a40c2804d159e02ac5a7808503ad02ae0268b3706a249f43de87b127ee0f2caa580a906221f0c3f88431032a0e4c05386a51112222c0c68049160e))) (q (q (ReplayFast.packedGroup 6 0xb74163805281970b7c064c5fd00150306060800b0bf2028450e80a1065e233c4328bb517620f440238ba08183028412c872105be17dc1978b8d143a233c43284f7176a05545d8409d863e2e2c0f39500811316bc2fb832e80fb283c5cf82570b5e2e7203bc4dd05f101a619780711439019619b807113c1018e0f781eb00b5017e02f8ba7064e00d405885af1751017e01a8ba9016215d40508bab0d3e0c9ca6d886505ba2e945d183d104ca2e6a01ac035161a029c05085f7162100d612c89ef070e10c40f786ab00be2a0426885110f7e494401a800b0126065c582811b19fe2c4201ac38700be2a0426886ab086204742c085c701b607bc28887bd00c62c0c16f808b160a0c940b4852b2582054c5858395006a0e42031c38700be2a0426886ab086204740f785110f821bf412780a680bf1a1c58893d51611010e05f91e3146612d403883e0808302fc2d6874124b21bac3f693d30d2e23fc53d402386c20fdc03e40038ab212dc00182d70721007e02180410a920b842ad92d30c26160c1db8395003e147c12c80230525007e2b685490b060eb41db861325a6010c1ca839306b6007c2138223025e051c8c79049170205941098aa4803f15240218583075a0edc309855b0afa15741ca93010082018c240801f085a0dac1ec91d50a2a199c1fc94f5067d010e3098583076e0e5430992870b060edc170854925a6010c28f84a90b760dfa021c5830a9215f41db861325a6048468e8043200a109ca4f836b054d01662ae80f70a6100fea548088805f017c03b803f056e02bc017849300b21b5202fc02f25a200fe03b802f007e017c057802700d2029c21082a900b202c4595813d16c9016603b80af012a0414013832d09ea04a402c80c10a4e0192034c4210982584a01fc0270012009c1488077015e00bc04a8105004e00fc12c8d3300d2058c04e824b01aa117c175409d9a66041408583c329d24782034c4f511c20fcc6fb82a8807f01dc057802f012a041419684f509d606741549231019202a2017c2ab005e017c034803f189e01dc0578095020a13042499231013a094410e81930152109c17540a98066582c054822b224642a421e9066815340d4813843d2041027600d87fb006635941ea85f70a7500fe03b803f00d204b408182ab189e2fbcad08027041200bc02f80af012a04142608db109260804adf838101a217a417582bb069a045201ac027052248c2017c07700be02bc0348095004e55fc04e803f05560824ad0802f07560fdc1008def07dd00be918957f118a56841c980a923c20dec1c0847d07fa51bc20a85ef005e04c429c80350b0e0f7c1b984ef0c9a1acc91682bb222102a608283c2813b01dc02f80af092501a60138009004e049c094809d04b203341f9813700ee16f411f84e504c6006c26f84e90336061408284c1022e0aac17f802906ce02a40198d650a761a8c1a080f10ed2016c25b8a3b14ce29d43ab818306161a640349374813b1394274819d004e04a4093807700be493434186cd06ce124c1559231033a066c260811704a20d3c06580a7019e17dc04e40cf814e17dc19f40cb812a041417540c984a20d3a060d4b7281215a402c409d966a281ca978b80812b009c00487dd00ee02bc01582ab004e08241f1803f00ee0ec461f839305c2585424982750402049c0e394cb013a0fbc04a8367030a04c40e2802e813b329c6e586d508be429410a9111087a418a03bc499008e028404d810500be1c8499980330bee01da02fc009004d013e2ba8486804f009c02f809309ca0284514402780be009c049804f07e611fc249404f8932017c0498d0d09820304013800b2b36035c128801b05ea00fca1a82e91a363594027405f8126518c013805f0192124423b80c10806138427c858304aa077c04d405f872603040648403030a009c68680cb06f611dc22f805f026200bc31b8693013a467c22a919a8197124c064c0c9000e1ba412c40c98126030420180b10dd2075c4cb811703ee147434e8013137503065638026816b011c14040af800e12a2054c28f0542280a04bd1ef16d901de24380a6804f002c07f803f260a4a1c03b8097012613e415582f5004e026c24c84e51882004c1878004812f199c03b803f286a4a1c98280ff001602a404b85db1c32026c18a830f18824e9c00d40a981fe4c1494380770cce00fc91b928b17de009c61a80050806004a013ce411c1202d4013813306a9025e943840280f300cc19083ae80ef03fc982875c80af22441bb809f1611013e0e38c5b21c5011e02b80a1008e01d4053807900ae01dc02383930b0601d40a180a7009e025c00d80a1264610bc2df910f005208d418b8000812f006c03a80a7056e057c03a80a100f317dc0b2404f8d4a01d405082510e4200041b182b7009e05941ac83870c1216b409286510fdd013e352807500e610bc2df89ef13e60ca42d686090c9e164a023c04700ee01e402b40478726013c04b80a70036011c16b8033001201da023c393009e160c02380a8812f0e4c02780570142025c15b8721000a006c0148243062e08d204bc0770726013c004803280ef0e4c0278583001601dc0a1800505160a0c74282ab1d6501de03a812300af0e4c2c18143009e3c0c04b807700ae050c03a825109e216cc039822d1c260e1a04bc39300ee015c0a180c11a72) (ReplayFast.packedGroup 6 0x1d4003400984b207d4390802f092606940bb800880974f8c907403b84a200d4029939107c200ea024c6ab08624eb2018c0bf0652018c28481690a561b94018866a8073001c08882df0111008607f807b039d003e12c80210192001c218805b05ba1094284800f05be18c415481110012022403b85f70635003e01a883705ba10c42d686a70492003c2fb815927aa01dc089826f2c1a047497d92df0f7a05740dc8139027601bc92c95428043018c01a85ad000e15d4af6400985be02e2003c00900921a1c5c0816508622284451804b000e027c0554009800e1c840048122800f00e405a80390092012c053802100ae001c1bb405780360594abe835280731a1c01c4007ab76001c12c4039814e012c00d95930ee21e7499180210092026c8d2848d07a20dfc5b8948b2a310086025801b009200e40108b81152a55f405340218036008416d80a68043006c0f495e90ee21f1402f802102c900e600d8049009600e4032822d1ae64d8c02b88250eda1d4c447940102f2096c133868b040e146c598820f053d015e0ba8647270e0adc02b8c1280cb006c025806511ee029a032c039003601242188165091e133c18a81751aca002c3238b8f056e12c402bd5a504a614b201cc01b009200e402b843127fa059202bc039082a00a40248b810036012c0f493490ee21d9c3b686fd00ca0f5c1e583d916f218ac26484a5093e06cc9e740398036012c0f493490eda1eac0c280650d5a012401495d9095a10fc77180731dd600e41eb809908860f645b9836d27c22de201cc4ad00361ab421f806d00e6576444b889903d24d243b787f10ee21e740478b6d00ae1a644e58067242a16840b985530071015e04b822c809301fc05080490842012c04182511126015a041c04901422d9203fc0a1009201962108e8080934f54024801b00ca0adc04e80a10096029c173807f152a11141a9407f80360adc978801b2b261dc43868085023a028400d8b792c56239cb0e95f88093019415b809d00960284203807705be029c03f8049045a2de4598816b023a023405f8086809323ac16f82b7009210c4ab383588093029c16f82b727fe04f43e0888311022cbc1ac86fd023a56f4024407f952a0e9409e8a8480cb028402580a3014e01941a980830f921dccac9807f00350196051804b014201941ca808b0d6601dc1a380fb0c62070408e8391005e55fc32f93b50c1a56fc6d183fe81174bc400d40498092021a032c09d0096029c16d801b014201dc05182510096029c16d801b0d5600d419480bb011602e4b11806506d102ee02580a70592107c03e88831102027a051c09d0142012c54a88eb014e04740518d3900a201dc128808b16f258ac01a8b410b5a15ac5b980b981da2bc2051c395072200bc333409d8192029a03fc07f010f094401a407f86a6218442f83a5013d012e025807f014e006c04e8a0300b6021c22285f7001600a43fd8a0713be587418489f480ff006c02d809d05e2280a025c251009601fa04ec0a10d0e281a03fc04713f100c607f839300fe00cc0718f450066038c7a78069003e3d1c0188657245a163c793407f80fa109c07f8251006a0ca405f807f0116027421088eb014e012c21885ad01122d045b9813f0c0e0bec0808b79035e2e0204ec07d011602fc21381e1086216b404e83e714f60f5462c8089000a05a46758311027e181416181af05e615ec678409d81160b740588a3b011229bc04e81af0bee29f204ec6a50b5a0bec53a4089a96e0dec07e89d680ff002c079804b05a610c453d407d8862061a034c0c50065017e76f927c8097017c1c9803500b602fc5018843108a16b40318431014e14dc041858907f6028c9c7853d0ade1ef492c87570f6a012c03f403980721b6202fc03501621ad4050851f05364d5424689df140e54f41b180a7140227fc5ef89f2806b017c01a406581061efc92884d124fe171c06d85ce80bf01a40328a1b00e202245dd806501422ef412c86b500be011c5cf9355053601f4550408980ca286c034825901122ef402f93d51542027426084c70c1a18f45dc409d80e2171a044c06900ca10c450d807100be027493e88ef0f7a06d45d787b100aa0f2c1ec8088813b017c032825909a613145508645177102269ae8bb880fb2ee4b48862b0af62eca034c1d300cb027403282fd014217dc034406580be027412c806500d201f4038808909a613144f08645142d022604e807d00e2211c424843100ca01a403a8575297a2e1c2d385a90b42088c3e385f10eed01f6032808900b5019604e80750a1201f4031805f0d4a15d49ea80650172016c16e8c1d059606bc19c84c71b1e05aca6f87bd0ce2181c3d887b703f6128c1e5837b032102e604e825900be4f54032864d00e202ec26084c7017102ee04e843100ea018c2ba94c3170e169c20582228173183431e8a16813b030404e804700f9027635285750182096405c8a1905ba0524065809d143102e606785af108e10c40318393019a10142ba80c104b2020c55285890bba1f043e186770b4a169c2d480b9037202f415b82d300a61eac3f8800b0ba2150c05d8a1527b206ac23940bb86f602ec08840cf8aea096402d82dd19e605240658334819b15d406080cd00c6033c2d78c1d0595033e067805b0d1a284a067c42508620b2a066ca19063e21945d6405380a2)) (q (ReplayFast.packedGroup 5 0x12600080150096526496b942b00ae351434088d70e420124159814b00260aa2024c0570002005403680b302ee35143408721010e3374ac683c70ac2124a00ac025002a012401cc00700ae34d40908039010629e2024c001010e337400a8d35078500e6143800c802b009400a4023800e016c024805114f50056003801500ae01b468e902500ae000400a806d1a3a013c3908d3300aa00e401182a680ab001c699849305d6064c1cf403980ae000400380151a6601b468e804b009e1c841ca8013054e1acc2f490d306d60df41cf8054802b00040438cdd0786000402b808700da001c390835b002a01742498039073e088a02ec001010e006e66e83c6802b337401480dd186201742b3848b1171004e0038181001a195c19f4003810e00060098015000a004c0e383930292000c0448027034e13040578005000e006c0568d351aca000418a853a8027000c00980ff00060014044802700fe01a4ad4408981fe002e69a83c88007000c0054009801608fc0044043847e010a040c23f0101016613d8058807300e4005402784f6009a007c23f001d021613d859480d701ac005408384f606a203fc27b074101ee11f84a880ef086c005407584f6207a01ac00b04da00d2039c0350b76002a037c27b260901b614a800a80cf09c4005406584f60c0a031c23f04f64bd2030c2910015013e104800a8097081c005402d8252002a014c23f0439000e07f80070036000c014802c8007001403180af04c6006c01995e900ca000c0e3804b2ba20d9a025c005038e096400d80af0066098caf4806507564fec1b34003800a0964031801b015e00cc13195e900ca081c1048003009600bc19084030cce115a025c393047e00cc000804b196a0e7a025c3c302da01840bf80b704d6012c1cf4003800a02bc003825900360d6c1d5804f27f6000a032c007051e22fc1ea4063800a018c014839480c7001c00d8065005b08d43fd82d705b2018c00640019e8a00b47a2905d000243ac86d8e250a7a1cc2032c0050729018e18494532c3a28f2027c00504b200bc9fd83210cce118411192028027030c00d400386b6000c111400580ae4fd4023804500ae013413d8005009e0b9422980a104a24f5424c930f09c2004c0be404f809a015c13d9394800b001405080570932013413d8093008a0944026827b068a0014172807b0cc233fc2e0810e800b015c04d804d000e018c000804f0009018e13d85f90c3d015e07f805680bf313462585af018d00fe2ff803e80af013402b827b055a009c003805f00f648ec242405f850a017c141828b23a608ac73a405f800a08ac8144057809a120c03d81da80a7) (q (ReplayFast.packedGroup 4 0x10a008c17b000d0036005800300121c840008087000e0b842b684f30162037c03582dd00be04dc96b8231199a00c4040400b800600043ee8121003e0242004c009000201bc0008009000604842a587dd00563254b0a8019021636ec0e8803c80130004001801f0012002c027804b05c2585405280ad00e6042c28d855f0ff6074408494ff055202bcb31400b8fba0002004c0010006007c090804f00961f7417080ad00e600d43fd8d5914f1000e07f80450002007c1a2802b195a01342a58c950022585405283010fba005c00c855d0abe0084b268075000651bc0d1818f03a250aca0e806519fe002400580850cae17f40ab400b800e007c03895fe8013016c160803680070d0c1a28493253a028428e8409082e00fc01b400181fe0054000802700150006000800303ea005401680570e42021c6a28681001a00bc004849323be479c41a91d50706052c245847901b90036000800300ae0054003808700c2235c00d85b1002602a2001c0150de600544d8800100ae1c8400a80070006021c02580610b625684054800d00260604744864d068e199c2a1843d290e0774260802f0fca008c3f582dd2bde4342001c057002a000c0258c4f2afe09f403b8028802b03fc0248057000200543908087024200e466e80631a6a02cc1e2817725c1) (ReplayFast.packedGroup 3 0x18005000203fc0198053000e160c243857522463d34833800900f6003c0cf400981fe00ccb07910e800b011c0018001000a1c849994005808e001c0009333010e04ac003800f090e007410240038002160c0024001804a002c001806f0001000e006800300121c8400580010ada021c00387dd00c216c4008803b00fa089c2d680410aad00360008003003e02942af800b07820254333840300f1002e0058003000200ac00481210a963254052801900b236ec01e81c9038203a2005c00b0012000c00080070fba012cb0a81210e4215b4043800d1a3a004c03386cd084e1bba009c007002201f40208ad700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31732 : (runProg 6 (evenMask 217) (s31732,get4 s31732 0) p31732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h42 h44 h56 h58 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R Z7150 u118 118),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4932 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5580,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u58 Z2987 58),(R Z6563 u118 118),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z166,(R Z4201 u84 84),(R Z7450 u85 85),Z166⟩,⟨Z1294,(R Z5058 u84 84),Z1294,Z1294⟩,⟨Z2230,Z5739,Z2230,Z2230⟩,⟨(R u127 Z3249 127),Z6742,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4692,Z7657,(R u1 Z426 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5208 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5943,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R Z6874 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z660 79),Z4822,(R Z7759 u44 44),(R u79 Z660 79)⟩,⟨Z1799,(R Z5309 u84 84),Z1799,Z1799⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6164 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3641,(R (R Z7022 u44 44) u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R Z7295 u85 85),(R u65 Z27 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4968 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u56 Z2036 56),(R Z5617 u38 38),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u58 Z3082 58),Z6619,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4249 u84 84),(R Z7567 u94 94),(R u1 Z213 1)⟩,⟨Z1364,(R Z5100 u124 124),Z1364,Z1364⟩,⟨Z2317,Z5764,Z2317,Z2317⟩,⟨(R u63 Z3267 63),(R Z6790 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4746 u76 76),(R Z7683 u118 118),(R u42 Z475 42)⟩,⟨Z1553,(R Z5231 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R Z6024 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3501,(R Z6920 u70 70),Z3501,Z3501⟩⟩,⟨⟨(R Z719 u70 70),Z4851,(R Z7800 u104 104),(R Z719 u70 70)⟩,⟨Z1830,Z5472,Z1830,Z1830⟩,⟨(R u56 Z2764 56),(R Z6328 u85 85),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3689,(R Z7070 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u76 76),(R Z7357 u44 44),(R u65 Z70 65)⟩,⟨Z1141,(R Z5002 u76 76),Z1141,Z1141⟩,⟨Z2102,(R Z5663 u38 38),Z2102,Z2102⟩,⟨(R u127 Z3162 127),Z6663,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4452,(R Z7603 u118 118),(R u15 Z309 15)⟩,⟨Z1400,(R Z5129 u38 38),Z1400,Z1400⟩,⟨Z2348,(R Z5803 u38 38),Z2348,Z2348⟩,⟨Z3321,Z6823,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z524 15),Z4767,(R (R Z7710 u94 94) u118 118),(R u15 Z524 15)⟩,⟨(R Z1631 u24 24),(R Z5254 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6078 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,(R Z6968 u70 70),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),(R Z4875 u38 38),Z7837,(R u79 Z743 79)⟩,⟨(R Z1866 u104 104),Z5517,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2860 56),Z6483,(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3760,Z7104,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4123 u84 84),(R Z7426 u85 85),(R u65 Z130 65)⟩,⟨Z1257,(R (R (R Z5027 u38 38) u76 76) u124 124),Z1257,Z1257⟩,⟨(R u58 (R u42 Z2153 42) 58),Z5709,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z6719 u70 70),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z364,Z4552,(R (R Z7636 u94 94) u104 104),Z364⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5160 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2384,Z5834,Z2384,Z2384⟩,⟨Z3378,(R Z6843 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z590 u44 44),Z4803,(R Z7736 u44 44),(R Z590 u44 44)⟩,⟨Z1751,(R (R Z5277 u38 38) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3601,(R (R Z6996 u44 44) u70 70),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z760 15),(R Z4906 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1906,(R Z5549 u124 124),Z1906,Z1906⟩,⟨(R u49 Z2930 49),Z6535,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3810,(R (R Z7126 u94 94) u118 118),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R Z7155 u104 104),(R u1 Z7 1)⟩,⟨(R u86 (R u82 Z908 82) 86),(R Z4952 u76 76),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1984,Z5587,Z1984,Z1984⟩,⟨(R u63 Z3025 63),Z6579,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4209 u84 84),(R (R Z7461 u85 85) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u58 Z1304 58),(R Z5062 u84 84),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2240,(R Z5745 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3253 127),(R Z6764 u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4720,(R Z7667 u104 104),(R u65 Z441 65)⟩,⟨Z1503,(R (R Z5213 u38 38) u84 84),Z1503,Z1503⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨Z3454,(R Z6881 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z682,(R Z4829 u38 38),(R Z7764 u118 118),Z682⟩,⟨Z1812,Z5431,Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R Z6250 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3649,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3970,(R Z7321 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R (R Z4977 u76 76) u124 124),Z979,Z979⟩,⟨(R u56 Z2040 56),Z5627,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u63 Z3125 63),(R Z6632 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z249,(R Z4336 u38 38),Z7575,Z249⟩,⟨Z1375,Z5105,Z1375,Z1375⟩,⟨Z2327,Z5779,Z2327,Z2327⟩,⟨(R u63 Z3271 63),Z6809,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z502,(R Z4751 u84 84),(R Z7691 u94 94),Z502⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5237 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6042 u70 70) u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3510,(R (R Z6936 u70 70) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4857 u124 124),(R Z7815 u118 118),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1842 u44 44),(R (R Z5479 u38 38) u124 124),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6338 u85 85),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3718,(R Z7074 u85 85),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4063 u76 76),(R (R Z7378 u44 44) u104 104),(R u1 Z90 1)⟩,⟨(R Z1154 u24 24),(R Z5008 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,(R Z5674 u38 38),Z2128,Z2128⟩,⟨(R u127 Z3166 127),(R Z6676 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4492,(R (R Z7613 u44 44) u104 104),(R u79 Z334 79)⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨(R u42 Z2354 42),(R (R Z5809 u38 38) u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3326,(R Z6827 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),(R Z4772 u84 84),(R (R Z7715 u94 94) u104 104),(R u79 Z555 79)⟩,⟨Z1659,(R (R Z5259 u38 38) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R (R Z6083 u44 44) u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3557,(R (R Z6975 u70 70) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z747 79),Z4882,(R Z7849 u118 118),(R u79 Z747 79)⟩,⟨(R Z1870 u104 104),(R Z5530 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2871 56),(R Z6495 u94 94),(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3764,Z7109,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z147,Z4152,(R (R Z7432 u85 85) u118 118),Z147⟩,⟨Z1264,(R (R Z5034 u76 76) u124 124),Z1264,Z1264⟩,⟨(R (R u42 Z2158 42) u44 44),(R Z5717 u38 38),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z6724 u70 70) u104 104),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4592 u38 38),(R Z7640 u94 94),(R Z378 u24 24)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5167,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2394,Z5856,Z2394,Z2394⟩,⟨Z3395,(R Z6849 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),Z4808,(R Z7741 u104 104),(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),(R (R Z5284 u38 38) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6144 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z7005 u70 70),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z764 15),(R Z4917 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1913,(R Z5554 u38 38),Z1913,Z1913⟩,⟨(R u113 Z2955 113),(R Z6543 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,Z7131,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,Z7160,(R u1 Z14 1)⟩,⟨Z922,(R (R Z4957 u38 38) u76 76),Z922,Z922⟩,⟨Z2015,(R Z5599 u38 38),Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z6588,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4217 u38 38) u84 84),(R (R Z7466 u85 85) u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨(R u82 Z1322 82),(R Z5067 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5753 u38 38),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3257 127),(R Z6777 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4737 u76 76),(R (R Z7671 u104 104) u118 118),(R u65 Z450 65)⟩,⟨Z1510,(R Z5221 u84 84),Z1510,Z1510⟩,⟨Z2478,Z6007,Z2478,Z2478⟩,⟨Z3460,(R (R Z6890 u70 70) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z690,Z4837,(R Z7779 u104 104),Z690⟩,⟨Z1817,(R Z5445 u38 38),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6282,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3999,(R Z7338 u44 44),(R u1 Z39 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4987 u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u56 Z2050 56),(R Z5648 u124 124),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 Z3137 63),(R Z6640 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4356,(R (R Z7586 u94 94) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1390,Z5111,Z1390,Z1390⟩,⟨Z2338,Z5785,Z2338,Z2338⟩,⟨(R u127 Z3293 127),Z6814,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4756,(R Z7697 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z730 15),Z4863,(R (R Z7824 u44 44) u104 104),(R u15 Z730 15)⟩,⟨Z1852,Z5487,Z1852,Z1852⟩,⟨(R u63 Z2823 63),(R Z6430 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3733,(R Z7078 u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4079 u76 76),(R Z7389 u44 44),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5013 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2134 u106 106),Z5683,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3186,(R (R Z6683 u44 44) u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z343 79),(R Z4517 u38 38),(R Z7618 u44 44),(R u79 Z343 79)⟩,⟨Z1408,(R Z5146 u124 124),Z1408,Z1408⟩,⟨(R u42 Z2361 42),(R (R Z5816 u38 38) u124 124),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3352,(R (R Z6832 u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z567,(R Z4776 u84 84),(R (R Z7723 u44 44) u94 94),Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5264 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6091 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3572,(R (R Z6982 u70 70) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),Z4893,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z5536,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u56 (R Z2882 u24 24) 56),(R (R Z6507 u94 94) u104 104),(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩,⟨Z3771,Z7114,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z158,Z4160,(R (R (R Z7439 u44 44) u85 85) u94 94),Z158⟩,⟨(R Z1282 u81 81),(R (R Z5045 u76 76) u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2211 u44 44),(R (R Z5723 u38 38) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4616 u38 38) u124 124),(R Z7645 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1454,Z5178,Z1454,Z1454⟩,⟨Z2398,(R Z5864 u124 124),Z2398,Z2398⟩,⟨Z3415,(R Z6861 u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z645 79),Z4813,(R (R Z7749 u44 44) u104 104),(R u79 Z645 79)⟩,⟨Z1783,(R Z5291 u84 84),Z1783,Z1783⟩,⟨(R u56 Z2658 56),(R Z6151 u44 44),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3618,(R (R Z7011 u44 44) u70 70),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4923 u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1920,Z5562,Z1920,Z1920⟩,⟨(R u58 Z2966 58),(R Z6551 u44 44),(R u58 Z2966 58),(R u58 Z2966 58)⟩,⟨Z3829,(R Z7135 u118 118),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R (R Z7165 u44 44) u118 118),(R u65 Z21 65)⟩,⟨Z961,(R Z4962 u76 76),Z961,Z961⟩,⟨(R Z2025 u104 104),(R Z5608 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6603 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4239 u84 84),(R (R Z7471 u85 85) u104 104),(R u1 Z199 1)⟩,⟨Z1343,(R Z5072 u84 84),Z1343,Z1343⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5759 u38 38) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3261 127),(R Z6784 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4741 u76 76),(R Z7676 u118 118),(R u42 Z463 42)⟩,⟨Z1519,(R Z5225 u84 84),Z1519,Z1519⟩,⟨(R Z2501 u104 104),Z6015,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3465,(R Z6895 u70 70),Z3465,Z3465⟩⟩,⟨⟨Z695,Z4845,(R Z7794 u118 118),Z695⟩,⟨Z1822,(R Z5462 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R (R Z6306 u85 85) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3682,Z7062,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R (R Z7346 u94 94) u104 104),(R u65 Z63 65)⟩,⟨Z1038,(R (R Z4993 u38 38) u76 76),Z1038,Z1038⟩,⟨(R u42 Z2089 42),Z5655,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3151 127),(R Z6655 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z4420,(R Z7592 u44 44),Z300⟩,⟨Z1396,(R Z5118 u38 38),Z1396,Z1396⟩,⟨Z2343,(R Z5792 u38 38),Z2343,Z2343⟩,⟨Z3317,Z6819,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z513 15),Z4762,(R (R Z7703 u94 94) u118 118),(R u15 Z513 15)⟩,⟨(R Z1627 u24 24),(R (R Z5249 u38 38) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6064 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3525,(R Z6961 u70 70),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z735 15),(R Z4868 u38 38),(R (R Z7830 u104 104) u118 118),(R u15 Z735 15)⟩,⟨Z1859,(R Z5501 u124 124),Z1859,Z1859⟩,⟨(R u127 Z2849 127),(R Z6466 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3741,(R Z7096 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4104 u76 76),(R (R Z7416 u85 85) u104 104),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5021 u38 38) u76 76),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u42 Z2143 42),(R Z5703 u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u58 Z3196 58),(R Z6696 u118 118),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z353,Z4536,(R Z7628 u118 118),Z353⟩,⟨Z1412,(R Z5155 u124 124),Z1412,Z1412⟩,⟨Z2377,Z5828,Z2377,Z2377⟩,⟨Z3372,(R (R Z6837 u94 94) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z586,(R (R Z4782 u84 84) u124 124),(R (R Z7728 u94 94) u118 118),Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6106,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3591,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),(R Z4899 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1899,Z5541,Z1899,Z1899⟩,⟨Z2912,(R (R Z6514 u44 44) u94 94),Z2912,Z2912⟩,⟨Z3794,(R Z7119 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z162,Z4188,(R (R Z7446 u85 85) u104 104),Z162⟩,⟨(R Z1287 u81 81),(R Z5050 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2218,Z5728,Z2218,Z2218⟩,⟨(R u63 Z3242 63),(R Z6737 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4636,Z7649,(R u1 Z415 1)⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5883,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3432,(R Z6866 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z656 79),(R Z4817 u38 38),(R Z7754 u44 44),(R u79 Z656 79)⟩,⟨Z1789,(R Z5303 u84 84),Z1789,Z1789⟩,⟨Z2671,Z6158,Z2671,Z2671⟩,⟨Z3633,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4927 u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5575 u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u58 Z2978 58),Z6557,(R u58 Z2978 58),(R u58 Z2978 58)⟩,⟨Z3842,Z7142,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7152 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4933 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5582 u124 124),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z3018,(R Z6564 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z167,(R Z4203 u84 84),(R (R Z7451 u85 85) u118 118),Z167⟩,⟨(R u58 Z1295 58),(R Z5059 u84 84),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2236,(R Z5741 u124 124),Z2236,Z2236⟩,⟨(R u127 Z3250 127),Z6744,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4696,(R Z7658 u118 118),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),(R Z5209 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5960,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3439,(R Z6875 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z669,(R Z4824 u124 124),(R Z7760 u44 44),Z669⟩,⟨Z1800,(R (R Z5312 u84 84) u124 124),Z1800,Z1800⟩,⟨(R (R (R Z2698 u84 84) u120 120) u124 124),(R Z6234 u85 85),(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,⟨Z3642,(R Z7024 u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3934,(R Z7299 u85 85),(R u65 Z28 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4970 u38 38) u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2037,(R Z5619 u38 38),Z2037,Z2037⟩,⟨(R u58 Z3086 58),(R Z6623 u118 118),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4251 u84 84),Z7568,(R u65 Z233 65)⟩,⟨Z1366,Z5101,Z1366,Z1366⟩,⟨Z2318,(R Z5766 u124 124),Z2318,Z2318⟩,⟨(R u63 Z3268 63),Z6806,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4747 u76 76),(R Z7685 u118 118),(R u42 Z478 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5233 u84 84) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6030 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R (R Z6925 u70 70) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z720 u94 94),Z4853,(R (R Z7801 u104 104) u118 118),(R Z720 u94 94)⟩,⟨Z1831,(R Z5473 u38 38),Z1831,Z1831⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6330 u44 44) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3691,(R (R Z7071 u85 85) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4053 u76 76) u84 84),(R Z7360 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1142,(R (R Z5003 u38 38) u76 76),Z1142,Z1142⟩,⟨Z2121,Z5668,Z2121,Z2121⟩,⟨(R u127 Z3163 127),(R Z6667 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4456,(R Z7605 u104 104),(R u15 Z320 15)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨(R u42 Z2349 42),(R (R Z5805 u38 38) u124 124),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3323,(R Z6824 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),(R Z4769 u84 84),(R (R Z7712 u94 94) u104 104),(R u15 Z531 15)⟩,⟨(R u88 Z1649 88),(R (R Z5256 u84 84) u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6079 u70 70),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3543,(R (R Z6969 u70 70) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),Z4878,(R Z7840 u118 118),(R u79 Z744 79)⟩,⟨(R Z1867 u104 104),Z5522,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2862 56),(R Z6486 u118 118),(R u56 Z2862 56),(R u56 Z2862 56)⟩,⟨Z3761,(R Z7105 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z139,(R Z4124 u84 84),(R (R Z7427 u85 85) u104 104),Z139⟩,⟨Z1259,(R (R Z5028 u38 38) u76 76),Z1259,Z1259⟩,⟨(R u42 Z2154 42),Z5713,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R Z6720 u70 70) u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z366,(R Z4556 u38 38),(R Z7637 u94 94),Z366⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5161 u38 38),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2388,(R Z5837 u124 124),Z2388,Z2388⟩,⟨Z3380,Z6844,Z3380,Z3380⟩⟩,⟨⟨(R Z591 u44 44),(R Z4804 u38 38),Z7737,(R Z591 u44 44)⟩,⟨(R Z1759 u106 106),(R (R Z5279 u38 38) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,(R Z6998 u70 70),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z761 15),(R Z4909 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1907,Z5550,Z1907,Z1907⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3813,Z7128,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R (R Z7156 u104 104) u118 118),(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z4953 u76 76),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z1989,(R Z5589 u38 38),Z1989,Z1989⟩,⟨(R u63 Z3030 63),Z6580,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4211 u84 84),(R Z7462 u85 85),(R Z189 u76 76)⟩,⟨(R u58 Z1307 58),(R Z5063 u84 84),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2241,(R Z5748 u124 124),Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R Z6768 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u76 76),(R (R Z7668 u44 44) u104 104),(R u65 Z446 65)⟩,⟨Z1504,(R Z5216 u84 84),Z1504,Z1504⟩,⟨(R Z2475 u44 44),Z6000,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3455,(R (R Z6886 u70 70) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z685,Z4833,(R Z7766 u118 118),Z685⟩,⟨Z1813,Z5439,Z1813,Z1813⟩,⟨(R u49 Z2705 49),Z6254,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3651,(R Z7031 u70 70),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R Z7332 u94 94),Z35⟩,⟨Z980,(R Z4978 u76 76),Z980,Z980⟩,⟨(R u56 Z2047 56),Z5628,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 Z3127 63),(R (R Z6635 u44 44) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z258,Z4340,(R Z7578 u94 94),Z258⟩,⟨Z1381,(R Z5106 u38 38),Z1381,Z1381⟩,⟨Z2328,(R Z5781 u124 124),Z2328,Z2328⟩,⟨(R u63 (R u56 Z3272 56) 63),Z6810,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4753,(R (R Z7692 u44 44) u94 94),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5238 u38 38) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6044 u70 70) u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3512,(R (R Z6937 u70 70) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z726 15),Z4858,(R (R Z7818 u44 44) u104 104),(R u15 Z726 15)⟩,⟨Z1846,(R Z5480 u38 38),Z1846,Z1846⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6410,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3719,(R (R Z7075 u85 85) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4065 u76 76),(R Z7380 u104 104),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R (R Z5010 u76 76) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),(R Z5676 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3175,(R Z6679 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z335 79),Z4496,(R Z7614 u104 104),(R u79 Z335 79)⟩,⟨Z1405,(R Z5139 u38 38),Z1405,Z1405⟩,⟨(R u42 Z2355 42),(R Z5810 u38 38),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3327,(R Z6829 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),(R Z4773 u84 84),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5260 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6084 u44 44) u70 70),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3559,(R (R Z6977 u44 44) u70 70),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z748 79),Z4889,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5532,Z1871,Z1871⟩,⟨(R u56 Z2873 56),(R Z6496 u94 94),(R u56 Z2873 56),(R u56 Z2873 56)⟩,⟨Z3765,(R Z7111 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z149,(R Z4153 u38 38),(R (R Z7434 u85 85) u94 94),Z149⟩,⟨Z1265,(R Z5035 u76 76),Z1265,Z1265⟩,⟨Z2189,(R Z5719 u38 38),Z2189,Z2189⟩,⟨(R u63 Z3232 63),(R (R Z6726 u44 44) u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4600 u38 38),(R (R Z7641 u94 94) u118 118),(R Z379 u24 24)⟩,⟨Z1447,Z5168,Z1447,Z1447⟩,⟨(R Z2395 u106 106),(R Z5858 u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3397,(R Z6851 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),Z4809,(R Z7743 u44 44),(R u15 Z622 15)⟩,⟨(R Z1763 u106 106),(R Z5286 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,Z6147,Z2645,Z2645⟩,⟨Z3615,(R Z7006 u70 70),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4919 u76 76) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1917,(R Z5555 u38 38),Z1917,Z1917⟩,⟨(R u113 Z2956 113),(R Z6544 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3823,(R Z7132 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z7161 u118 118),(R u1 Z18 1)⟩,⟨Z940,(R Z4958 u76 76),Z940,Z940⟩,⟨Z2016,Z5604,Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z6591,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4219 u38 38) u84 84),(R (R Z7468 u85 85) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u82 Z1328 82),(R Z5068 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5755 u38 38),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3258 127),(R Z6781 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4738 u76 76),(R Z7673 u44 44),(R u65 Z452 65)⟩,⟨Z1512,(R Z5222 u84 84),Z1512,Z1512⟩,⟨(R Z2479 u44 44),Z6008,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3462,(R Z6891 u70 70),Z3462,Z3462⟩⟩,⟨⟨Z691,Z4838,(R (R Z7780 u104 104) u118 118),Z691⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨(R u49 Z2713 49),(R Z6286 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3665,(R Z7057 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,Z7340,(R u1 Z40 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z4989 u76 76) u124 124),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z2052 u38 38),(R Z5652 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3138 63),(R Z6643 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4368,Z7588,(R (R Z271 u22 22) u38 38)⟩,⟨Z1392,(R Z5113 u124 124),Z1392,Z1392⟩,⟨Z2339,(R Z5788 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3294 127),Z6815,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4757,(R (R Z7698 u94 94) u104 104),(R Z510 u106 106)⟩,⟨Z1606,(R (R Z5245 u84 84) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R (R Z6942 u70 70) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z731 15),Z4864,(R (R (R Z7825 u44 44) u104 104) u118 118),(R u15 Z731 15)⟩,⟨Z1853,(R Z5497 u124 124),Z1853,Z1853⟩,⟨(R u63 Z2826 63),Z6438,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R Z7079 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4080 u76 76),(R Z7395 u118 118),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5017 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2135,Z5698,Z2135,Z2135⟩,⟨(R u58 Z3190 58),(R (R Z6684 u44 44) u118 118),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4519 u38 38),(R Z7624 u44 44),(R u79 Z344 79)⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨Z2364,Z5824,Z2364,Z2364⟩,⟨Z3353,(R (R Z6834 u44 44) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z573,(R Z4778 u84 84),(R (R Z7724 u44 44) u94 94),Z573⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5266 u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z752 79),Z4894,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z5537,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 (R Z2883 u24 24) 56),(R (R Z6508 u94 94) u104 104),(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩,⟨Z3773,Z7115,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z159,Z4168,(R (R Z7441 u85 85) u94 94),Z159⟩,⟨(R Z1283 u81 81),(R Z5046 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2212 u44 44),(R Z5724 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),(R Z6733 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,(R Z4620 u38 38),Z7646,Z406⟩,⟨Z1456,(R Z5181 u124 124),Z1456,Z1456⟩,⟨(R Z2399 u106 106),Z5865,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3417,(R Z6863 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),Z4814,(R Z7750 u104 104),(R u79 Z646 79)⟩,⟨Z1786,(R Z5299 u84 84),Z1786,Z1786⟩,⟨(R u56 Z2664 56),(R Z6152 u44 44),(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3619,(R Z7013 u70 70),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4924 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,(R Z5564 u124 124),Z1922,Z1922⟩,⟨(R u58 (R u42 Z2968 42) 58),(R Z6552 u44 44),(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩,⟨Z3830,Z7137,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,Z7167,(R u65 Z23 65)⟩,⟨Z963,(R (R Z4964 u76 76) u124 124),Z963,Z963⟩,⟨(R Z2027 u104 104),Z5609,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3063 127),(R Z6604 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4240 u84 84),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u1 Z200 1)⟩,⟨Z1356,Z5089,Z1356,Z1356⟩,⟨Z2295,(R Z5760 u38 38),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z6785 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z471,(R (R Z4742 u38 38) u76 76),(R Z7679 u44 44),Z471⟩,⟨(R Z1522 u22 22),(R (R Z5226 u38 38) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2502 u104 104),Z6016,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3467,(R (R Z6896 u44 44) u70 70),Z3467,Z3467⟩⟩,⟨⟨Z704,Z4848,(R Z7797 u104 104),Z704⟩,⟨Z1824,(R Z5464 u38 38),Z1824,Z1824⟩,⟨(R u113 Z2743 113),(R Z6310 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R Z7063 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4028,(R (R Z7348 u44 44) u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1046 u22 22),(R Z4998 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,Z5659,Z2095,Z2095⟩,⟨(R u127 Z3152 127),(R Z6656 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4424,Z7594,(R u15 Z302 15)⟩,⟨Z1397,Z5123,Z1397,Z1397⟩,⟨Z2344,(R (R Z5794 u38 38) u124 124),Z2344,Z2344⟩,⟨Z3318,Z6820,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z517 15),Z4763,(R (R Z7705 u94 94) u104 104),(R u15 Z517 15)⟩,⟨(R Z1628 u24 24),(R Z5250 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z6067 u70 70),Z2541,Z2541⟩,⟨Z3536,(R (R Z6964 u70 70) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z737 15),(R Z4871 u38 38),(R Z7833 u44 44),(R u15 Z737 15)⟩,⟨Z1860,(R Z5504 u124 124),Z1860,Z1860⟩,⟨(R u127 Z2850 127),(R Z6467 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3756,Z7097,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u76 76),(R Z7417 u85 85),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z5023 u38 38) u76 76),Z1235,Z1235⟩,⟨(R u58 (R u42 Z2144 42) 58),Z5704,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨Z3197,(R Z6703 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z354,Z4540,(R Z7633 u94 94),Z354⟩,⟨Z1413,Z5156,Z1413,Z1413⟩,⟨Z2378,(R Z5830 u124 124),Z2378,Z2378⟩,⟨Z3373,Z6839,Z3373,Z3373⟩⟩,⟨⟨(R Z587 u44 44),(R Z4783 u84 84),(R (R Z7730 u94 94) u118 118),(R Z587 u44 44)⟩,⟨Z1712,(R Z5273 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6112 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,(R Z6992 u70 70),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),Z4900,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,(R Z5542 u38 38),Z1900,Z1900⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6520 u94 94),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,⟨Z3795,(R (R Z7121 u94 94) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z163,(R Z4197 u84 84),(R Z7447 u85 85),Z163⟩,⟨Z1288,(R (R Z5052 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2219,(R Z5730 u124 124),Z2219,Z2219⟩,⟨(R u63 Z3245 63),Z6738,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4648,(R Z7650 u118 118),(R u1 Z420 1)⟩,⟨Z1473,(R Z5188 u124 124),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5915,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3433,(R (R Z6867 u104 104) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z657 79),Z4818,Z7755,(R u79 Z657 79)⟩,⟨Z1796,(R (R Z5305 u84 84) u124 124),Z1796,Z1796⟩,⟨(R (R Z2694 u120 120) u124 124),Z6159,(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩,⟨Z3635,(R (R Z7018 u70 70) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5576,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u58 (R u42 Z2979 42) 58),Z6559,(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩,⟨Z3847,(R Z7143 u118 118),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R (R Z7153 u44 44) u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨(R u63 Z3023 63),(R Z6575 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z174,(R Z4204 u84 84),(R Z7453 u85 85),Z174⟩,⟨(R u58 Z1298 58),(R Z5060 u84 84),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2237,Z5742,Z2237,Z2237⟩,⟨(R u127 Z3251 127),Z6745,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4708,Z7664,(R u65 Z437 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5210 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5991,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R (R Z6876 u44 44) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z671,Z4825,(R (R Z7761 u44 44) u118 118),Z671⟩,⟨Z1808,Z5427,Z1808,Z1808⟩,⟨(R (R (R Z2699 u84 84) u120 120) u124 124),Z6242,(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,⟨Z3644,(R (R Z7027 u44 44) u70 70),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3950,(R Z7304 u85 85),(R u65 Z30 65)⟩,⟨(R Z969 u81 81),(R Z4971 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u56 Z2038 56),(R Z5621 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3096 u44 44),(R Z6624 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4252 u84 84),(R Z7571 u104 104),(R u65 Z238 65)⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨Z2319,Z5767,Z2319,Z2319⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z6807 u94 94),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z480,(R (R Z4749 u76 76) u124 124),(R Z7688 u94 94),Z480⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5234 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6032 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z6929 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4854,(R Z7809 u44 44),(R (R Z721 u70 70) u94 94)⟩,⟨Z1834,(R Z5475 u38 38),Z1834,Z1834⟩,⟨Z2806,(R (R Z6332 u44 44) u85 85),Z2806,Z2806⟩,⟨Z3710,(R Z7072 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4055 u76 76) u84 84),(R Z7363 u104 104),Z88⟩,⟨(R Z1151 u24 24),(R Z5004 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2122,Z5671,Z2122,Z2122⟩,⟨(R u127 Z3164 127),(R Z6668 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4468,Z7609,(R u79 Z328 79)⟩,⟨Z1402,(R Z5136 u124 124),Z1402,Z1402⟩,⟨Z2351,(R Z5806 u38 38),Z2351,Z2351⟩,⟨Z3324,Z6825,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),(R Z4770 u84 84),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),(R Z5257 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2547 49),(R Z6080 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R (R Z6971 u70 70) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),Z4879,(R (R Z7844 u44 44) u118 118),(R u79 Z745 79)⟩,⟨Z1868,(R Z5523 u38 38),Z1868,Z1868⟩,⟨(R u56 Z2865 56),(R Z6488 u118 118),(R u56 Z2865 56),(R u56 Z2865 56)⟩,⟨Z3762,(R Z7107 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4140,(R (R Z7429 u44 44) u85 85),Z141⟩,⟨Z1260,(R Z5031 u76 76),Z1260,Z1260⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z5715 u124 124),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6721 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z376 u24 24),Z4568,(R (R Z7638 u44 44) u94 94),(R Z376 u24 24)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5163 u38 38) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2389,Z5853,Z2389,Z2389⟩,⟨Z3392,Z6845,Z3392,Z3392⟩⟩,⟨⟨Z618,Z4805,Z7738,Z618⟩,⟨(R Z1760 u106 106),(R (R Z5281 u38 38) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3604,(R (R Z6999 u70 70) u118 118),Z3604,Z3604⟩⟩,⟨⟨(R u15 Z762 15),(R Z4910 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z5551 u38 38),Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z6537,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3814,Z7129,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R Z7158 u44 44),(R u1 Z9 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4955 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2001,Z5597,Z2001,Z2001⟩,⟨(R u63 Z3031 63),(R Z6583 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4212 u84 84),(R (R Z7463 u44 44) u85 85),(R Z190 u84 84)⟩,⟨(R u82 Z1316 82),(R (R Z5064 u38 38) u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2273,Z5749,Z2273,Z2273⟩,⟨(R u127 Z3255 127),(R Z6772 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4734 u76 76) u84 84),(R Z7669 u104 104),(R u65 Z447 65)⟩,⟨Z1506,(R Z5218 u84 84),Z1506,Z1506⟩,⟨(R Z2476 u44 44),(R Z6003 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3456,(R Z6888 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z688,Z4834,(R Z7774 u118 118),Z688⟩,⟨Z1814,Z5442,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6256,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3656,(R (R Z7032 u70 70) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,Z7333,(R u1 Z36 1)⟩,⟨Z990,(R Z4980 u76 76),Z990,Z990⟩,⟨Z2048,(R Z5630 u124 124),Z2048,Z2048⟩,⟨(R u63 Z3128 63),(R (R Z6636 u44 44) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4348,(R (R Z7581 u94 94) u104 104),(R Z268 u22 22)⟩,⟨Z1388,Z5107,Z1388,Z1388⟩,⟨Z2329,Z5782,Z2329,Z2329⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z6811 u104 104),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4754,(R Z7694 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5239 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6050 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3514,(R (R Z6938 u70 70) u85 85),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z727 15),(R Z4859 u38 38),(R Z7819 u104 104),(R u15 Z727 15)⟩,⟨Z1847,Z5484,Z1847,Z1847⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6423 u104 104),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3722,(R Z7076 u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4067 u76 76),(R (R Z7381 u104 104) u118 118),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R Z5011 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),(R (R Z5678 u38 38) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,(R Z6680 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),Z4500,(R Z7615 u104 104),(R u79 Z340 79)⟩,⟨Z1406,Z5140,Z1406,Z1406⟩,⟨Z2358,(R (R Z5812 u38 38) u124 124),Z2358,Z2358⟩,⟨Z3328,(R Z6830 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),(R Z4774 u84 84),(R Z7719 u94 94),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5262 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6087 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3560,(R Z6979 u70 70),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z749 79),Z4890,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5533 u38 38),Z1885,Z1885⟩,⟨(R u56 Z2880 56),(R (R Z6505 u94 94) u104 104),(R u56 Z2880 56),(R u56 Z2880 56)⟩,⟨Z3767,Z7112,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z152,(R Z4155 u38 38),(R (R Z7436 u85 85) u94 94),Z152⟩,⟨Z1267,(R Z5042 u76 76),Z1267,Z1267⟩,⟨Z2204,(R Z5720 u38 38),Z2204,Z2204⟩,⟨(R u63 Z3234 63),(R Z6727 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4604 u38 38),Z7643,(R u88 Z385 88)⟩,⟨Z1452,(R Z5170 u124 124),Z1452,Z1452⟩,⟨(R Z2396 u106 106),Z5859,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3399,Z6853,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z630 15),(R Z4811 u124 124),(R Z7746 u118 118),(R u15 Z630 15)⟩,⟨Z1765,(R Z5288 u84 84),Z1765,Z1765⟩,⟨Z2647,Z6148,Z2647,Z2647⟩,⟨Z3616,(R (R Z7007 u70 70) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z766 15),(R Z4920 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1918,(R (R Z5557 u38 38) u124 124),Z1918,Z1918⟩,⟨(R u113 Z2958 113),Z6546,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3826,Z7133,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R Z7163 u44 44),(R u65 Z19 65)⟩,⟨Z941,(R Z4960 u76 76),Z941,Z941⟩,⟨Z2019,(R Z5606 u124 124),Z2019,Z2019⟩,⟨(R u127 Z3057 127),(R Z6595 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z194,(R Z4232 u84 84),(R (R (R Z7469 u44 44) u85 85) u104 104),Z194⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5069 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5756 u38 38),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3259 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z455,(R Z4739 u76 76),Z7674,Z455⟩,⟨Z1513,(R Z5223 u84 84),Z1513,Z1513⟩,⟨Z2492,(R Z6011 u44 44),Z2492,Z2492⟩,⟨Z3463,(R Z6893 u70 70),Z3463,Z3463⟩⟩,⟨⟨Z693,(R Z4840 u38 38),(R Z7788 u44 44),Z693⟩,⟨Z1819,Z5454,Z1819,Z1819⟩,⟨(R u49 Z2718 49),(R Z6288 u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3668,Z7058,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4008,(R Z7341 u118 118),(R u1 Z42 1)⟩,⟨(R Z995 u24 24),(R Z4990 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u63 Z3139 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4408,(R Z7590 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,Z5114,Z1393,Z1393⟩,⟨Z2340,(R Z5790 u38 38),Z2340,Z2340⟩,⟨(R u127 Z3300 127),(R Z6816 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4759 u38 38),(R (R Z7700 u44 44) u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1618,(R Z5246 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2534 113),(R Z6062 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3522,(R (R Z6943 u70 70) u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z732 15),(R Z4866 u124 124),(R Z7827 u104 104),(R u15 Z732 15)⟩,⟨Z1854,Z5498,Z1854,Z1854⟩,⟨(R u127 Z2846 127),(R Z6444 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3737,(R (R Z7080 u85 85) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u76 76),(R Z7413 u85 85),(R u65 Z117 65)⟩,⟨(R u88 Z1216 88),(R (R Z5019 u76 76) u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2141 42),(R Z5700 u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u58 Z3194 58),Z6691,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4520 u38 38),(R (R Z7625 u44 44) u118 118),(R u79 Z346 79)⟩,⟨Z1410,(R Z5148 u38 38),Z1410,Z1410⟩,⟨(R u42 Z2367 42),(R Z5826 u124 124),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3355,(R Z6835 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z576,(R Z4779 u84 84),(R (R (R Z7725 u44 44) u94 94) u118 118),Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5267 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z753 79),(R Z4896 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),Z5538,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u56 (R Z2884 u24 24) 56),(R Z6511 u94 94),(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩,⟨Z3774,(R Z7116 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z160,Z4172,(R Z7444 u85 85),Z160⟩,⟨(R Z1285 u81 81),(R Z5047 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2214 u44 44),Z5726,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3240 63),Z6735,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4628,(R Z7647 u44 44),(R u1 Z408 1)⟩,⟨Z1464,Z5183,Z1464,Z1464⟩,⟨(R Z2400 u106 106),(R Z5868 u124 124),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3418,(R (R Z6864 u44 44) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),Z4815,(R Z7751 u104 104),(R u79 Z647 79)⟩,⟨Z1787,(R (R Z5301 u84 84) u124 124),Z1787,Z1787⟩,⟨(R u56 Z2665 56),Z6155,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3620,(R (R Z7014 u70 70) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4925 u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z5565,Z1923,Z1923⟩,⟨(R u58 (R u42 Z2971 42) 58),Z6555,(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩,⟨Z3831,(R Z7138 u104 104),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R Z7168 u118 118),(R u65 Z24 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4965 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2028 u104 104),Z5613,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3068 u124 124),(R Z6611 u44 44),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4245 u84 84) u124 124),(R (R Z7480 u44 44) u85 85),(R u1 Z201 1)⟩,⟨Z1357,Z5090,Z1357,Z1357⟩,⟨Z2300,Z5762,Z2300,Z2300⟩,⟨Z3264,(R (R Z6786 u85 85) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u42 Z472 42),(R Z4743 u76 76),(R (R Z7680 u44 44) u118 118),(R u42 Z472 42)⟩,⟨(R Z1525 u22 22),(R Z5227 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2504 u104 104),Z6019,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3498,(R Z6898 u70 70),Z3498,Z3498⟩⟩,⟨⟨Z710,Z4849,(R (R Z7798 u44 44) u104 104),Z710⟩,⟨Z1825,Z5469,Z1825,Z1825⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6312 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3686,(R Z7066 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R Z7350 u94 94),(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),(R (R Z5000 u76 76) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,(R Z5661 u124 124),Z2096,Z2096⟩,⟨(R u127 Z3153 127),Z6659,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4436 u38 38),(R Z7595 u118 118),(R u15 Z305 15)⟩,⟨Z1398,Z5126,Z1398,Z1398⟩,⟨Z2345,(R Z5795 u38 38),Z2345,Z2345⟩,⟨Z3319,Z6821,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),Z4764,(R (R Z7707 u44 44) u94 94),(R u15 Z518 15)⟩,⟨Z1629,(R Z5252 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2542 49),(R Z6068 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3539,(R (R Z6966 u44 44) u70 70),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z741 15),(R Z4872 u38 38),(R Z7834 u44 44),(R u15 Z741 15)⟩,⟨Z1864,(R Z5508 u124 124),Z1864,Z1864⟩,⟨(R u127 Z2852 127),(R Z6474 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3758,Z7099,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4120 u76 76),(R (R Z7423 u85 85) u94 94),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5024 u38 38) u76 76),Z1254,Z1254⟩,⟨(R u42 Z2145 42),(R Z5707 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3201,(R Z6713 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z357,(R Z4545 u124 124),(R Z7634 u94 94),Z357⟩,⟨Z1414,(R Z5157 u38 38),Z1414,Z1414⟩,⟨Z2382,Z5831,Z2382,Z2382⟩,⟨Z3375,(R Z6841 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z588 u44 44),Z4799,(R Z7734 u104 104),(R Z588 u44 44)⟩,⟨(R Z1735 u38 38),(R (R Z5275 u84 84) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2622 113),Z6120,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3596,(R (R Z6994 u70 70) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z758,(R Z4903 u124 124),Z758,Z758⟩,⟨Z1901,Z5543,Z1901,Z1901⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6521 u94 94),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,⟨Z3799,(R (R Z7123 u44 44) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z164,(R Z4199 u84 84),(R (R Z7448 u44 44) u85 85),Z164⟩,⟨Z1289,(R Z5053 u76 76),Z1289,Z1289⟩,⟨Z2223,Z5731,Z2223,Z2223⟩,⟨(R u63 Z3247 63),Z6739,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4676,(R Z7653 u104 104),(R u1 Z421 1)⟩,⟨Z1492,Z5189,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5931,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R Z6869 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z658 79),Z4820,Z7756,(R u79 Z658 79)⟩,⟨Z1797,(R Z5306 u84 84),Z1797,Z1797⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z6162 u118 118),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,⟨Z3637,(R (R Z7019 u70 70) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4929 u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5577,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u58 (R u42 Z2981 42) 58),(R Z6561 u118 118),(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩,⟨Z3848,Z7146,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R Z7154 u104 104),(R u1 Z6 1)⟩,⟨(R u86 (R u82 Z907 82) 86),(R (R Z4936 u76 76) u84 84),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1978,(R Z5586 u124 124),Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z6576 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z180,(R Z4208 u84 84),(R Z7458 u85 85),Z180⟩,⟨(R u58 Z1301 58),(R Z5061 u84 84),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2238,Z5743,Z2238,Z2238⟩,⟨(R u127 Z3252 127),(R Z6746 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4716 u124 124),(R Z7665 u118 118),(R u65 Z440 65)⟩,⟨Z1501,(R Z5211 u84 84),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5995,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z6879 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z676,Z4827,Z7763,Z676⟩,⟨Z1809,(R Z5429 u124 124),Z1809,Z1809⟩,⟨Z2700,Z6246,Z2700,Z2700⟩,⟨Z3645,(R (R Z7028 u44 44) u70 70),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3954,Z7320,(R u65 Z32 65)⟩,⟨Z978,(R Z4975 u76 76),Z978,Z978⟩,⟨Z2039,(R (R Z5623 u38 38) u124 124),Z2039,Z2039⟩,⟨Z3124,(R Z6631 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4320,(R Z7573 u44 44),(R (R Z244 u70 70) u85 85)⟩,⟨Z1371,Z5104,Z1371,Z1371⟩,⟨Z2326,Z5775,Z2326,Z2326⟩,⟨(R u63 Z3270 63),Z6808,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z491,(R Z4750 u76 76),(R (R Z7690 u94 94) u104 104),Z491⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5236 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6038 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3508,(R (R Z6934 u70 70) u85 85),Z3508,Z3508⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4855,(R (R Z7810 u44 44) u118 118),(R (R Z722 u70 70) u94 94)⟩,⟨Z1837,(R Z5477 u38 38),Z1837,Z1837⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6336 u85 85),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3716,(R Z7073 u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4061 u76 76),(R Z7377 u104 104),(R u1 Z89 1)⟩,⟨(R Z1153 u24 24),(R Z5006 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,(R Z5672 u38 38),Z2125,Z2125⟩,⟨(R u127 Z3165 127),(R Z6675 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4480 u38 38),(R Z7610 u118 118),(R u79 Z331 79)⟩,⟨Z1403,Z5137,Z1403,Z1403⟩,⟨Z2352,(R Z5807 u38 38),Z2352,Z2352⟩,⟨Z3325,Z6826,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),(R Z4771 u84 84),(R (R Z7714 u94 94) u104 104),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),(R Z5258 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R (R Z6082 u44 44) u70 70),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3555,(R Z6972 u70 70),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z746 79),(R Z4881 u124 124),(R (R Z7846 u44 44) u118 118),(R u79 Z746 79)⟩,⟨(R Z1869 u104 104),Z5528,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2870 56),(R Z6494 u94 94),(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3763,Z7108,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z146,Z4144,(R Z7431 u85 85),Z146⟩,⟨Z1262,(R Z5032 u76 76),Z1262,Z1262⟩,⟨(R u58 (R u42 Z2156 42) 58),Z5716,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z6722 u70 70),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4584 u124 124),(R Z7639 u94 94),(R Z377 u24 24)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5164 u38 38),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2390,(R Z5855 u124 124),Z2390,Z2390⟩,⟨Z3394,(R Z6846 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z619 15),Z4807,(R Z7739 u118 118),(R u15 Z619 15)⟩,⟨Z1761,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2635 113),(R Z6143 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R Z7002 u70 70) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4912 u38 38) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z5553 u38 38),Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z6540,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3816,(R Z7130 u104 104),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7159,(R u1 Z12 1)⟩,⟨Z917,(R Z4956 u76 76),Z917,Z917⟩,⟨Z2002,Z5598,Z2002,Z2002⟩,⟨(R u63 Z3036 63),Z6587,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4216 u84 84),(R Z7465 u85 85),(R (R Z191 u76 76) u84 84)⟩,⟨Z1317,(R Z5065 u84 84),Z1317,Z1317⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5752 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3256 127),(R Z6774 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4736 u76 76),(R Z7670 u104 104),(R u65 Z449 65)⟩,⟨Z1507,(R (R Z5220 u84 84) u124 124),Z1507,Z1507⟩,⟨(R Z2477 u44 44),(R Z6004 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R Z6889 u70 70),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z4836 u124 124),(R (R Z7777 u44 44) u104 104),Z689⟩,⟨Z1815,Z5443,Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6280,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R (R Z7034 u70 70) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,(R Z7336 u104 104),(R u1 Z37 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4982 u38 38) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u56 Z2049 56),Z5643,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u63 Z3136 63),(R Z6639 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4352,(R Z7585 u94 94),(R Z269 u38 38)⟩,⟨Z1389,Z5110,Z1389,Z1389⟩,⟨Z2330,(R Z5784 u124 124),Z2330,Z2330⟩,⟨(R u63 Z3274 63),(R Z6813 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4755,(R (R Z7695 u94 94) u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5242 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6054 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3515,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z728 15),Z4860,(R (R Z7821 u104 104) u118 118),(R u15 Z728 15)⟩,⟨Z1848,(R Z5486 u124 124),Z1848,Z1848⟩,⟨(R u63 Z2820 63),Z6428,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3724,(R (R Z7077 u44 44) u85 85),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4077 u76 76),(R Z7388 u44 44),(R u1 Z104 1)⟩,⟨(R Z1181 u85 85),(R (R Z5012 u38 38) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2133 u106 106),(R Z5679 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z3184 58),(R (R Z6682 u44 44) u118 118),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4516,(R (R Z7616 u104 104) u118 118),(R u79 Z341 79)⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨(R u42 Z2360 42),(R Z5813 u38 38),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3351,(R Z6831 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4775 u38 38) u84 84),(R Z7720 u94 94),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5263 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6088 u70 70),Z2594,Z2594⟩,⟨Z3561,(R (R Z6980 u70 70) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z750 79),(R Z4892 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z5534,Z1886,Z1886⟩,⟨(R u56 (R Z2881 u24 24) 56),(R (R Z6506 u94 94) u104 104),(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,⟨Z3769,(R Z7113 u44 44),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z155,(R Z4156 u38 38),(R (R (R Z7437 u85 85) u94 94) u104 104),Z155⟩,⟨Z1268,(R Z5043 u76 76),Z1268,Z1268⟩,⟨(R Z2210 u44 44),(R Z5721 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3235 63),(R Z6728 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4608 u38 38),Z7644,(R u88 Z396 88)⟩,⟨Z1453,Z5171,Z1453,Z1453⟩,⟨(R Z2397 u106 106),(R Z5862 u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3413,(R Z6854 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z634 15),Z4812,(R Z7748 u104 104),(R u15 Z634 15)⟩,⟨Z1782,(R (R Z5290 u84 84) u124 124),Z1782,Z1782⟩,⟨(R u56 Z2652 56),(R Z6150 u44 44),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3617,(R (R Z7009 u70 70) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4922 u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1919,(R Z5558 u38 38),Z1919,Z1919⟩,⟨(R Z2961 u122 122),Z6548,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3828,Z7134,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7164 u44 44),(R u65 Z20 65)⟩,⟨Z960,(R Z4961 u76 76),Z960,Z960⟩,⟨(R Z2024 u104 104),Z5607,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6596 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4237 u84 84),(R (R Z7470 u85 85) u104 104),(R u1 Z195 1)⟩,⟨Z1341,(R (R Z5071 u84 84) u124 124),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5757 u38 38),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3260 127),(R Z6783 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z459,(R Z4740 u76 76),Z7675,Z459⟩,⟨Z1516,(R Z5224 u84 84),Z1516,Z1516⟩,⟨Z2493,(R Z6012 u44 44),Z2493,Z2493⟩,⟨Z3464,(R (R Z6894 u70 70) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z694,Z4844,(R Z7792 u118 118),Z694⟩,⟨Z1821,(R Z5455 u38 38),Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R Z6302 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,(R Z7061 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u38 38),(R Z7343 u94 94),(R u1 Z44 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4991 u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u42 Z2084 42),(R Z5654 u38 38),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3140 63),(R Z6654 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4416 u124 124),Z7591,(R (R Z273 u22 22) u38 38)⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨Z2342,(R Z5791 u38 38),Z2342,Z2342⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6818 u94 94),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4760,(R Z7702 u94 94),Z512⟩,⟨Z1619,(R Z5247 u84 84),Z1619,Z1619⟩,⟨(R u113 Z2537 113),(R Z6063 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z734 15),Z4867,(R (R Z7828 u104 104) u118 118),(R u15 Z734 15)⟩,⟨Z1858,Z5499,Z1858,Z1858⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3739,Z7095,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4088 u38 38) u76 76),(R Z7415 u85 85),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5020 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u58 (R u42 Z2142 42) 58),Z5701,(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u58 Z3195 58),(R Z6695 u118 118),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z349,Z4524,Z7627,Z349⟩,⟨Z1411,Z5153,Z1411,Z1411⟩,⟨Z2376,Z5827,Z2376,Z2376⟩,⟨Z3357,(R Z6836 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z579,(R Z4780 u84 84),(R Z7727 u94 94),Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5268 u38 38) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3589,(R (R Z6989 u70 70) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),Z4897,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z5540 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u56 (R Z2885 u24 24) 56),(R Z6512 u94 94),(R u56 (R Z2885 u24 24) 56),(R u56 (R Z2885 u24 24) 56)⟩,⟨Z3793,(R Z7118 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z161,Z4176,(R Z7445 u85 85),Z161⟩,⟨(R Z1286 u81 81),(R (R Z5049 u76 76) u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2217,Z5727,Z2217,Z2217⟩,⟨(R u63 Z3241 63),Z6736,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4632,Z7648,(R u1 Z414 1)⟩,⟨Z1470,(R Z5185 u124 124),Z1470,Z1470⟩,⟨Z2401,(R Z5871 u124 124),Z2401,Z2401⟩,⟨Z3420,(R Z6865 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),Z4816,(R (R Z7752 u104 104) u118 118),(R u79 Z648 79)⟩,⟨Z1788,(R Z5302 u84 84),Z1788,Z1788⟩,⟨(R u56 Z2666 56),Z6156,(R u56 Z2666 56),(R u56 Z2666 56)⟩,⟨Z3632,(R (R Z7016 u70 70) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4926 u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1955,Z5573,Z1955,Z1955⟩,⟨(R u58 (R u42 Z2977 42) 58),Z6556,(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩,⟨Z3832,Z7139,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R Z7170 u118 118),(R u65 Z25 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4966 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2029,Z5616,Z2029,Z2029⟩,⟨(R u58 Z3073 58),(R Z6612 u44 44),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4247 u84 84) u124 124),(R (R Z7484 u85 85) u118 118),(R u1 Z211 1)⟩,⟨Z1362,(R Z5093 u38 38),Z1362,Z1362⟩,⟨Z2316,Z5763,Z2316,Z2316⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z6788 u44 44) u85 85),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4745 u76 76),Z7682,(R u42 Z474 42)⟩,⟨(R Z1526 u22 22),(R Z5230 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2505 u104 104),(R Z6023 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3500,(R (R Z6899 u70 70) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4850 u38 38),(R Z7799 u104 104),(R (R Z718 u70 70) u94 94)⟩,⟨Z1828,(R Z5471 u124 124),Z1828,Z1828⟩,⟨(R u56 Z2755 56),(R (R Z6323 u85 85) u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3688,(R Z7069 u85 85),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4036,Z7356,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R Z5001 u76 76),Z1129,Z1129⟩,⟨Z2099,Z5662,Z2099,Z2099⟩,⟨(R u127 Z3154 127),Z6660,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4440,Z7602,(R u15 Z308 15)⟩,⟨Z1399,Z5128,Z1399,Z1399⟩,⟨Z2347,(R Z5802 u38 38),Z2347,Z2347⟩,⟨Z3320,(R Z6822 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),(R Z4766 u124 124),(R Z7709 u94 94),(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),(R Z5253 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R (R Z6075 u70 70) u104 104),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3540,(R Z6967 u70 70),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4874 u38 38) u124 124),(R (R Z7835 u44 44) u118 118),(R u79 Z742 79)⟩,⟨(R Z1865 u104 104),Z5511,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2855 u120 120),(R Z6476 u44 44),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3759,(R Z7100 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4121 u84 84),(R Z7424 u85 85),(R u65 Z129 65)⟩,⟨Z1256,(R (R Z5025 u38 38) u76 76),Z1256,Z1256⟩,⟨(R u58 (R u42 Z2146 42) 58),(R Z5708 u38 38),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6715 u70 70),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z360,(R Z4547 u124 124),(R Z7635 u94 94),Z360⟩,⟨Z1421,(R Z5159 u38 38),Z1421,Z1421⟩,⟨Z2383,(R Z5833 u124 124),Z2383,Z2383⟩,⟨Z3376,Z6842,Z3376,Z3376⟩⟩,⟨⟨(R Z589 u44 44),Z4800,Z7735,(R Z589 u44 44)⟩,⟨Z1750,(R Z5276 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2623 113),Z6130,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3598,(R Z6995 u70 70),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4904 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1905,Z5547,Z1905,Z1905⟩,⟨(R u49 Z2927 49),(R Z6522 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3800,(R Z7125 u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z165,(R Z4200 u84 84),(R Z7449 u85 85),Z165⟩,⟨(R u58 Z1292 58),(R (R Z5056 u76 76) u124 124),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2224,Z5738,Z2224,Z2224⟩,⟨(R u127 Z3248 127),(R Z6741 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4680,(R Z7655 u44 44),(R u1 Z423 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5192 u124 124),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5939,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3436,Z6870,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z659 79),Z4821,(R Z7757 u118 118),(R u79 Z659 79)⟩,⟨Z1798,(R (R Z5308 u84 84) u124 124),Z1798,Z1798⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6163 u118 118),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3639,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4931 u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5579 u124 124),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u58 (R u42 Z2984 42) 58),(R Z6562 u118 118),(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩,⟨Z3849,Z7149,Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31732 ok31732)
