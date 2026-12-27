import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 56627600613383) (lf 927837185984806956) (lf 56627600613383) (lf 56627600613383)) (node (lf 8634058124478159274122) (lf 909801896485879816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1062942977796210730) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 138552290541646) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416773) (lf 1062926485121433612) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672658419772) (lf 8707746009480191049784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403094675) (lf 7600815242275805528080) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 990868890211549196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008927827197329564) (lf 909808493555744788) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326211)) (node (node (lf 121506572230805) (lf 14362001432) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094009373) (lf 860290894866645042) (lf 4094009373) (lf 4094009373)) (node (lf 15503777959) (lf 891810587452260388) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 14227767340) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 846751500763267080) (lf 6510223439) (lf 6510223439)) (node (lf 8121131093) (lf 1098979471933243440) (lf 8121131093) (lf 8121131093))) (node (node (lf 9887580933094851559428) (lf 1008908582051905594) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 131956428636256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 990868890009862156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 8707773033276978577468) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85771907383428) (lf 8855220860888101011472) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 945860935041040404) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450596896) (lf 7231970434992514236436) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 819740897712635932) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094107697) (lf 891820484734795844) (lf 4094107697) (lf 4094107697)) (node (lf 16846266603) (lf 1098981670956531748) (lf 16846266603) (lf 16846266603)) (lf 3162451))) (node (node (node (lf 9463472261) (lf 123158389325848) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 981902372551442476) (lf 12416524425) (lf 12416524425)) (node (lf 102158438020455122562727954) (lf 7305757404690416893960) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 1098987168514752560) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 1008919577168183374) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 105012488036360) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139035) (lf 8117450174931155845132) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889000144529899614) (lf 8707854102468317904964) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14429905047) (lf 963849493148254224) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 111057050353700) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 990873288056635412) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 1564827) (lf 119857237147676) (lf 1564827) (lf 1564827)) (node (lf 125357547602052) (lf 134148203995216) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091627) (lf 6936777503711955402790) (lf 139104396091627) (lf 139104396091627)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 100066497314860) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350187) (lf 123156980039726) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132995624981) (lf 666609713886167052) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 9002857882564526833714) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907356971112272592904) (lf 131954482544752) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7852154917) (lf 891787499385962504) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057749) (lf 891794094777729044) (lf 68725987057749) (lf 68725987057749)) (lf 8658067569)) (node (node (lf 14698111123) (lf 113254932512792) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 882810541734133802) (lf 138001260109979) (lf 138001260109979)) (node (lf 2007269) (lf 93463857414180) (lf 2007269) (lf 2007269)) (lf 3359031)) (node (node (lf 794657) (lf 95668786282536) (lf 794657) (lf 794657)) (node (lf 5436383241) (lf 6567707497755597504520) (lf 5436383241) (lf 5436383241)) (node (lf 16040943791) (lf 1098971775351783466) (lf 16040943791) (lf 16040943791)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1080959575597105196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 1098953083654012936) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 882803388063301680) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 963877534318641198) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 765688905688498188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245789) (lf 990893079265935416) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161207443) (lf 783705503087034384) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 81370236092436) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1062930883168043028) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 88521223348365) (lf 983064) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107757) (lf 1062954527366152242) (lf 8389107757) (lf 8389107757)) (node (lf 131956832239784) (lf 846777889042399268) (lf 131956832239784) (lf 131956832239784)) (lf 3342661))) (node (node (node (lf 1597587) (lf 107212852920344) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 16107044908) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412305) (lf 990866690986606600) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461525) (lf 990895278289027120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9887652997286160605188) (lf 14228414548) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3288719377) (lf 138554572243056) (lf 3288719377) (lf 3288719377)) (node (lf 15034138836) (lf 9002812825677532119052) (lf 15034138836) (lf 15034138836)) (node (lf 9445872513900345131196) (lf 9003002003250161090620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 954848892909928580) (lf 113259361976336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 1098983322371915796) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 7748479269057321205780) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 778273) (lf 954848888547016732) (lf 778273) (lf 778273)) (node (lf 1441222253261226016) (lf 945863680263340100) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16040943787) (lf 108857020432420) (lf 16040943787) (lf 16040943787)) (lf 3293523))) (node (node (node (lf 13221601413) (lf 138551552344088) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622626) (lf 1008926169741606956) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 118211795902611) (lf 882780299124572168) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 129749620490288) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 1008923975214694486) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 115461539487826) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 990868890010124300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1062958370958999622) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598996) (lf 85764859985944) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416630952) (lf 120959097602084) (lf 12416630952) (lf 12416630952)) (node (lf 1925283) (lf 9003001981259928535060) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 1564815) (lf 138548935098396) (lf 1564815) (lf 1564815)) (node (lf 5839118407) (lf 1098993765584724050) (lf 5839118407) (lf 5839118407)) (node (lf 138554573168874) (lf 9002857875967457067046) (lf 138554573168874) (lf 138554573168874)) (lf 3539297))) (node (node (node (lf 1122313) (lf 1335340) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 8043735274921919152174) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045637) (lf 7748299120674179547148) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 990889780731052082) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520417976457) (lf 79167790186512) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236857) (lf 1098983321566609416) (lf 7852236857) (lf 7852236857)) (node (lf 12839492374438441861204) (lf 747678905225494548) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034785)) (node (node (lf 1286173) (lf 131948911886360) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 105015977410608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 103358119936036) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 123156108116112) (lf 8855256902879259574312) (lf 123156108116112) (lf 123156108116112)) (node (lf 12175328519692063694914) (lf 7453151213295266594824) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 8707691958588081111082) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 927841584031383596) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 9002758780282980319240) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 846777889042399280) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134471) (lf 7305676342096147333132) (lf 14430134471) (lf 14430134471)) (node (lf 139105067049149) (lf 8707854095871248138296) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1220629) (lf 927820693310373904) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 860285395295158292) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 7305712375291212873748) (lf 778319) (lf 778319)) (lf 3440913)) (node (node (lf 121508719763613) (lf 116556286296088) (lf 121508719763613) (lf 121508719763613)) (node (lf 16912982202) (lf 882806688410271800) (lf 16912982202) (lf 16912982202)) (node (lf 16107995304) (lf 1062950674377408548) (lf 16107995304) (lf 16107995304)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 107214597963800) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1080977167783411756) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965201) (lf 9002812823478508863496) (lf 7583965201) (lf 7583965201)) (node (lf 134706416615636) (lf 909834881834975280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 702640716170477700) (lf 14631329882) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288702993) (lf 8265123242996786741326) (lf 3288702993) (lf 3288702993)) (node (lf 1794139) (lf 828739302619283468) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 9002902928456405270596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1677910023) (lf 123154966773776) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 12818186276) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 7748515297854340235284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 778263) (lf 85769960390684) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 1098986074036666436) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 129749620490276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 1135030259721961516) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 9002920909869565952008) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 1062970465587003440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 1008926174237950042) (lf 13892968591) (lf 13892968591)) (node (lf 4094107699) (lf 860268901815189512) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956382669815962) (lf 9003001976861882023948) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 1098999263142838352) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 783718697226534936) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281242) (lf 860285396503117862) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876069) (lf 846767993437601828) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 2214830097) (lf 837761893560320040) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 6789032397843495747592) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 1098969576328790054) (lf 7584211023) (lf 7584211023)) (lf 3424615))) (node (node (node (lf 79790579942186610048679940) (lf 117658683621420) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 8043735281518988918842) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879364) (lf 76969035464716) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846250171) (lf 7231970454783723536440) (lf 16846250171) (lf 16846250171))) (node (node (lf 87970662170764) (lf 1008885487810838544) (lf 87970662170764) (lf 87970662170764)) (node (lf 4093943829) (lf 105012755988492) (lf 4093943829) (lf 4093943829)) (node (lf 123709890977949) (lf 6936741465019331723284) (lf 123709890977949) (lf 123709890977949)) (lf 1056865)) (node (node (lf 51131384569869) (lf 11677319192) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 111063492804656) (lf 4094124077) (lf 4094124077)) (node (lf 1958119) (lf 5369102372) (lf 1958119) (lf 1958119)) (lf 3375425)) (node (node (lf 417827) (lf 11275272232) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 747672307484622856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242032) (lf 8707709972986590625834) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 1135007169977434156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999912930287337614) (lf 8707628889501600137224) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 101160438923312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 100066497855542) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 123159932829786) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430036119) (lf 828739301008605196) (lf 14430036119) (lf 14430036119)) (node (lf 141304224653533) (lf 882808886426894396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5704491029) (lf 1080943082922672144) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 882786897200971796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 6936804515414115024916) (lf 1827023) (lf 1827023)) (lf 3326229)) (node (node (lf 121508719730829) (lf 1135039055815114776) (lf 121508719730829) (lf 121508719730829)) (node (lf 16912982172) (lf 1098983324787834936) (lf 16912982172) (lf 16912982172)) (node (lf 7315742763) (lf 909830483788398628) (lf 7315742763) (lf 7315742763)) (lf 3490127))) (node (node (node (lf 4630618117) (lf 113262784528408) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 1008922871206674476) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 50033618231379) (lf 8117396129536604045320) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147495) (lf 1062957271447273520) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771571798148) (lf 16107724912) (lf 85771571798148) (lf 85771571798148)) (node (lf 7583703057) (lf 9298140915524447191126) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825608357357961242) (lf 846753701128798220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 1062957271447371844) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 7896161305839299887120) (lf 12282159251) (lf 12282159251)) (node (lf 8120639513) (lf 107764957872164) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 9002902902068126203924) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 1319055) (lf 102265050841116) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 1098987168514957382) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 1099008059235991588) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 1135014318951071772) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 819750797746552878) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 9003001974662858768392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756607032) (lf 828760193340211250) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 44531361882121) (lf 123156242038880) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058533) (lf 74773166325768) (lf 4094058533) (lf 4094058533)) (node (lf 53332555816989) (lf 801722100888141844) (lf 53332555816989) (lf 53332555816989)) (node (lf 1827007) (lf 9003074078436385194076) (lf 1827007) (lf 1827007))) (node (node (lf 10537361547) (lf 92367030124568) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393267) (lf 1098969576328912934) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 846770192460890148) (lf 7852564549) (lf 7852564549)) (lf 3244337)) (node (node (lf 270361) (lf 1008898681950535720) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 666607514057605128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 891806189405732906) (lf 16175194343) (lf 16175194343)) (lf 3375473))) (node (node (node (lf 756683911430455428) (lf 131952334995500) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350157) (lf 119860592590926) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916693) (lf 882782497342259212) (lf 14295916693) (lf 14295916693)) (node (lf 68727329366109) (lf 8707709980683172020280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 756683905188560912) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950966112276) (lf 882810539720867852) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 139103322218709) (lf 828743699055116308) (lf 139103322218709) (lf 139103322218709)) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 100063611633688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 129755190755376) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 134148203610148) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 3020234789) (lf 8855446054063609479208) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173398212802) (lf 828737101985251336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952557) (lf 8117450191423830261802) (lf 17248952557) (lf 17248952557)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 954858784151683116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 74772159692808) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 9003074050948594499626) (lf 7986896979) (lf 7986896979))) (node (node (lf 2885787659) (lf 878301994572759086) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 117661971955796) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295802005) (lf 1098955282677268492) (lf 14295802005) (lf 14295802005)) (node (lf 114852675792889672658288700) (lf 891813886658396216) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 8264898028930557345808) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 1098983321835044876) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1135030266232520860) (lf 81369229557780) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 103914386186381) (lf 14630469656) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 882810542271004722) (lf 8389107757) (lf 8389107757)) (node (lf 16175128745) (lf 97861903990820) (lf 16175128745) (lf 16175128745)) (lf 3227973))) (node (node (node (lf 1335435) (lf 1008913528579162128) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 14362001452) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 882780298319101960) (lf 7583965263) (lf 7583965263)) (node (lf 8389566549) (lf 882808885621522480) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887652990688889487364) (lf 1008913531397734458) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719405) (lf 15033368672) (lf 3288719405) (lf 3288719405)) (node (lf 15101255893) (lf 1062926485121531916) (lf 15101255893) (lf 15101255893)) (node (lf 139104664395965) (lf 990895278289190972) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 954848892909928580) (lf 100065222246416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466999) (lf 945837291984273428) (lf 466999) (lf 466999)) (node (lf 17248821469) (lf 7305757411287486660628) (lf 17248821469) (lf 17248821469)) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 837755296490553372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441184869865881632) (lf 909834883244310596) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15906726091) (lf 107757508788260) (lf 15906726091) (lf 15906726091)) (lf 3195219))) (node (node (node (lf 10000343173) (lf 131954482479128) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 1008923970718318636) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222074355730) (lf 846751502105542664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 111056043720752) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 1008919579315667022) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 105012756471820) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 8707745985290935238668) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 9003002007648207601732) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 9298122862643030704144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416630952) (lf 12818448420) (lf 12416630952) (lf 12416630952)) (node (lf 1892515) (lf 1098959680724140052) (lf 1892515) (lf 1892515)) (lf 3424553)) (node (node (lf 1826971) (lf 123155772080156) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 990907373118521426) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091621) (lf 9002812839971183280166) (lf 139104396091621) (lf 139104396091621)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 107214597963820) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131661) (lf 131953073193006) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158341) (lf 6936642381429482881036) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 9002893911361545863218) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429036952849072140) (lf 138551552344184) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7852154901) (lf 945830694914506760) (lf 7852154901) (lf 7852154901)) (node (lf 53332555767837) (lf 81369229459476) (lf 53332555767837) (lf 53332555767837)) (lf 8658067553)) (node (node (lf 12550627467) (lf 117653515894808) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1098971775352168490) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876165) (lf 1062942977795899428) (lf 1876165) (lf 1876165)) (lf 3424567)) (node (node (lf 10805813393) (lf 7600842277067709333544) (lf 10805813393) (lf 10805813393)) (node (lf 180325276237892) (lf 6789068426640514777096) (lf 180325276237892) (lf 180325276237892)) (node (lf 16040911055) (lf 6936777505910978658346) (lf 16040911055) (lf 16040911055)) (lf 3539313)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 95665565057068) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 747672308155727880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 97861903990832) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 981891932828155950) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 14228062292) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 6789167508031340363788) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 1062950674377605176) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 819734300642869264) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 860278798225293332) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1098959680723877908) (lf 794719) (lf 794719)) (lf 3293453)) (node (node (lf 103914654638229) (lf 16912449560) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107741) (lf 1098983324385181746) (lf 8389107741) (lf 8389107741)) (node (lf 131956832239784) (lf 882806686598234148) (lf 131956832239784) (lf 131956832239784)) (lf 3375433))) (node (node (node (lf 7158066364012550996100) (lf 10939105304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 983084) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 1062924286098276360) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135041812513980628) (lf 1062952873400696880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86321394720907) (lf 14228676692) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703087) (lf 16912449656) (lf 7583703087) (lf 7583703087)) (node (lf 1753300) (lf 6936804511016068513804) (lf 1753300) (lf 1753300)) (node (lf 9445872513900345000124) (lf 9003074060844199149628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 116558702747780) (lf 116557896908816) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655849) (lf 1098959680724262932) (lf 3825655849) (lf 3825655849)) (node (lf 942181) (lf 8117414150532183326740) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 221207) (lf 963856087935975452) (lf 221207) (lf 221207)) (node (lf 565315) (lf 990899676537126980) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 1062958370958917668) (lf 16846250187) (lf 16846250187)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 89620667007004) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1135026961187029036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361361107) (lf 8707745983091911983112) (lf 133605361361107) (lf 133605361361107)) (node (lf 1112522164304265398) (lf 134148203872304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892706443) (lf 1008923977362178134) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 120959097626716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 1062926485121794060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1098987168514834502) (lf 2056439) (lf 2056439))) (node (node (lf 10330428896601853558792) (lf 10469212184) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515688) (lf 129749620613156) (lf 1515688) (lf 1515688)) (node (lf 1990851) (lf 9003074038853966594068) (lf 1990851) (lf 1990851)) (lf 3375405)) (node (node (lf 8191210140627507527822) (lf 8043744272225569259548) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 630578717038575624) (lf 56630687883271) (lf 56630687883271)) (node (lf 138554371817700) (lf 882796791798988838) (lf 138554371817700) (lf 138554371817700)) (lf 3162467))) (node (node (node (lf 1677860873) (lf 548908) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964965) (lf 954858786567913518) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995510293) (lf 8707529812508821061644) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 1098976173398556722) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 819734300642705424) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825508373) (lf 1098953083654496264) (lf 3825508373) (lf 3825508373)) (node (lf 12839366271999406669852) (lf 747678907372978196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1056889)) (node (node (lf 33537050976269) (lf 8053424152) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 107764957872176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 107756703318052) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 303139) (lf 819747499211669544) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 8117233999950018412552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 7231970447087142141994) (lf 1974385) (lf 1974385)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 1008906378532012076) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 765686706665242632) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 882806686598234160) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 131955757547606) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650899) (lf 765688907835981836) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719085) (lf 9003002001051137835064) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946361877) (lf 954842291477250064) (lf 1946361877) (lf 1946361877)) (node (lf 135801968418967) (lf 860288693830090772) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 801722102901522452) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 103914386137229) (lf 981902372551442456) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 891817741928415288) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 1098979471933243428) (lf 1925227) (lf 1925227)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 107214866432024) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 113257751363628) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192721) (lf 6936804508817045258248) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554908639444) (lf 107757508788272) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 79174300680324) (lf 15033720928) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583703085) (lf 1135020364117508174) (lf 7583703085) (lf 7583703085)) (node (lf 51133398278219) (lf 8707691942095406694412) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 909834882237677636) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 131951059927056) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 105015306240036) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 8117450179329202356244) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 10551960966120767406094) (lf 1134992876326191132) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1630403) (lf 1098986069003329604) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 134148203872292) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 1008913529384468508) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 131949449314348) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092909203) (lf 990866690986868744) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 1098999263142838320) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 1008926176385433690) (lf 1187857) (lf 1187857)) (node (lf 3825623077) (lf 666607518017028104) (lf 3825623077) (lf 3825623077)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 1099008059235991632) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 819747494782369816) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446215706) (lf 860288695038050342) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852630117) (lf 91264834125860) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 270365) (lf 11274649640) (lf 270365) (lf 270365)) (node (lf 963883583311200390) (lf 7231754255613330292744) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 828755793683021866) (lf 7584210991) (lf 7584210991)) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 119857706909740) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350181) (lf 8043744288718243676218) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832804051) (lf 801717702841630732) (lf 14832804051) (lf 14832804051)) (node (lf 16846119099) (lf 7305757431078695960632) (lf 16846119099) (lf 16846119099))) (node (node (lf 87970662170760) (lf 79172890460176) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236837) (lf 76972189581324) (lf 7852236837) (lf 7852236837)) (node (lf 139103053766869) (lf 8707628896098669903892) (lf 139103053766869) (lf 139103053766869)) (lf 17249050865)) (node (node (lf 85835946946058649289785356) (lf 95665565057048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 12818448432) (lf 4094124061) (lf 4094124061)) (node (lf 2023655) (lf 115454224236580) (lf 2023655) (lf 2023655)) (lf 3408193)) (node (node (lf 1368227) (lf 8265069178910537269288) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 765686706262540296) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 9002857878166480322602) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 12482723884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998050958) (lf 9002776794681489833992) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 945857082320945200) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 1135014320695902262) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 131956025983066) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650839) (lf 846753699786522636) (lf 16577650839) (lf 16577650839)) (node (lf 141304224653501) (lf 8707746011679214305340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 83418980732527781374738436) (lf 79172890624016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 891794096455729172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 828743700665794580) (lf 1843297) (lf 1843297)) (lf 3375385)) (node (node (lf 6936696433977169445004) (lf 756690502258327580) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 1098979471933562936) (lf 1564859) (lf 1564859)) (node (lf 8255266859) (lf 103359462211620) (lf 8255266859) (lf 8255266859)) (lf 3211601))) (node (node (node (lf 2483200005) (lf 117658683621400) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 1080980466318344236) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 8707691939896383438856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 1098986069003108400) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 1335416) (lf 3154255887) (lf 3154255887)) (node (lf 91882494582086001678942224) (lf 9298239994716249522262) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733439179) (lf 8707709956493916209164) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 1098986069003206724) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 8043735258429244735504) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 107758515421220) (lf 3825541145) (lf 3825541145)) (node (lf 1876131) (lf 7748542319452104507412) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 1564833) (lf 113260167282716) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 120959097602128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314407980) (lf 828753594659766310) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 92369915838504) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 113261375242286) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 9003074032256896827400) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 9002839868166017318962) (lf 2056315) (lf 2056315))) (node (node (lf 44533509398541) (lf 123158389522528) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094058517) (lf 105012487651336) (lf 4094058517) (lf 4094058517)) (node (lf 68725718605909) (lf 828743699055018004) (lf 68725718605909) (lf 68725718605909)) (lf 9445859000902036996286)) (node (node (lf 12550643867) (lf 95660598984728) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 105014769352746) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 882798990016725028) (lf 7852564517) (lf 7852564517)) (lf 3309873)) (node (node (lf 6509830169) (lf 1080956277062205480) (lf 6509830169) (lf 6509830169)) (node (lf 5436399685) (lf 6124985639985762959368) (lf 5436399685) (lf 5436399685)) (node (lf 16175194319) (lf 93463857463338) (lf 16175194319) (lf 16175194319)) (lf 3408241))) (node (node (node (lf 92368171745412) (lf 10939727916) (lf 92368171745412) (lf 92368171745412)) (node (lf 59927477755949) (lf 123159127523406) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804037) (lf 891789696731217932) (lf 14832804037) (lf 14832804037)) (node (lf 68727329366077) (lf 9002857885863061717048) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570256915) (lf 6420223621556246741008) (lf 5570256915) (lf 5570256915)) (node (lf 11363716799950965997588) (lf 882782499154460684) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709890928797) (lf 846758097833033748) (lf 123709890928797) (lf 123709890928797)) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 12482723864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499757) (lf 134153237332016) (lf 499757) (lf 499757)) (node (lf 16040911015) (lf 828760191729549348) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 88255274378863047984037892) (lf 819750793317302316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 846751500763168776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541484) (lf 8707746001783609655338) (lf 140753663541484) (lf 140753663541484)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553314) (lf 963865983540641836) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535523139655) (lf 990866690986508296) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 828760191729549360) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 11678277678) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 119860995244116) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416725) (lf 747674507178983436) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672121417788) (lf 8707755016679445807160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 8855193839290336739344) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 1098955282677751820) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135028616763703452) (lf 945837291111579668) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293449)) (node (node (lf 121506572230797) (lf 15033171992) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 882803389875388466) (lf 8389107741) (lf 8389107741)) (node (lf 16175112361) (lf 990889780730806308) (lf 16175112361) (lf 16175112361)) (lf 3260741))) (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 14630469676) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 891787497708060680) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 891816085010481200) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997286160605194) (lf 13825761358) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941189365777) (lf 138553498501216) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034138836) (lf 1098955282677366796) (lf 15034138836) (lf 15034138836)) (node (lf 139104127525053) (lf 1062952873400860732) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 116558702747794) (lf 819734305072136208) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655849) (lf 990873288258060308) (lf 3825655849) (lf 3825655849)) (node (lf 15101304993) (lf 7453331363877431509012) (lf 15101304993) (lf 15101304993)) (lf 3473693)) (node (node (lf 8117414157133615890572) (lf 10469343260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1441222253529727008) (lf 107758515519556) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15906726059) (lf 1062957271447273508) (lf 15906726059) (lf 15906726059)) (lf 3227987))) (node (node (node (lf 13221568645) (lf 10939727896) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1080981565829988396) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 8707709954294892953608) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 115454224498736) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 1135020368882270286) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 105013293342740) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 9002893890470824935436) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 9003074065242245660740) (lf 2105591) (lf 2105591))) (node (node (lf 31337759285257) (lf 1008885489422041104) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416630952) (lf 115461539381284) (lf 12416630952) (lf 12416630952)) (node (lf 1990891) (lf 8117513229723985657876) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 1237135) (lf 131951865233436) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 1062964968028889170) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135039063399416036) (lf 828753596270444582) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 102265520603180) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 11677925422) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734814781461) (lf 7231790286609372577804) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 9002902918560800620594) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907429036952849072136) (lf 702640708586242064) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094107685) (lf 990866691188293640) (lf 4094107685) (lf 4094107685)) (node (lf 68725987057693) (lf 1062930883167944724) (lf 68725987057693) (lf 68725987057693)) (lf 1056893)) (node (node (lf 14698111115) (lf 119852807585816) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 105015306240048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 97859890708516) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 15100813469) (lf 8855220874082240544808) (lf 15100813469) (lf 15100813469)) (node (lf 180325276237832) (lf 6936642379230459625480) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040911023) (lf 6936804527508742930474) (lf 16040911023) (lf 16040911023)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 1135002771930857516) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 6789149491433807593480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 1062947375842476080) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 1008913530592428078) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842871013457934) (lf 138552693194836) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104422856248672278) (lf 6936741460621285212172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180253) (lf 1098979471933440056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161240211) (lf 837748699420786704) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 860280997248581652) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 6936777493816350752788) (lf 778331) (lf 778331)) (lf 3326221)) (node (node (lf 103914654638221) (lf 1135020364117164056) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 1098976173398679602) (lf 139100906021021) (lf 139100906021021)) (node (lf 15436906664) (lf 891813885987192868) (lf 15436906664) (lf 15436906664)) (lf 3162443))) (node (node (node (lf 1089541) (lf 107214061027352) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 16912449580) (lf 31338833174537) (lf 31338833174537)) (node (lf 7584096337) (lf 1098953083654111240) (lf 7584096337) (lf 7584096337)) (node (lf 138554908754148) (lf 1098981670956531760) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688721) (lf 8043735292514105196622) (lf 62125695688721) (lf 62125695688721)) (node (lf 1835222) (lf 7231952416195958210572) (lf 1835222) (lf 1835222)) (node (lf 9445872513899808129212) (lf 891820483728162884) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 105014500835364) (lf 3825655833) (lf 3825655833)) (node (lf 876647) (lf 8707709960891962720276) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 221199) (lf 1008892084880769052) (lf 221199) (lf 221199)) (node (lf 614467) (lf 1062957277017636932) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 1098987168514752548) (lf 16846250155) (lf 16846250155)) (lf 3490133))) (node (node (node (lf 882786900221427845) (lf 107212853051420) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 90068884532266470469812234) (lf 1080987063388209196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410819158163) (lf 891787498379329544) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440393785) (lf 990907372917112880) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222791) (lf 117660831383638) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 134153237332063) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 1098955282677628940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 9002956972751445442630) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598984) (lf 1008892084880637976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 134153237332004) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 91262686642212) (lf 1990819) (lf 1990819)) (lf 3391789)) (node (node (lf 1318945) (lf 783718697226567720) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 6272523563778688778248) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168868) (lf 8117450189224807006246) (lf 138554573168868) (lf 138554573168868)) (lf 3309923))) (node (node (node (lf 2751602697) (lf 1597484) (lf 2751602697) (lf 2751602697)) (node (lf 33538124898317) (lf 1080959576134516782) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045589) (lf 9002677717688710758412) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 9003001997752602951730) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 9663873040) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204069) (lf 1099000913752653832) (lf 7852204069) (lf 7852204069)) (node (lf 123709890978005) (lf 9002758786880050085908) (lf 123709890978005) (lf 123709890978005)) (lf 8657969249)) (node (node (lf 51129237020685) (lf 138546786959384) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 107758515421232) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 108856349163556) (lf 6912794663) (lf 6912794663)) (lf 3473723)) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 8707529810309797806088) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722499121) (lf 7305757423382114566186) (lf 62129722499121) (lf 62129722499121)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 89619861700624) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 1080963973643681836) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 6936741458422261956616) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 891813885987192880) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 1008906383028650038) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 14362280022) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 8707628891700623392780) (lf 14430134423) (lf 14430134423)) (node (lf 141304224719069) (lf 9003074058645175894072) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 46731190542357) (lf 963849490866208784) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 860290892853379092) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 8707664924895688933396) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 121506572181645) (lf 123153356161048) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198940) (lf 891813887665029176) (lf 138551150198940) (lf 138551150198940)) (node (lf 8255283307) (lf 882808885621522468) (lf 8255283307) (lf 8255283307)) (lf 3440975))) (node (node (node (lf 1409392645) (lf 1335320) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 1135020364117164076) (lf 31339370061833) (lf 31339370061833)) (node (lf 12396716473473078771728) (lf 7231952413996934955016) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 945863679390810160) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798154) (lf 15033983072) (lf 85771571798154) (lf 85771571798154)) (node (lf 3288670225) (lf 981901275053113428) (lf 3288670225) (lf 3288670225)) (node (lf 51133398212635) (lf 7305757406889440149516) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 8117477227315245695044) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 9664659472) (lf 5838675991) (lf 5838675991)) (node (lf 466969) (lf 105015708942372) (lf 466969) (lf 466969)) (node (lf 1925349) (lf 9002893894868871446548) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 945864779774967878) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 1062970465587003428) (lf 68727060930605) (lf 68727060930605)) (lf 3440987))) (node (node (node (lf 9597689991) (lf 1080953531236483100) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 1135039055815114796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929188018558074372242) (lf 1062924286098538504) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693419988264583224) (lf 1099008059235991600) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 26939175854089) (lf 119859854639194) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623061) (lf 1004384089891045384) (lf 3825623061) (lf 3825623061)) (node (lf 53332555817045) (lf 765693303332306964) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 9003002015344788996178) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 11274616856) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 882796792805621798) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 93461709930532) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 6509830173) (lf 927833887449907240) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 8117197971152999383048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 846770192460939306) (lf 7449731119) (lf 7449731119)) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 119859854393388) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 116562057658446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916741) (lf 828739301008506892) (lf 14295916741) (lf 14295916741)) (node (lf 2072701) (lf 846777890384609336) (lf 2072701) (lf 2072701))) (node (node (lf 87970662154376) (lf 702640709660016656) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852236821) (lf 105012756086796) (lf 7852236821) (lf 7852236821)) (node (lf 121510733455517) (lf 9002776801278559600660) (lf 121510733455517) (lf 121510733455517)) (lf 17249050849)) (node (node (lf 85837127537679366701088780) (lf 12214255640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 6375997488) (lf 8389107771) (lf 8389107771)) (node (lf 1892551) (lf 120952453464100) (lf 1892551) (lf 1892551)) (lf 3440961)) (node (node (lf 1400995) (lf 8855364989270316662824) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 74770012209160) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323012656) (lf 7453367404769078444074) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 963859940119330832) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1008908577555300396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 801715503818473480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 990893079265738800) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 12483584058) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 14630715482) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 882782497342357516) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224522429) (lf 891816085681651772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 117108525670547) (lf 1134986279256424464) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 909832138022010900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 8707691946493453205524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 92369446043676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 882810542942093372) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 990895278289027108) (lf 7181262891) (lf 7181262891)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 117660831105048) (lf 4630683653) (lf 4630683653)) (node (lf 12416524455) (lf 116556286296108) (lf 12416524455) (lf 12416524455)) (node (lf 102157552558725185994768402) (lf 9002839845076273135624) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 108857020432432) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 1597560) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1080987063925211232) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 9002857861673805905932) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 8117513256112264724548) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 8855391997673941401616) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 108858027065380) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 9002920916466635718676) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 1269911) (lf 116558702215196) (lf 1269911) (lf 1269911)) (node (lf 125358554259650) (lf 129749620613200) (lf 125358554259650) (lf 125358554259650)) (node (lf 13429788191944845590572) (lf 91264834207782) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 783718705078321192) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 116559910174766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 666609713080860684) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 846774591849726002) (lf 8389615707) (lf 8389615707))) (node (node (lf 44533509398537) (lf 1135030262339436640) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236851) (lf 860288693024784392) (lf 7852236851) (lf 7852236851)) (node (lf 51133398294557) (lf 846758097832935444) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 14698127515) (lf 100059182366744) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393259) (lf 860285396771553322) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 891806189405683748) (lf 6778560549) (lf 6778560549)) (lf 3391797)) (node (node (lf 270353) (lf 92367030157352) (lf 270353) (lf 270353)) (node (lf 4765294601) (lf 6272559592575707807752) (lf 4765294601) (lf 4765294601)) (node (lf 16175194287) (lf 990885382684278826) (lf 16175194287) (lf 16175194287)) (lf 3441009))) (node (node (node (lf 92368641532038) (lf 138549404860460) (lf 92368641532038) (lf 92368641532038)) (node (lf 59926672416781) (lf 131955220676686) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 76971182948364) (lf 16443482325) (lf 16443482325)) (node (lf 68727329235005) (lf 7305793459875714990136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 6715371526736136437776) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 891789698409218060) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 882786895388868628) (lf 139103322218653) (lf 139103322218653)) (lf 3285391)) (node (node (lf 86322065875085) (lf 13825064984) (lf 86322065875085) (lf 86322065875085)) (node (lf 499741) (lf 134148203995184) (lf 499741) (lf 499741)) (node (lf 16577781959) (lf 846774590507466788) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 1368103) (lf 837765192095219756) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 882780298319003656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 891806190077001770) (lf 1990771) (lf 1990771)) (lf 3441021))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1008901980485435436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806795) (lf 1062924286098178056) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577896691) (lf 846774590507466800) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885804043) (lf 13087653934) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 123159530176596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510330671253) (lf 6936723446222775697420) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067245805) (lf 909828285167910968) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013723795) (lf 756683910288834576) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 105013292859412) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232471708) (lf 990873288056373268) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3178765)) (node (node (lf 121508719730843) (lf 16107044888) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094009373) (lf 990896933328093234) (lf 4094009373) (lf 4094009373)) (node (lf 16108011748) (lf 1098976173398310948) (lf 16108011748) (lf 16108011748)) (lf 3293509))) (node (node (node (lf 1335443) (lf 89619862323216) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 15033172012) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 74772159791112) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664576213) (lf 103359462211632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887652997285959254020) (lf 13826023502) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719401) (lf 16107110512) (lf 3288719401) (lf 3288719401)) (node (lf 15034138836) (lf 6936777489418304241676) (lf 15034138836) (lf 15034138836)) (node (lf 9445872513900345131228) (lf 1098981670956695612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 116558232961156) (lf 7896044212248988041232) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825655833) (lf 1062954525352886292) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564941984) (lf 846758099175309332) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490077)) (node (node (lf 270359) (lf 927827290380140572) (lf 270359) (lf 270359)) (node (lf 1441222253529661472) (lf 945863686705791044) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16040943819) (lf 1098986069003108388) (lf 16040943819) (lf 16040943819)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 13087211544) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 1135024762163740716) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092925651) (lf 9002857859474782650376) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 120952453726256) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 116561319755860) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 107764958093380) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855771) (lf 8707754992490189996044) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 9002920943954426413126) (lf 2105583) (lf 2105583))) (node (node (lf 84626873552489231146975240) (lf 1080943083460100112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515702) (lf 115455096930340) (lf 1515702) (lf 1515702)) (node (lf 1925315) (lf 9002956945263654748180) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 1564823) (lf 10469965852) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1098993770618060882) (lf 1630279) (lf 1630279)) (node (lf 131957302051044) (lf 846767994779959334) (lf 131957302051044) (lf 131957302051044)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 107214866432044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 138550143057966) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 666609716033650700) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 9002920932959310135346) (lf 16980599003) (lf 16980599003))) (node (node (lf 79724190736521) (lf 756683904919994384) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107669) (lf 1062924286098661384) (lf 4094107669) (lf 4094107669)) (node (lf 68725718556701) (lf 1098959680723779604) (lf 68725718556701) (lf 68725718556701)) (lf 8658034801)) (node (node (lf 14698373275) (lf 123151745122328) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 105015708942384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 101158828245028) (lf 15906676933) (lf 15906676933)) (lf 3522871)) (node (node (lf 15100813457) (lf 9297942731852075089960) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7305577260705321746440) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 828755795293700138) (lf 16040714415) (lf 16040714415)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 89619861536784) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 12214255660) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 747672310303211528) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 1098976173398310960) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 1135014320159031342) (lf 11476770955) (lf 11476770955)) (node (lf 11142328842871013425166) (lf 119861129461846) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104422856248573974) (lf 7231889365801174908940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180221) (lf 8707809059874974351416) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161436819) (lf 9664036880) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 105013292957716) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 7231925398996240449556) (lf 778327) (lf 778327)) (lf 3375377)) (node (node (lf 121506840682637) (lf 981901273039798296) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685099164) (lf 882810542673657912) (lf 12685099164) (lf 12685099164)) (node (lf 16108011688) (lf 101160438923300) (lf 16108011688) (lf 16108011688)) (lf 3244363))) (node (node (node (lf 872488965) (lf 100066497314840) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 1008919572671741996) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510223377) (lf 6789203534629336137736) (lf 6510223377) (lf 6510223377)) (node (lf 138554908754132) (lf 891820483057057840) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 702640716170477700) (lf 14631067738) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288703017) (lf 9298122896727891165262) (lf 3288703017) (lf 3288703017)) (node (lf 1835220) (lf 7305739392490930634764) (lf 1835220) (lf 1835220)) (node (lf 9335178535360133824700) (lf 8707755023276515573828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1677910035) (lf 119856431841296) (lf 1677910035) (lf 1677910035)) (node (lf 8120639543) (lf 105014769303588) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 9002857866071852417044) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 188431) (lf 1080949679992438812) (lf 188431) (lf 188431)) (node (lf 680003) (lf 1062957271447494724) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 120952453726244) (lf 15772246187) (lf 15772246187)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 123153356161068) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 9002902895471056437256) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756623476) (lf 1098993765584617520) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892706439) (lf 1135024766928781398) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 630578720997998600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 9002956940865608237068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1098989367538090058) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345582600) (lf 92361929850904) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 134148203995172) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 828753594659684388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 2214830105) (lf 819747494782402600) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 630578717843881992) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 8707745999584586399782) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 2751668233) (lf 113260637044780) (lf 2751668233) (lf 2751668233)) (node (lf 59927477723179) (lf 138550948364346) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135043605) (lf 765688905285795852) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 9003074055346641010738) (lf 16846250203) (lf 16846250203))) (node (node (lf 79724123619464) (lf 963849490866044944) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852204053) (lf 860268902083624972) (lf 7852204053) (lf 7852204053)) (node (lf 139103322218715) (lf 765693303735009300) (lf 139103322218715) (lf 139103322218715)) (lf 1056881)) (node (node (lf 51131384569877) (lf 819750793317302296) (lf 51131384569877) (lf 51131384569877)) (node (lf 499771) (lf 108858027065392) (lf 499771) (lf 499771)) (node (lf 13208400242012120989734) (lf 111055640854564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3350935)) (node (node (lf 352291) (lf 131952670539816) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 9002677715489687502856) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242064) (lf 846770193803214890) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 837759150552727568) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 100063611633708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998051014) (lf 765686708812726280) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 909828284765110320) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 1008913531129298998) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650887) (lf 801717702841729036) (lf 16577650887) (lf 16577650887)) (node (lf 141304224719037) (lf 7305793462074738245692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5704458261) (lf 1008885487811002384) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 882810540257738772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 9002812830075578630164) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 121508719730837) (lf 131949449314328) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 105015709139000) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 891816085010481188) (lf 7315742795) (lf 7315742795)) (lf 3457359))) (node (node (node (lf 2483134469) (lf 1597464) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 981901273039798316) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1728595) (lf 828737103596027912) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 990899676335603760) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771370446980) (lf 16107462768) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583703081) (lf 981902374564741206) (lf 7583703081) (lf 7583703081)) (node (lf 67626072694859) (lf 7453331359479384997900) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 9002920942854914785348) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 138548129792016) (lf 5838921751) (lf 5838921751)) (node (lf 991289) (lf 105015977410596) (lf 991289) (lf 991289)) (node (lf 1990885) (lf 7748524305053594992660) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1319063) (lf 100066027552796) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 1062958370959122502) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 1098999263142838308) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 107212853674012) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 138546787581996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206032956583854226) (lf 1098953083654373384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693423836756623416) (lf 6936804531906789441586) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 26939175837705) (lf 1080987068958376032) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852204083) (lf 105012487553032) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057755) (lf 81367081975828) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 9003074072938827055186) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 954855485616750616) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648923) (lf 1098983323579875366) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693605) (lf 828755793682972708) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 2214797329) (lf 963862685005742120) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575395639430) (lf 8707493781512778776584) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 882798990016774186) (lf 16175194347) (lf 16175194347)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 123156241842220) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416805) (lf 117661569302606) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416787) (lf 846753699786424332) (lf 16443416787) (lf 16443416787)) (node (lf 68727732019261) (lf 8117414170323392626744) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 7852040213) (lf 860285394758287372) (lf 7852040213) (lf 7852040213)) (node (lf 139103053766813) (lf 801722100888240148) (lf 139103053766813) (lf 139103053766813)) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 981884780365135896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 115455096930352) (lf 8389107771) (lf 8389107771)) (node (lf 1892519) (lf 129749620228132) (lf 1892519) (lf 1892519)) (lf 3473729)) (node (node (lf 1466531) (lf 954855488033030184) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 801715503818375176) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194349) (lf 882798990822244394) (lf 16175194349) (lf 16175194349)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 981874338628845584) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 13825065004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 828737101985349640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 1062950674377408560) (lf 8389599349) (lf 8389599349))) (node (node (lf 24740957921293) (lf 13087752250) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 138553095848026) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 76971183046668) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527069) (lf 8707755018878469062716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117108525670533) (lf 95667175669776) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 105013293219860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 9002839851673342902292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3473689)) (node (node (lf 8117414157133615939732) (lf 783712100156801052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564847) (lf 882808887433527356) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 1062952873400696868) (lf 16040960235) (lf 16040960235)) (lf 3293521))) (node (node (node (lf 4630814725) (lf 119859854393368) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 1135023662652096556) (lf 11342766217) (lf 11342766217)) (node (lf 102158438002440724053245970) (lf 7231970428395444469768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 1062958370958917680) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 16913031292) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 1135039055815180400) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 7748515293456293724172) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 9002956971651933814852) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 8043744265628499492880) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 111063492804644) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 945837291111841812) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 1269903) (lf 117658213859356) (lf 1269903) (lf 1269903)) (node (lf 116561454579844) (lf 134153237332048) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788193594314358828) (lf 1098969576328527910) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 119858445107246) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045651) (lf 6272559594774731063308) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 8117414167024857743410) (lf 8389615675) (lf 8389615675))) (node (node (lf 82208726765350394861289480) (lf 1135030264486920288) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3422855189) (lf 882780300131205128) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605853) (lf 882786895388770324) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 12550627475) (lf 360472) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 860290894329774122) (lf 102816351084699) (lf 102816351084699)) (node (lf 1941733) (lf 909820588183601188) (lf 1941733) (lf 1941733)) (lf 3424565)) (node (node (lf 6509830161) (lf 1134999473395957800) (lf 6509830161) (lf 6509830161)) (node (lf 5436399625) (lf 666607514862911496) (lf 5436399625) (lf 5436399625)) (node (lf 16040943823) (lf 1062942977795948586) (lf 16040943823) (lf 16040943823)) (lf 3457393))) (node (node (node (lf 92368641532036) (lf 138551552344108) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538124849165) (lf 13825409102) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 990868890009763852) (lf 14832803989) (lf 14832803989)) (node (lf 68726792364093) (lf 882806687403638840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 945832893937762316) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053717661) (lf 891794094777827348) (lf 139103053717661) (lf 139103053717661)) (lf 3293443)) (node (node (lf 103914386186389) (lf 14227767320) (lf 103914386186389) (lf 103914386186389)) (node (lf 1024061) (lf 860288695843356722) (lf 1024061) (lf 1024061)) (node (lf 16577781927) (lf 882803388063301668) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 30239724216359) (lf 11677319212) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 891787497707962376) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 8707755008982864412714) (lf 8255348851) (lf 8255348851)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xefe1d883be877b0ec41de4401876a10021fdc3b507f50fe61da83f89e0307dc78044198a32106220bc519082d107628c841c86330e7418c431d873a0c7218fc39d063d0dae1cd836a86cb0e6c1b2436387360d8a10ec1f3043908660f98218843f07cc10f425b83ea096a163c1f7058d0b2e0fb82ca88b30edc22c421783e6085a1ebc3b307ad128628b84a0862f0e7418b431b873a0c6a167c1f7059d0b260fb82c8859b07dc166425d83ea09721ecc3b307b10f561d983d487a30ecc1e843d387660f4a1fec3b507f90ffe1da83fe88af0edc22b44d18a2a1342266c5150999132e28a84ca899f14542674eeb876a3baa293c5130a4d3ea60fa8fa89ebb07dc7ae4f39873a3ce27fac0491e2516fe0f985be9fe715843164ff181e6017410d4fef82923fb63e0871d8fda1c727f5c10502513fa6242862e9fcf14fc31647438fda1d0a3d9c7c70f651d8e3f687629fcb11fc0924fe38b82170c2a742978db60a5c0e54fe1819a03240154fdf8a161bc428e4fdd9a0e38a40b58ca09fb70e042718fc09fb30e7c0628f229faf05440bb4ebd88ce3af27eac55f0b193f4e37484e31f8e07543e481770e531df43944fc183c23f0225cc1550cc210e425c4fd18cd20d92290c50b0a410f0e02283c29f9f15dc2c64fcd8bb2175c2a74fcb8c9e3f263e087eb8fda1faa7e3c50b03aa138c28e4953867a0cfc19789529dab15dc2c44ec39a923b0c2328ed492f31b1436586a692b325e44ac4fc59c76342c2328e4e9f871bcc7b0857f0a9d3f0628586f10a3a3dac1d349eb876a16bc2a7436787360d9a3a4c76f0e9125e619d832d13d525664bc832b12b13efe2bf8fbd80b208722bfc57f0af61b6a7ddc27b050a31c222ac3b7020a11527dcc66906cd3d863798f609f6f0edc22a47058f761c127dac04300f53ece18e813d00f53ec61d9857507a93ac67588eb7080a3aea7d7c1f30aee08627d6c0bb051d0da61cd83689f570e6c33483689f5316bc04d825a9f4f1b7c30f8682853f0e7c14f4fa58bca17842a7424d83de020c1264fa39f46307c06c8c989f47036c06e8bd09f432a6c55484d715413e7e37086829f3b00e47cc4f9b83de02241264f998aaa0eea3c3c7bb0f0d3e5e2b286a10c593e563518f9388fa18ba38cc7890ede1c62782c5811e093e4608c81769f1f157c2bb8f748837144c063841a8fb71fe43fd87da9f1b03140784f8b8dca0e927c4c0d912613e1e0418f4c9f0b157c6d24f839ad617b46d14dbd83ce36f207ac089049503be07a81b901dd03b606380ec9d8b3e0c2ad85571d893e0e6d285531b4d3e0608784589eff0ecc02f80d107b13df61838f049ef705740ac83fa9ef3145c2e6802b02ae072a3a8c8030ea13dde3df87238ff61c8a7bac6650cc6153a7b9c9a509b228926dec0c501e502e66b88dbd044e309a05ac0b5002202e210dc1f304353dc604883fc9e0b07cc78241ad835a038a77ac51901a23bd27b7c09107fd3db6335844b09993dae3bc87c58f8e1f127b4c1e107513d9e0238f6581fe00aa7b1c39b0ce23d862eb86da9ebf14541cd86730db50f0602583c09ebb185c08782ca834b181c31841a3834606d40d24f5b8bba17ea7acc6690db53d5e37986a69eab07ec2dd8f538fa61cca7a8c7af10061c6a7a7c5390a6a0ffa7a6c02f01b2028a7a5c1970a093d262cb85b89e8f166413885b89e8b02bc0be818903953d0e02b8055001e3cf47a0c35b03953cfe3c187d38fce1f4a79ec18d01d202ba79dc16902453ce6324814106353cde2ac803d08de0eea79ac5f90bee1b6a799c6150ce60b32798c1350c763cbe0a68f2d8cae3cae39087c70fdd3ca624281249e4f176c2fd4f25837206dc14f86d106393c8e2ee829e9e4304cc31e83050cae1d8440187e88257199c26641258256004c0924bd79e4209dc13a8bd69e432f2c13e8c0680ff023c057407d80fe003c03e4f1d876a3c722dfc577047a0c34030821c8b7716fc29485ba9e3f165c2de4f1d8b5e026c1fe4f1b8ce20d9207fc10101fe072a77ac5e708351ac61cf85e7053d0a761cf829c8d5f1abc36186b09beb07dc77a47418a32106a381c7030e811e363f9878c8e8b1fcc3a247a78b32165c6fa46fd8dfa1e9a78cc3b109060efa78bc78f0fce1e9239ec7f50e793c562b085631b4d3c4e1d8856307810a661cf82989e230ec41e1473b8fe61cea787c3b107811c4e3f087128b9b04ec09f802a8b93173429a85c89e1b04f409c802a9e17199c0ae84cc9e1302ec15480e49e0f157c2fd4f0580ca0872781c76910061fda780c103059518ce0398075005518be31985370c5d3bfe19b8323066a25e277ecc9519120a0c6ef4c9584ee09d412f8c949df731c46bb82711aa93be66dc8d7904fa320a77bc28304ee329277ac1030c1a0b2a777c1b7037a0682775c15902ba0ffa0fdc1eb03f5395e0f9853f0586087a65eceeb1dde395a653cca718ee0b8465e4eef9dde36841698e609dd73bac17482d105ca361a774cee905d20b946bc4ef3916210e44564ef18d921b0c0ad83669ddf0b5c1768d7c9ddb35a41708e069caf395c775ceeb05ba0bcc6bd4eeb9b260b6472d4ee99ace0bcc7104e579b12395c1708e7a9dcb3b94773c42d084629ea772caa1085e24ca771c335066e211a770c05d00c2072a76fc04907893b76137827b0502355276dc1e10749) (q (ReplayFast.packedGroup 6 0x3642861c141094143060ed814ca17718ec329410d826642ea084c10d0212072a85fc445095936d613e8db4a17b004400c807aa1771ba481ec1db207942e60078019016d42de0ec837f0dca0cd41d250b58736056c0e550b389e2149a858c15b06d142be361866d0ce23c1c2a7506580d64192838c2590bbe41c2856c5e701a21072855c269166142a66b48c9b04d2375280cc371048e4062853c76b0ee5429604790638b4a09627e1c2590126023c078474f871a418a3a5c1e11f851ad61238371050e1d2c3a787510eee0a3435a83a6a147056c7dc47658c1a18c231fc15309ba3e422c7c58f0a6616420d6c1d10e2a1c9c0d64137826e18fc0d987650605428602080aea12b42540b082c6a13f159431650878bce421a84ec299038a0c7a84dc06b029942567ae9095059142662d6825a8d0b197434245f3855a17ca84bc2e11859425630a84cca127010c03b431782720c5a848c299049e3c32847cf0900ed42361608fe0a117040c1634f218a3a3c84341445988b21222844c3b7076a132a843c0d1053d421677a8fa91ec1420e26787ff837e1d020bcc1510cbe1ffc0bc47298e521a0a840c1bf099d41f6105829b05321b4483e507f84160a7c83ec1c506390c960ff83251b753d860688f60a0f71c343c4504583ca4112818c6e520620ea283cc0ff024d41561cd9054a0ef010c784802aa0eb06fc07950738e3a1dd41d450718b5e1d0228fc1e10a3d41be0818126a0db1c9c3bc50138dea404a0acc215058200aa0abc15702b218ca835c0ad1ef10d4e0a88352a0d3055c0ac802aa0cf057c0e5435386f20d4a832c1330299418e0ad8faaa0c3055c08e819e9fdb14847f6814ea0bf1c343ea505d820a11e4093505b848e375282cc6410db5415e2ea840aa0ab19b41b390538c221b6a828c5d50519413e01c80a6a09b016c03b504b8ce20da2824c15106e605e2823c3850dca0e9a1a9c65f06a5411637b8526a087169412b4c9384ea324a820c1e10de2148281fc7e50ee540f62908fed029940ee18e8efea07301241df47e38dde1f8a81bc299053e178412d50358e721e22819c3a520633e3c0a6502f9e1a0c72816c0bf081940ae33984d0a05331f4649825f193d409e15480bb2045409602380b0a0470e9c7fd80e2858b19b41625021818603ca162c15f058a0daa3f1d0030fc617ca3ffc6850e531ca43ff501f83ce407606380f2a0370a0c649501982aa19841a9501780b2086a0d6c1ad02f140562bb821aa027079427e8526a023176c0638f071e861072807c15d099d403603680e4a01716041eb50099ea616f2803c1670ce6133a802c11502ed400e0e98ffca0033f0c7ffc7790f8a14827fec6ef074d3fee38a87789ff3031414e4fc38de20e9a7bbcf7702f13efe0628f868a3f1bc41d38f6b0a3d3eee2b0858c9f6701047ccc091016d1f8e3bd87e29f1f1c843bc43e587920f9238bc71701c93e1e2ee829c9ec3179c14e4f4589460f5a147c5d5051d3d0e2ba858c9e7b158c1de4f258dfa1e12790c7e50f7d1d263bc87c51fbd1cb63a4872c9e13015402b81ca8b13157c2c447178e2e1f8a4acc5db0839254e2318cfc901b177414d480b821e185c1664809801e006c094480783e63f0a14bc39f052d20160238f44900700647a147fb873a3eca3fcc1f31f7d1fd61998f208973143425c46658cca3d821e2c3b507891fce1408fba8fdb254c4ac47e783e63e3a3f0c3ab1f3103d62ce80f48f8f09c47c347bb83763c923d6c0411e7909260f78248849707bc12543f1875a0fc23bec1dd1e11147e285851e841307b4104420583da0812103c1ed040d080e0f6820287db0eb41f643bb87560eea21fc3af087d10ee1d7843a88870ebc221443d875e10f2205c51108151dee3be877a8ecf1df43b347178efa1c5a0d9c7c703651e663e387ac8e4f1f1c393476f8f8e1e6238ac7c70e291c863e38720801b1dbc00647398ede1ce2386c76f0e191bfe3dd86fe8f3f1eec3cf470b8f761c2a3d4c7bb0f511f7e3f087de8f2f1f843cb47558fc21d523a7c7e10e9d15be3f6856e8ebf1fb43af47b18fda1ec23f2c7fb0ff11dae3fd876a8ebb1fec3ae474d8ff61d323e5c8030f951c0640187008f5f200c3d7479390061e4a3b4c8030ed11d8640187608faf1f5c3f247b98fae1ee23dbc7e70f6d1e763f3879c8f1f1f9c3c747598fce1d62384c7e70e111e6e3fa879a8a631fcc29846f98fe61be23d0c7f30f411b0640486c09003203436047d1900a1b023e7c80b0d811f3640386c08f972004360456f8fa215ba298c7cb0a611cb63e785308e571f3429841b38e5a06ca380c72b03650036380800c8dff1bfc00646fb8df6003237cc6f90019121e02584871e211236287848c891f143c247440d8a2210321f5c3ad07d50fbe1d683ee87d30eb41f44441875e110228ec50b0a393f7e0f08fde9fa30e6c7e843c387620f0a095c51502553ef60f98fbc9dbf0ec476f49eb83ea27aa7dcc39b1f713e162b18f849efb16047be4f698de23da27cdc59d1f353dee1da8f7a9f03185c7c04f6f876a3dba79bc3ab1e6d3cce0fb8f329ee30ed47b843c187620f027b6c5151ed93c8e1cf8f229fef01247874f1b87363c6a785c4f71e153c660258f1885370e7c14d42a1873e0a8220fc519083d09560fa825484b307d412c425783ea095a264c5150991) (ReplayFast.packedGroup 6 0x1c1c3c683ef096616e22dec02d008a3cf40258bef1812004416f8c3105e2311c8b680850b790e4e042872f0e6e1d1438580a702d205b462c86a52256306c2ce824d069a0e4a2c8c2df18622ba457681fb044216442fb85f920a630b45978223182112de042804500962fbc6048f3d0ac600b414182f1096e16f6053816d0b7311ec62c456b8aee15d46088053189d12de2cb8557050602140f58aeb075e1c1c386870b0f1a1f5439b8b4507de16e42de81fb096612dc2f586e10ba23e7c110858b0fee15ac3e586030e55449604285972249459e166834d06aa459a8b6c28304d2316c60d916b8b4a44ea8b3cb3f1835458e1aa8fa8814303e46018c01180a02140b684b308821eac3d2870d0f1e1edc05083eb085213aa7aac55b0b1a161c11085eb1ea92f9e1eb8be6a2c3164c2ce8bdd04b60d541708be0a2870d5418382c6a27b169489590d704b544ee1aa825aa2571a9488951178cce1322889c5a50b9543c62d285c697a719142a74b898b5e0ffa5c3c0d901512e0604280a296ff035c0514b5d86aa0b325a6c67909d12d26166834d06aa2cfc5ee4b45810a165c1f64b3f8b3209c41264b33860e0872398c73103f52cbe17582cb060e30f2594c64921852c9e01b803117a51cfe10382bb0eb21cfa590c021016d2c7679283ba8e7b088c0fd47318e7a1cc258ac3a5162309743294b0d8736445a583c7e90cad2c0e1cd90f08db303ec00386d917060b7c58b4af7804202ca577c39b071d1b6636c80fb000e2c0c57b82df15dd2c0e5838b0d162211ac2378b8716062e2a586c2df21fa0b4c5894b07a2162c1c586910b05be2d72583cb15160e2c4417b8b8a962b2c1c17082df16512c1e2ae803f07362c1c58883bb0f121ce458a826b07221a845934b07960e0b7c1cd90f117112bc607e8af0962b157401f839d03f60b4c110834516252c1e13582df0aba00fc1ce83bb0f121ce40fd82eb04420d145bf4b0387360664351839295e3181422046d981f6001c36c8b8105be2c5236cc0fb000e1b62538d10b16c129a62d185ca8db30b641788b1085a316642de425d8ef61fc2101c6eb075103ee003914316662bc407d8b0707360b448838b3681f70b545994007800e2bc4889839b073a0e7c163908b059200842a2860d04ba2cbc07d8391168a2ce458384650d9e0e6c36c86c9073e0e3c0cc8f0b169212243539129167e12cc5388a69048e28da07dcb4d160e0bd459b4007857a001c2ae855b2279001e8b19161000e2c0c8b09163000e0bdc5774007800e43f417b80fa83db00640594137804202c207dc39b073a0bac8b340d587763cfc2dc400787360e741649113164244ac8b28b290c02118c15e8b0f0a8a44ec58685370a7e2c4c562803f15ba07b4111828b04be07ec39787330e8a1cec3d0875901ea2c747b785870b1a12c42f58241088210ec15d8ad1000e03ec0ee80d5026e080a895c39b073a4414190912b165145a635285ca960745945815167a20a2e628b2c39b073a44128b1c39b073a422a4b7c32f067e25ba89dc39b073e44ea8b0c2bd07360e74845913d22bf0bdc58b515d850607ea8adc4b307dd45667a985b8a2ab455439751578e0e45563c683eca26715842408f10a2570bb417b8b12961717ec2c34add961644cc56e839d1dfd2b761ce839f1f5e08f45c7839d073e3ebc11e823f15ba44ac1ee8b928e5b16743968f9aa2a714f42e551518b3216e28a7c2a91399453629e85c4a2973cac0a451498b463dc28a3c5650d3e18aa7c9c69f1f2545162a2862ca28743f459a5141801e006c093513f85c22e0a89ec39b073a2ec48828b82a277023c12e51398106028a89bc5af01360972899c563226544d62ce83eca2672c2c1ce839f1e1e003c2bb821ea263101449448eb865e23aa897c47b0a4d44b636781c108ea11ec266512b873a0e7c2c08065043d44a62d18f6ea24f006405851258e5e1cdc399878d0e161f4c1f680a3085616e2891d06d02ed448604287370e16029a88fc491223b016c1eb511b811216741f751198ad20ef288bc6a503320e52886c04922194456305862aa2270e6c1ce9111821e185c167510f8ac643ca886c55f1e1d442e1cd839f21f544261968a16965b0e6c1cf904296172c2c596510783260e3a882c60d0591440e82f80a696a7020c0534b518042049a384c7090e652c2e5858b5105a643f45a951018ac218c287fc04316ad43f61ce8346a1f7023c12a44558922115287cc49121ef15d41eb50f58c0a03f421f4b57820a049a1e1c56909020f0a585c39b073a0b24845860d16160bdc5ab50f3808a3c3a878c6a1072143be1ce839f00b2085a2f9c5d30be543b61bf8f8aa1d7197c3e550e98ec21dc2873c6ef03ba0ae48115035a06a07ea229c53f07aa114a872c1f503e60a6a229c4530941414e30a9052a1c7346c74682f71b1d438637b90df83ce149a86ec6270c523e9286dc5d308620ab42fa5057817e415a86cc63b026a123a86bc1670ce61332790c6e31e4143560ed806b085e3fb2869c0c1018600aa7fdcffb075143460a8865f06a1433e323831ea19b1bc4865c1df085e1482246c1350c7612320bcc37902f11c963ef87249ecf023c0fa8f66a193023c05b4f7783aa054c26c8f770a390436199810c860b0ccc099863d0609431e8638c9904ee31d2863c28304fa359a862ccb304ea))) (q (q (ReplayFast.packedGroup 6 0x1ad615186b4a0471b34857415983ee0562312c1dd2045154e2a98624970f00bc5c3506583ae4192813c1dd204d1fe687787f8a06b15c481a4c4f83aa313a8aec03722b901161cd8044a2ff00e41dd517184e245c28b0c23f22c1084609e821098a319246284c0587023012593c03f164d43461bc90d088ab11e422a50b383ca42ca823c1d3208d3e761d58f9c81eb07bc07a4edb8de23b6a4acc0c712b13c2e28a8f0aa2fb06d40df80f0a2f709cc12f8dee90df21bc210887690b70a8c153885aa2f307dc0fa9177872245d61cc917382b60daa8b8c0830b32092a8b7c4bb07fd200e047805500b2200c81b8254a2db010c093516780b63ed28b0c5611f9d456e2b885730db5430e27a90c2a2a718f4181513d89e2411289dc08f01160a72861c44520f70574266433180de0cc486050518a8214e42c35049837a06dc0ce4453803604ec22950358b3e157c2a75025848201f2805c57907a93f2602f81ca9f3f3e7c498842514f53e7e217842112513e067c0842f085a24ca7c0c93108622a82108c21106393dde0f180c303953d666c18db305c6338a7aacf5505be0bdc7354f559a860b846894d119a220b8416f8d389a23344417b8e649e672b74113822315b53c5e82982cc8a33146406381ca98b707640a44c5188ee430a627c4d90a3920f641d883d0a9d23960e981dd03b223923dbc7b70f49311e2d7809b09ee0ffa60dcd411b5e0bdc7684c118bbe153a602c2b320053006047825a97ff1b1c36686a697ef079c0784bed83a641225f5c193011e40925f4c60d0c592f9e3d787e897c71ba47bb4be18d4a0e625eec38d0d552f6e0c9902497b327e421089f49693151429b85ca9667023c12c4b2f832e0492578c2cb06d52bb619a8ae982921d267c783a48c4b19e43124129804204a237dc5a504b50eb60f086f10e920ea207ec3ad15a203f437d4ad580b201ea568c4b315e11f5608182cc8f9b09c45a9907b0fc11eae3f587cc8df71bf437d47a99f92195a1f7c5970f4a1bf43c7878507de00043f047478a2e14641e9472d8a66454a243c567090d1cae2b383af88f60ef208dc60d059900d601a80f9075e119408d8f9c8e3300fc81a83ba8e1b0c7c1a346ff8096120c0934611817e414208dc7190235180e0d385208b7b0c1c1a145b9876e3e022cec5130a2e12b22c8c5a307f10f4e02d83d28ad7289c26b8a2489d718ec375833f07970ea4126c7750fd6195a100c59701ab155406a40a180ca402a022c6f31eb1003602480450096004c00884371e7a116c0068601040209345ec80f90a560bd45fd847b180a05b41e582cd0c2a028460083fd07fe12c42668441036a3bac3d287b7180603b447b842f09d50286022804b17b211ec300845b005a0f9c05043cb980a10dc1aa90d717e60ffc60084b30b3a110478b85b8849b003417b824c8727014c103424d801a0114025852b001a0114025824d05da2f8a126c011009601141008393079600342ad86011e7a116c0168013001e09340fd872f0f42110425883ff17d212cc2b5424d84421644599824c8b2314fc1658307049b09345ed43cb801a0804022804b005a004400780fd01f22f841e5872f0726156c1768be303f608845ef822317b615dc59943cb8022012c022820101f203f45f08393001a3cf4009874505e62f941e58bed169214fc2b18045009600b423d8beb0cf23d521e5c0f900960114006820105e62f943c6801101fa2f8456a8ad10ac6004c21b83cb0d4a1a6c5f5859117d20ff41ff90d7059a14fc82985db0b0d16468b085b88797158c2e5439384fe09a45f2913b17b908060068f3d008a012c01680130b260e4c10080fd01f22f845ec8be907961cbc3c685b90ad711ec5f543cb8ab6151417982ed059a0b2c5f28be306aa0c1c5ee8bdb04d207ec126c22317bd080679e800d072615142c9860108b60114025802d0026003c1d7856b17b22fa40f5855b010a0f2c397852b05e60bb416682cb17ca2f8c1a68355060e2f745ed8269049a07ec396874704021bfa1e5c53d0b260ebc3d085310df210fc24583cb17cd15ae79e800d05ee01141c985930c0230042c887a50f1e15ac2dcc08522b5164622d8045088212cc2b54393801e004c016804b008a158c22d83928ad711ec6024393872614ae29582e105c62f62295cbe105ee2fda1c9c5af0b46151429e8601075e0b34165834d07262f646038bf301f20bbc0f78083167e2fe43a383070f521bfc5f8843f00a6122c1eb8bfe872716bc2d1853d05ee156c5f68bdd05062cfc3a2872f03f608842c6400d8ac601140168c09001a316c141855707261cbc0fd82211f9e30441118c2c872701140258bef01f2302479e845b001a316c1788c470726314400980110e8a1e8416f8c310a560ffc25884410bfa459a295c5450b5e0b3460d834d167d0036022839318a230240258bef01f23cf422d85630026004421b85a307fe12c400687450f421104578852f0bfa30c41788c47227a45b460d824d069a0b32006cf3d002201141c98c510b460ffc2588c0903d6012c5f780f915d22bb422d8563005a005400983b1075e10dc39782df05e230c4623916d1e6644f42c88c1b0a56020c22087ab001a15ac2a78611096f3cd42c3439380220114604804b17de0b7c61882f1188e45b425b8c5b010a3cf42b1802d00260e4c2c885290b7a) (ReplayFast.packedGroup 6 0x3a42b0823f100624848ee89251dfd36b6052908f042936361328d569af7057c3194bd983320e62492c5390a6a46d483e48038a7214d436b86d51b22364c1328d571802200c1aa8f671af60b8c66d48eb8dd636b2193c327067223aa193c925064e23ca536d0c71b212416482890113d3109c4814215a3e204e410a82430ac614d490089e923460c8a4f4c293240e0f84909492185660a8c19b8a6c86470acc4904215827247c419186d10ac627942f38533042a3e144f285e71efe46ec6d18bd90bda4832191c56321de36341598bf1064627a26c6cd8b17f20f846c74bd99b1a368c2f68bd917e308d41148bf0a1df14d487792011e0a484c1ed921e9903480c64051f1a3e248428dacf41180140ce8da80f09b5b07648194d818546298a670cdad19c20b8c6c05213a426369290fcd5d04ca36aa8f9c08d23e5487604880b2a11f464c02091f323261b5c36a80410f5a423a90dc0570941486662884ac9eff0acc7bf52178082471290acdb104fa31f2908c139019a48448d1c5630a6a03bc599920723fe468c1f0921384ca356a908c0a5019a163c11e85350da21c3407751f99f62003c8fc49e585662792905c16706d5470690591c10271279615782a313c9483e032821aa41b14d48dd9201055e2f62905c2b3027103368fe813880ff179c03f80cca41318f479690649903358c1318c80a3a703248e95207980e48161328bf2a40709f41328c6e981314ac60452019b6247fc13e8293166631f2874c6eb03b243a28ffcdb104ca35828fec2b323d30ac44994da983b2475a6d1cc031b52368a03fcfb1001e01fa8eec1bf23ba0a62848c06309320f5a846c35705993d067a081c521213d0636b86d50da2072c846831e87b3076c1ec492185620a8c49043d98c7a04cc3748f40819b03341ec4f7f85620abc4824f418a421f0438e87630fd63d021ecc5e70dae1b541ec8f7f003247a27a0d15302920b8c32940cd8bce1b5c36a8499201600640668f40a3f302dc07751f788ae128209cc1391451479636f861f0ca546b60ec8421231d3e0e37481db0a4104e60528f8323f214dc36891ad047e47948fb91fb20fa0c7418c835502720b328fccf83235a090c8fc91e4a3f70cdc1918a169b1b362c6c68bf8a3f33bfc10591f7a3ce0ce48ef51f586aa30028f9c183015d04de0238136a3e309042c751ab826640f27c2cf852356301a8f7cf3f0fc147a60318f41a06e3d0414c51a7801e47127c1c0a51f06163c120823d234e17b4190836d0a6a14cc36880ef2376354c3868b330bd23584063828b01e6281c0e6918ea347468c7c251c5811a060c05b4f839f0609048d84f83a30e179c8d885610ac608f457891e9238a47342f68af1230e179c2998c031f0636cc03583d10c42128c48951c58bda461c2f386d70d9a1b543638f831b663ec4310861f0032033403191c5132e40dc14c86a709fe0d6c8f6c1e9039547a657885610a663e1460391e91b720f743108dab238a47ae25183d0a32700448c951e99dca36c24b1c0d7121d0f96034832f12c2257418e812d0282258c31d83e4a3cf0aac4ad4f8398063e0c6d4c3dd1b510f961e483e5091e1ebc3c551e59b2217b46c751e3855627fa874c30521d20e926c6c3dd1b194786155832d1416082c50b51df8556282a10acfb107a2126410a831ca377079c29a85331b7a46ea8eec35b012e40da8edc35b04b5476637487a8a3af09341d251d583b2463a8e9c08f053101fe0dc818d00fe0a628e8cfef0a41473e1e4848ea39b0ae447451cb85560adc4e651c9829206ac0b951c783c2463a8e2c2b9122546f627f80b4a37703cc8dac0c70bd11c36062919f01e630041aa81b70e1946a67ef8f6b1db5463e3788fff1db52bc615c891a852f1b34363918704160a4c14b86a7033202bc1c78021011a2bc214bc2930d9a1b5436386d107220e640ad818d231e0a5a51fcccb01ae315251eca3f0c3e28f209bc193026e04828c7d18f06d5461e15582b9121146060cc80b4932f0ae448e40a5a35202948c0827b1b12265c13d91b4a3031b1c8d480a50d9a461c8dd83a10ac21aa48c08d92a3771b1c36685610d5229548ce8a52a30f1b1c05286cd236a1584354918714591ea63d48520948f18ec31e8a4714320504105831ca30f158433d83a11b2502962b080a49353045c4d44a1b86de286a78ac2b9121d029636686c70d5246ec13d9187014a295433d8f15048230241f08db2814b46ec8de867b014902a631e8656814b09ec36686c70d5228b2000c0a9000202928dec5ed1b65461e13d918704f646b28ddc5631b2a46f48dd91c38566470615789eea37f016c7d851bd8ac636548d791bb848246e65fd91b787c2366a8dac5ed1b3546ce2148a30a3630ae415b88f8a35f28a48d6c2b713a546a66cf8561235236441748db8a3570f746d551a98b1e469e2b18da5234b09048d1cc0723430f846d8519f818a0a624cbc337066a265a8cec61f066e39ea8cdc33512d54666062919783c603ca8cac08f016503f604280fca327006403b5191945a0ddc50d518f820e0b2a8c6c3692162058c05b518b808202ca8c4c05b07a9461e1bf8a54a30b461413d82791901461663b827d1b3d43be29a853321dd460e3e587e90ca5460633d8a54a1df0a4c10d801904b142be04b825883e30a4c12b40fd83e203f27f6c1db1fd9)) (q (ReplayFast.packedGroup 6 0x57c0e58107042a0d9a2b7c243052615ba2f7c53b014a07ac13a825f04ee15842f78921196517be29a8b331bd20bb4701459b8a6a15bc59980ee8adf30643288e008a6303fc0a143f18e1a3a921f2c63d0666195a1d5c1d902260df43a4814a83d707ac51442998216072a14bc0c7053107ae29d852b03d6090414b43938c7a04cc7974299811a024428c909108310a5e2b185610a76002c29581eb00e6088405285510a660a5c14c85ed1d023a5401f83db03f63a1439b83d709221e1c747846307750a6629d852b03d60a5c1d58a2b055614ec29581eb047e158c11080a50aa214cc14c85e723120e4a1f1c67f0cf63a4a14cc6ef055614ec00581e70ac614ac03a807300d2088405285390a6a154429986d70bd2479c20180c703b224947458e7f1e622ccc502829901223de405b429785560a5c21183e3067e282c2f38a3287c7479c2f38960875708fc2b080690d9a1b1c2e786d105561bbc1d58a4f12ce281c0ec833f0bce28bc21183e311d605341b6871f0e421aa43ef87ef14a217bc33d865887c704b4099831d14250eae37782ab047e01a4368842d052e0eac4b5903d025a04cc18e8a168757078421686ef0d9a1b1c2e786d10f5214848c787c10f860db43f587df0d5219642f7867b148e283214bd19b047e1b4419f91e70bce0f920f5c1eb1451092e85f84ae840f0df48d441eb8a76002c069852b014a14d42a8853301de46ec31b82070ac2158c14b85e9166618e48ef86e7048607f42b18561044207ac2a885cf006207ec397824b177a3ae47458ed31c0217bc1d583dd0c9a1f743ec856f0f96166c2ff853084971544110803103f61cbc3c6874523be1b9c20185630ac2173c12583c7081e1b045d28e7f1d763acc6fb87a70c9a02247cd83e307e21e2c33087ca8d8308848ef829905560cfc4ad42999d0e0a646f3424b8486305c2cc82ab04950a5e121863701a60a242f3820d052e402c31c824b0b3201fa31ccc5705da30da125c221006207ec39787370e8a1c14125800500e218e433bcdcf1cfd18e619f91e08c6f108c2168a2f0bce0aac50342998b2e022431c4207847a0c8411085350a661b348dd82070bd22ccc06380f3036a078c1558637140d081e8dd85630aa20a242f391d3233219dc8fc8207189a3124607803f0e620a62103c03103f61cbc39b873b0f0e081c257845b0fc119de62a8eb907ba47e47644639807e45540fd4637933e07848c7836d06e60da44fe4303829a3cac329400b8016179c19185e701eb03d448c805585522822005c0a500aa002c13b82750a66158c6618ccb07c22f5c8c483db198d08160a0831c80170294295805501ea294c2b18561123228c421285350a6617a414482210aa2002c120823f2312081431b915d0e5e1cec181833f12d118de19b8cb0840b3b4c1768e8a80170294295805501ea24642128289044207ac2a885cf147e2c9c0fd872f0e6e1ccc3c387d30dd6002c14b8243040a035c62b8c490fc216de31185ba8017166400585b6881711fc59742498dce1fd207ac2b31e29021e00d807680171d1428880f50496092400580870cbe102c3cb86c10c6e18e4298465187c227ba14bc5e7052608348058c1681c31b34363838d0d59015602a91e90566015203fceb907ba3b2202ac52b00fe194448c82a91412015411d85e71462246405e842503ba01a404e80e10e261f0c36a8297219a2932328c07f0a56461c1208054872739fc181803f0e610c0e6e28e83053315b41c94055808214dc36686d1211e01dc8c9801b00aa083410890a1206e056c1658366852f010403b919300aa015c850903703ca42d203fc52b00fe24641548a09052e090c0fe820b14a6285437587f512d10a5e48c809d040b179c51889690642109405e81dd0b9e01ac07087110e1e1c4c38e87930f8610341e48a450296433452684a3022e28ea03fd1870bce371c295853700fe090c2b0820b15e2372c31e91fb21c60814023829680ff14ac0528dfd00fd081637386cd0d8e173c35489970c3e3a9c5e08ed30ca219dc3d5407f8a6a2bc42b082990ac6461c2f38dc70512088429c85510a661b5c36a834705fa33ac181813700fe47747aa830903960a5460b8805069a3d0401681fb0e5e1d1439d82490a5a0812402c38f072206645ff4303a30e179c6e386cd0d8e1aa44cb861f06fe3a9a14cc6e70642461c2f38dc70dae1b3436a81cd036a06dc0dc82991802023c4028ead1b960c0c8e64ead8d9a1b1c368831f06aa1aa44cb861f1a860bc475343038c7a04cc32b87e90fe21d843bd8303057a0e941b683669bfb461c6e8c20b068d371e2188423122133ae6e882f305ee371c09b8cea9b9f0f747414c179bee37f41ee8c169b970ae44854dad8216423268ac1d3070a3e2a4edc9e52396276a625c0370e1244e2000c03700021c2638481fa93df158c6fd452ba35e02940fc91af056627ba0a3c113028d053e2958bef05be30c20a5c14f034e052a536c1ab02ed085610a82f705be380c8fa8e6e842b352c67982e118020d5468a4207842a17b46258dcf040e3aba10acead1b963124103c0510ada081a09ccf7f2362276c15a8918819b483c03285e72015029609c8215014a47c48e080cd047e29b43688925036e40ea492c5350a663e348194803895e12b423984a0814b470410a91f1027202940208dad01ce) (ReplayFast.packedGroup 6 0x17642eb8c1700161b3419b8399024a1c7c3178a3d1a5e347c8c883471d020dfc38847d983b20df457483a503561de43938f908ec704540ec838509ce3e2c31cc7750ef21c743938a6c8ad7128c5224323826618f43d4405592be28ac51383230ad6015419b848d182e2c448e385d703c6286c7e1874e891b338451443238dd2076c2b5805519c2002c36686c7066e1234403863910de0db419181330fb2189c35584d30a3a1f0438e876310c7052416d91528fb31f64431486f96222822431c8631f9a04cc574884a8c73338437488070bb6076c36686c70e3e18e41b68323026618f40a487a90e3a186c3e086ab09a61472403c9af1b9e2852246c3370ad6338460b800b145212bc24687c38ca20db42eb86cd1d021f0c3ecc37d109912362ed86cd0d8e28248d484d3091a0e3c355862710de21b47e6448d9db61dd43d891a9091a21b43e1c6d70d9a1b543688fcd100e07d40fb87d8891b1b3436886270586186421b844b088e123452084d9135519461be836f134518e638f81db1db61dd43bc871d0e4e05240a581ab00d203bc04e8173235a269a2b5c05501a6338460b8639149a276c2eb87c314a242dc3b987e50eea1fac1bf8651067e1bac36684af0a4242ec35c8a431f4e430c2b547c38d9a1bac19f81d914a226b41c283a50ee61f943b887690ef21c9c3ba875f0732194408982f905f60af43e18e0314391f0e1c2865f02a20d4c34081730aae312a31cc33700aa18e453584af19c20d1c51485db0f8628644b483d88f873384514800b0d9a3a141c891912352134c26b87c31b9607dc2a6862d19793a166708a290bae078c60b800b0d9a056c74291a909a6135c7e190b122f21f0c6e5c6cd1b963f32742c36d1f860da26e5d1a91b96134c62a4dcf82662ba26e5c56b235129ae5168ce100aa18e451485db182e002c53591911b9529ae2eb81e30d9a056c6e7836d22f246a426984d71f861f0c1b582c31f9928d618d8319027a086a31ccce10c72176c53589b3146a0df40f54a6b8bb618dc1bf8a6b14113a061618e0386ca42bc1b34dcb92d22822604c16304b12e960e280f29623176c4b4486390c621847e64875838a03c23fac6cd0da20b0c3eccdcb063d1f0e1db83b5099221d2388c87d10fe153a02ac055121d148619f90b70c3e2c4202acc17174a1f643e18ce100aa176c3fa84290e22302415485208e230cdc60b87110fb31f64474452183b614843e0871d20ca27ea388cc170f86338402a85db0fea10a43888df71c060db45044e03982e338402a85db0fea10a40058dcf0552471c6fec36f13f9373e2eb86cd02b642c41b381f504b20b0c6e74711982e338402a85db0dd20df43884df78552267a6e7c0251f991c463cb871087171b7c0ea838a9b9706f41b54dc7808e0482688c1f303ee0c62523c5a916650e2e1c58a4694db29b40a44a4789ca187c523851c99d743ac32f83790fee1a0a670cc1723c532ce2b88586992b0aac4cf4c8b8b3e171a608c5e3182105360eb814c989305046248b2899030cd45744c55889641ea626cf2b18b51ace50789a5026618f40e78c4c8b371acc2cd4ae983b22ba2626c1170c421ea2624c617063d30661be83a4982f002c2f285dd0b0d2ba6089837d15d1302619f910897af07dc1db86170a9d1eee10587ba960f010403d47af83b604547f78fc68d6718ec3d78b068cb307d40f9919e8cab19643598654978313240b283fc977b18ec32b4ba592360aa450547c38f86245a4cbc99723fd28f63108a3c965f13845164a6b8842269a523c7c10f7e1fac3f286530d723e9a3cbc797121d279e049825893c3278415182af13cd278650682a713bd265e13b8a46866304cc198400b8016265c2ee85850546278252ac61f0c4629aa523ce0104be36c251fc00f0032078c05b4a3187060cfc7c549e1855e278250bc2a312e1282619f91d4940b299452d838314030cfc8d64951855e0a8c4a84961895a258425749ef8ef642da4edc2a7140d25a64b48a26932f002c2c28996935311d425049a1870a26b24cbc00b0bba274c15389fe92d3108450f4961888a2ca2492d0171fe1248612f8c189223325464049098546247a47dc4f7201d201615489fe8feb0aa4500414d80d605323ecc2a912b51f0e1548a068f57044c3d4d14b0ca5148637485208f4f109450f47978852287a3c5c78b0f2e0abc15389088f2f1e2c47c82a311f51e2e15a82b1229d1d260a0831e8e63474c81b471f822626a2388c1db0a421efc391811323a23fb40d580d702e5109e219842712211c3e7aa8f58829f053c604470d8e1a31d412f8c8a8e1b09d41318d568d83098c63c46518c3e2942326c1e30a31053609a859b1ea2053231cca55135e18de2728385235102a619780a88bff1b1c293459b826a166a2f7c13322a5166e1e4863b091d15be6888ce08a5713bc267432386fa268207ac32301e90fc64ed89e523960a9c504400b8abe002a10ac95b055625a20f5c421238d029601f83ba801715bc29d80a50a56002c0f5827304ee085412080ef047a14d42b186d10e1a0fc462283e11d3501fe03f8c548adf085429d852b048214ec00580a503d6097c13b859a842b14ec00580a503d609d412f82770a5617bc2b0821519660bb466942158ade08fc8cf856100e6031429d85390a6a1b5c36686d501d2474c6008f670c66)))) (q (q (q (ReplayFast.packedGroup 6 0x428a77dc05b243515ee0208efa819b15ec0664ff18ff60c7402088749dfb17dc7f84efba02602da4c8c33b067a26424f8c9f1067a0cec4c44e018026006c03d4db19df6402477e82691945332e80d8e01199609a46d8509da13a0a0c1388d5aa13b323c1358c78a11f08e481dc7430ee93b9e2d383f8941340ec7738a08a11b005400e807aa0eb016c805503d8abe171a81dcee715413f167c783a29c5f016471e4cbf88ce32fa4a9ce2f12a63f1281bd0371a1611a467e503788da11ac71d4e01a0363802819c57b0431406e819826b203540ce63e82711ac118e608a8638a02f253c19f89dca0133bec1358efc821b273c4ec894f021a2772802c469077513ae0ec84ea8113022489a49f192aa0ce44f84c0b8466302a71ec57b043538be7e2846708de38d2590c0131641278e15189e2982730ac5fa826b182530966128e331c5e308a612ce3d1c5e0f6c6124e3d9c7a309a717c3df07c238ba800cdbb183e089c6b34fff9c9209ac6ed4ff18ae216227f7cb2909593fb63de89b501e6146450b4fd3916610b445b4a638bbe3dbc5314fc789f2149a14cc1f705313f0e14190089c07185c7014f9b8aaa3b1271ec3dd1c793e2e7098e1507ba307a7c2d21504ee332c13a92149bbf35c41418c9e9bab377c6ea4edd9bae09ac6b54dd99ada09ac6ec4ddf9dba377c1338d769bab3754715826b1ad13dfe19f89849eb3271421189ba935312bc4d484ac86470ccc191476d9512138c4e24755a032091c3b687550c210976375825d07513d560ec833f19e53d4600a8023016d3d066a284631a653b6e37783a89da71284256495392a63412764cfff1ed120be19f832f105d3aee0f086f12001312e1348c4a98133f446048fb8929b07840ec81d312993ace257844909591b562b686d486a33acc87641aba2a606ac1a84eb98c3a1384790425d84ba1952759c25d23c93abe65880d7186d014e02982089d5b139c8024e9389f21aaa0bdc11302f53a3e1788d4293df187c32a89ef0fe13a163f491e485330a640154e818206371a72ec18d03d1380e08784569bef13bc353440d88421ba420648f3866a0cdc4794dcf870a372e31e832f14bd36a602080769af713ec8224d53836a149a679c63b14bd33960e781132391338600791268f7f1efc2554c55916a1084453473f821e2ca236ac0530e7d0a6636b86d5020e0a620b1c1631af5313e0f38c19818e03c260bc12d063908ee18d823b063d303e0fb810b0c652f062568141068d2e9637583a4962339ac16c8db295d3366c72e82e11d4d29b61558a6494d718341654a63818e106252fc6eb23ad29767bb812094b71bac6d44a55885a0aac5304a458ac232ca521c57907a12906061813d00cd28f619b833513111d763ae87728f7b06dc5d2448d826a2ba20bdc37d091a41b40bd47958abe32ca3c9c62917fd180e1bf919c881b18ec1e4840d0f2a1e4c3d887bd0c06473a518c08d0116072a481c9030842240250bc05f07a924864908c06940b16a412c4a01812e072a4edc63b19d505d660b805502ea285a4dac1b520e9222e2d38f70858b00a401382c51f991f268bd8d9b04c235820bac0550546276c60b817514c51efe27d90e082eb305c53287c91116305c0ba8a01136a1efc5304a018bb601541bd8a0114b51efe27e90e082eb01540ba87bf14c2247e27c90e08f7f1bac19f838114c243842698639022a29720bac6eb067e073c02a8381074a1de43e2800b0d9a05d48d48c4f09a61efa3e4cc170f92299243ac1b710e91f2660b8a670f92222c60b8055123e076419f8a310eea1fac5028a6121c213ec4da4a05982e295432a491f8bb6305c50280548f93222c60b87c914c2299c48f90e08d670cfc359491f8dbe134c19f87108ec70cfc3b147c9982e299c37481cf00aa139428e87c90ef628c2445c0550562222c60b891e91170a8c02a47bf94ba28f444587be90df21bc66a488b876e0ed4264888a947b176c2eb86cd14be3db42258bc090df099467247bf910a3f323d7c5a904ad05d60ed84e310de04547e387af04f21efc0d5872302e928de1c0811509ba18e2475c06911d528760058c8a943718ec09a8a19a296195a504c42114f923ae09a88ea93b70acc02a49ab8c4e12ba4d3c2651ab1268e13a8caa92c7431c862491584ee097c679486f8f5e06ac43748f589ea3152437c1151fa50f6619983d8900f134c244480583ea07cc0fb909c8c7f0df431f47d997ae12822f4cc0f0462354a2b7c5710b15053e387814f07be15ba246c1d31831081e0f9824282970cdc103405592be28ac02a814b091a1b1c27d81e50a4d123619b8055029612342f485d721c213f40f28c171f861b3451e86550fe21dec0ec86eb074a0db485891908f870a2c4ff45e9982e15ae402890e82e714fc2a285e8829701540a583370ad6176c0b990e109a6128c3e189a713561bac2cd47c38dd61c46089837d0c7105ce60b81730dd6128c57483ab026a01ac48a456b99c226bc375856a8d6718ec0ec824d8dd60e141268f8a8ad72ba409a856a8c73073c31c83a482e737dc47a414b934a0cdc0a58a210dd61aca0a5c3370e2201542468c170016052c0e7871f21c2134c27781730dd61f620b9ca370dd61f0c0a991230749052e0e7871f091a305c00586eb0f860e943ba87790e3a1c9c0a4814b0356258c0b94711891a) (ReplayFast.packedGroup 6 0x2a0430e8a7e8b4f14342858a990b4e168c29e802d0a462c2a3c0c50d0a162a6239ccc11082e107404880cf005518062d085a3099113a62d1854e88ab171c2e585db0de6199c221c6db087719045e943e98a7a171a006cf0f1fee43cc1de8acf001a0fa2016c56300590fa623a8ae2877f064c74040f78a1a142c27b9013153100b601682fe814f14342878601087500b62af802d175e2cec0538ba107be2b7c07b872f0e6e1ccc3c6879f0fa60fa45d183bf15f61ce422184310b7619ec33c8b9f175606647d944438a22142c22143bf8a22142c1df84438aa210d21dfc0db16d903de2af8baf16762b1c29b850901ee2bec17b90a116320bcc170822100860efc5cf8b851c0201f402b8dad14b903de2af8baf16762b1c29d85390a6e142402082f716320fbc5d580f7175211e40828feb1f6e06240be8495146241da07bc50d0a1e180422f80f70f6e10ea1f7c1951fc903de286850b0cf2117c27440a7805a2cec1f7802d08aa2ea42af8baf1676029c56f844301ee2bea221c0310c02143428780d905061e0439787370f421c2c221800901451e0685082ed05c208841138b91170a3df45aa40f785e62e7c0c98dc702060b845c240a78c02157c5d78b3b158e14ec29c850d0a12143c8df805b0086029c57d8789005603dc22187a50f1e0fa45d184110f0203fa3c4c05b158e14cc28490910f11029e02186010a1a143c1418037077e1cbc39b87a10e1610ec221845b001203dc79d80a688ab00b422a8b3a877f010c1df90a08f1328c43c0c0e91b511ce613b8b6c8aa317b45b644558a6e11541f7c2f7163100b61f083db15ce14dc299850d0a1600b456c8ae1007e0fbc571845509222b4c1eb846f1e6e006c3c28fb70f7211cc5a68ae487df14342878550805b1434287802d167a00fc1f78bb50aa3118c3008acd0fc10fbe17b8b1b08f243fa016c53b0a7214cc28491bf223a424402d8491005a2b245a383ef08b611a42378bc31646010c03b84af018e14946278a311ec90fbe01f8533223a124402d87e10f121e0439c879b07de2bfc85082f704423ed459143ef808201dc288850b01a610d42f68b76805b016c29d85390aa21434284850f08c6180421d86fd07de1e141dd8f371f3a00b401f8b0915e603ec5a08091082201dc01580e901fd2b9e2af85510a6614342878bb716962b9c88e803f09222f14231860107762b36792843a887b022c048874087d31444286859707d10efe110807a85ff0bfc595843d176600f41f083db15d62ee42ba911d09222f2423283bf0dfa1e141dd855d169d10f617f8b2b221e2bac1ef8bb90ac615d4787800f00920f5c582849101b22f2421e83bf1103116c79e443d8ac6144428587a30f3610d42f58586877f143428780f908790bfe17f8bb311020efa52ac33f0f51220617f848317650bfe17f918715d50bfe5be82ff160a036c5a78275008600fc2ae85110a160f6c5dc916700b646fc110823f00ee313c06381fb0d621cdc3cf8a5508690bfe5be8043159a14241ed8bb922ce0ecc02d91bf0aea424488e823f048201dc063820516b21ac45cd80e9052e3d9c07f81cb16c618cc607828b11020bfc5c6518787c23c645d9473d8aba1cf23d7c7af226e1d02889c6f71f7e461c7ad8f071b7a44ec2bd91129713026c5c451e78bba17ec2ba8f031ec23bd42d2809b07fe145c2ee839f1e0e27ac82991bb239619043358618a133019484c51e1a3c22a1c217842d1256256454451e1a3be2a24218892b21be031c363841ca3bf1bdc2ed8527037210728ebc00b1e0d2bde0098af69dc3005401180b29a1f3b8410f4cdf99be0bdc1708d0ea13316041ea4d7f86ba426266fccdf05c635fa8eac5dd1e4647068e0829aa3a314f429a858ca39b414c16451cb8c26183c36d51c98c821b6c30984a08193032414e51c18192096a781cfb10aea285c0328f228f3b15dc10e43538dbe197c1a98f030d051e0e3ce8782a377182430386daa36b08f47e7500d8cd20daa4a1c2b503ba1094806492792860dd4493428f817e0a3a8d8c55f0b0d468e1d481af0eea1c7484d507383ba0cb4839906481cb07740724ffb838a1072072cffb01c9467615c8edaa137075c84d4f8f9f1e3b6a2fac6bd0be9465e19f8f689e17078c0638f0b01e131ce62e82e318e5447e01183fe9e17465c06389590bb61d0437985fb225215d488f8f0aa32f031c8cb519b833a027436c518f818e3c1c2fd8a690e810eae19a83aaa30f03145fb44018b4610028bdc57d0db545e68ad8586a2bb15dc121515587ba38ea521c0a1053e179c521514fa1ca00ac7f08059053d01e600a801d00f145360ee83a6a2971b9c2fa51359c66391c2358d02947715dc2c349478aea161a489c91305720ac451d493d928e0ac45294913927a0acc4895037a06e38dc729846f1a0d449e2358e34a24714cc8a650e78856439a884c4db0c3a3b0a02fc3d700be1d02877ce371c9a119468343bf80960efa866c4ff0d5d43163758ec983c23b2285fc6cd0d8617ea3abc61120ae1dbc3ab50b58b0616147ba50af84624282851c16d02e233ea6d8c9111b613f1e37a8fc69f3716cc7cd452b8cce14aa3cac5f70f2917be19985ee98931924624502d8baa40b20f8c5a903e1114e3208452a143155c8ae48f58cd623d247dc66711f508163248204a03716049075009871a)) (q (ReplayFast.packedGroup 6 0x14242388adf086e01dc2508455002a1b2c303864509d23c9c8bc472987c20f7c5d04415898a06e429381c908b600342848415092e46ec36d86890c45127626281b908b6003424e85270aa313bc317449d8aa213141e6849d082e0fcc1da86450392142400691bb001a142c45986b18ac2153a24ec6cb093a141a1e6c1c9038a142436d86b107660f34006850b116615841dd46b18942130c20b44c588b61314257466f89ce1ca4756466b822a2952262c4c50cd613bc29381b5025612442a8841c8cd7116c317800c898b13142a887408c47158431546218bc60f3420e44c58aa210741e684c48aa30034295c5db1489131620e8497159a116c295800d0a12154426286da8303060409144c58b560ed42b084c48aa306ec29385610b0e451c793452b8a56143454e452b8d6e06c40d4850d0d7e0034306861b0aa214ac3d489828a570ce429545518a1a045c4c1452b86423ce4194897689d30ed42b284e882c305840154507837e104426840ed83c603b2265c3332411131688f854e849b43cc077400d8a16003412684bd8a1a2a6222ac41708321b44016c1c509410036006802c88a3105c20c86cd2101110e26484cb0d9a1ffa1fcc167205500b6288850b049a29ea006c02d001a09343c2850b0886105c1d988b307f1110e01685090d8e1b3436b84bc85ff1bd422a424d8f06003401682ff049a1bd4221845108ab13bc6a9852a88a314442868509116229e445784170e82125c1e681c91eea1b6a221c5110a1a32cc3ca85db17fe1e2453c424d849a0bfc310862315550fe620b874109220f340df84d1077719ac337854e849b0eec251812909de13c454586bf035225fc54689bd067e09321ddc4a3077502662ed8740801b02643c2800d094600b41de82ff0776110c1fc862113110fe601682ff0a2206a40d886b70c4229fc1fc833502921c743ba83a908aa24d406381e708a208fc079445588620aa45538a6523be1bdc8f34451818e43843588a6d154d0eee016851114ea2a2c4bf91e1067e0f34283858700d64384495400d805a142c1dd910f1fea00344c2806b01de24c21ddc02d076a1e14285809905fe11542a883bb0a22142c53d850d15320fd4459878501320ed401682ff0a12124422884c5088a113c5438c11088611a420e8b2515962c040dc80c71f1241dc57245518a22142c53d850d153222cc2a8849108a211142278a870e72110c23480471649154628583bb87762a1c231846917850eee2858489130a2a8c08883390775115617f83b501321e14288850b14f6143454c83f3175611545d78679154a199c35386f30aa22a8222acac70a22142c53d850d153222cc016850908a91e16285850f15221e0e2d386fd8a1e2a544c0833f0a0e01a4035901f1259171622d84aa8b4f14442878a76888711bc2368baa87f3163c2c6857523bd0eee35f81a903621adc50c4129894614340948ab5131e0cfc283806900d6407c49d40a7818e107204cc0990a1a143c07b80a7151d03de287850b1521029e04c82ff09da13bc2878a830c462a5a04cc02d0a1a142428585a701ee029c04c83f907fe004404a8f0f158e171420e84430775171628486c70d9a12f62ed9178813303dc2d38098814f03dc2d384bd014e026604c83fe8a0f1afc0d481b10d6e3cba207c6d1081e128225ec0f70a1a142c221c5251531029e07b85a707f2029c248844303921b5c20e4443814e12542d38509039602548b740a781ee169c17f850d014e11fc1fc844308c62a12221c509159217141ddc4990822072a053c2ff01ee169c05341298a2214342858ab109462ab2053c50d0a163dbc1ff8095014e2c8c2378a9909462a12053c55908c6029c37e878522fe142456181cb09320f6c57e40f78b4e12ec25e8129159e0fd407b84a30a4613c41da802d0a120eec56c843b0886010c28391790bb61b6a283c3e11581110e56c843b0b9a048c25081030aea1e921ddc3b5005a0bfc28483bb08de3cdc454877f07b610ec3d080a715922ed420786da877714245918ac508c645e445485db088503de56782ff005a169c25f83b50a22142428580f708b611fc27a83bb014e1e8c3cd87830bd61edc56288b3086a10ec28347b782520bfc07b845b0776029c37e87851e6d1e0e0168fd30b0e32cc21d87b6877703dc27a847f08b62b3c17f81290ab212fc25d802d164600f43c183bb0b0e32cc3dbc57514b90eee3c18ac90a120eec283c0d30a0d1e0e24b85c587b62ed2283c5db150229721ddc5eb0a22142c1dd8783086903de56783f505fe00b42d38129097a12ec1da850b0f6e11bc2318b23159203dc5e288b30b8a065402385070162034c56986f30f7117162858aff16ee09f451340f795920ed4284850b116610ec79a85c501ee3f92567c78905fd1e9630c854e825312f425d85a7076a00b417f85090f4a116c1d78ac71752119c58c8acf0a4613c48bc812907fa176c36d843b15b300540138122825300440944ad3876a10ec2e6894709412b3e3d28acd88b612ba540c499082247b23d2c7a50f6e13cc2858aa305fe187c5524a5d9ff6200a3dcc5db0a12142c8ad86db0c82125c2a7895910411ede2858a868f4b12f42d383b5005a0bfc28484a30a460ef4563917922b61e2445485db20b2153a2d3c2ff0b4e0fcc3c4478f8de617ea3c4c5110a1629ec25184ef14ea) (ReplayFast.packedGroup 6 0x46fa547ca35152a43941d98a8e952b2034238829c951f160485e902304b52a1602d8b0695070dd475c4a819d1a36cc1728ea687a7028484383d294f73df43ca4a799a5a367c17b8eaa94e729cc17987ae94e729cc67382dd19b129ce16d82f51b0d29c6843900b053d130e36d84c314c929b634c868d0db52446488807c94cb472c22b4a5d8bf615d47ea4a5b863a29562be86492239244680d805b0b1e15d48df8fd5146a163478386c50dee1bcc58380c701e2078c85e9071122229541a58ff094ab27843f689f5054e267c31b8a06946b176c83a45a799be169a50cc59f0b421b6a42ec13306664302409c81305522172506c1751271280e14890670df528067d2854f0b4a0a72483c907055e246a4fed06903c6072c07880ab1e1927e62cf85a51ff127d64ec899b0c6e277a48cc919236629324e5c535228926f64fa842913f1264e305845687ef032c1fb498f9b1e09dc745493d927a0acc5784977a10e3c7249dc5a5127525064e9893f856a243a49dc6fb04ae024c14f43f787ee1d0249cc0c5053d249e06380988fb7169460045f18fb617c23f9c36d0fe609cc8c247f38fe635dc13f8ca2921b243447c806f11d12436036806b129d1d26324874891e3383c16f8d0a8b4f169c6d348ef97123d841fd48a98a7e14dc2c34837843a3ebc02e829c8fff016411f807a8f7312c45c443af8ac60eba3dbc2e105e60bdc68647af8f5e0b7c1788e608f5f34bc16c8d168f57095406587ae8f53318c67d827519b91e9614591708f4711a48bf479b8736441a3ccc59d2375145e28b90588f2b05043248f39063e082c1a5441b83ce024420d86d70bc60a5a3c4c23f0f2a0a7a3c2c1e3033d17d637387750eee1fac3ef85f50cad1e0e56e8ad704562cc23c0c0bd21cd038e15280bb01c51ca61718d7886ef095412b80210e5106ae1bb81aa8ed309540498a00844b08941138c1e8e73302c6dd47298a7a15141668a348dfb1cb42c646f99c062ca235fc34b06391aee41b883500551ade32484aa8d631b44717831c8cd7168c1ff4325854e0c92298c531039518862a4853b0b9518262a1853b0b0d17168c8838306e229ba2d3ccdf1cc60b7c69a45518a7a14d42c344c5873e1bdc2ee86da8973158c7a1434f8dd604d46268bbc859f42746fd8da504d2330a13ec55722b24282075c4c5175a2dac075827d04ca29c457c40eb81d62e3c1ce91fa81d713145d68b6b069e442c57c827d09720a9c4e9839b16d613145d6834f22162be425c82a9073e095c2a2839d04aa00841678b8304fa07240dd824101d6243415f890a89732dac2628bad069e442c57c827d073e27fa1a7c4c5175a2dac1cd839d073e2d8425c826513fa27ec1a7908b0b4d0d3e1a78b9d073a0e7c4fd839b13fa2c5c2a885a7857e2e0a2a8c6cf07361b241ce839f222245945d38bb107220e3c23386a709fe280a1a7c39f073627f436786c906da0dd41a78a0d1706459435444c596d60e6c1cf84c5165a2d8425c82611bf914260108011024113165ce8b3916062ec48af839b073a422c89f44bd8dae07243a044b995ba0a2c5b0449d83b207744784329a14631840b78c9a83df07bc04186f883570ca415f863d0cbe3a143b08769035511c680d80d12131075627281d51e41114634086bb0be1103e26d84b88363011c8374165873e179436d40f78aea0f42006c40f001a128c0b2400d881e003407b81a9a02618ba07bc0f7001a186c35f8511035206c435b89bb12fa29d43358a7e82cb03dc2d3416182ca0582207c5110a1603dc53d41298922435a07bc50b08a21adc0d881a90d7e003407b86c30252143c54884af0c36430c207445188a2128c37e4451801a110c07b412982521e02209c5610b0d04a6286850f151e03dc37a8129001a128c311412981ee104c37a800d0c3618340948451094618ba228c6bf0a1a06a435b850f15722adc228849d16291146286850f06da0e141ba89cb1de229ca20ac683207e2e92209c50b097a04a620a80f70d860034305812920f6104a20ac0f70d860034305812920f61054221c6f50c5d10562878413094611c44df4413801a186c35f81a903621adc285840f9386261455183390f5504a6006847d02510f3620b85070e8104a607b8523095d00b6016841c81ef142c0948415001a03dc23e8a8681ef142c07b8129097903de07b83cd0886124422843cd81ee04a420781bf08260f3436584930999103e1f980f7025200342858621081e182445983b50d620032207c129082a142c54380f70a12111426681bd0382103c36d8303892e107207bc0f702530034181847d025210542878a8282530c0c006847d082a04a4181855100190c0e20a90df098a128c49584c509461054006861b0d7e06a40d886b712fe2a2c0358302898b437c006861b0d7e14340d481b10d6e143c262893f132601ac1818ab6898b149c0da90df082a003430d86bf035206c435b850f098a26040358a9506070cfc18144c5801a1afc287893911de11dc4a0812b21ae0cfc4938a5a893b1434287833f132511c60d886b70a1e32044c0417b866a05ea20ac4150b8910de2ba911c882b143424e8a9d093a1e0422d800d2232105426281b90a4e134c06780c703920714006861b0d7e1adc32787ef0f321ca421b83db15c245846d49025040a2bf45ca8b6f01b60c9a21bc5610c36))) (q (q (ReplayFast.packedGroup 6 0x229c36f861d0a220d4c34182450fca3fe444385d509961f44594815482f3027427487470bf616cc37581d317da05e439383ab118a223c28885d50f9d05460a8812d074a22f4014801f004a005c45f88ab10361b7c1bc861d03a219bc35d40b182d2152c29c812d074a18ac45e801f004a0ec400b83b7091a02c40de88bf1156206c273861d0966424c76141bd87660edc0de84a103821454260448d87660edc0de84a10382145424684c189a6130436d85cf09970e9445e812d117e22ac45686df0c3a143c4ed448d8292438482843a5874a1bb40a444158dce132a1d2c8b10292404c45e86eb025a00a400f8025002e22ac42886bb09ba0dcc19f8638860b04b445542bf8c7618f428e88ac82ab18f44494149825a12ba09ac3b3076a0edc69d8d3f080a34da096c8bd076605241da83b708aa2ca409a812d0dd2315449f8f830f821fac1f28892829312b409ac135094622b2096c135025a0ecc1db858111962ca444b8841066612340aa84f111ae26c415f88531e5a21040e783b3076e2ca444b81330226052215fc897082a234c28685810a9600a416590091146198415f88010ece17ba0aac1d9076a249c461833302661054469850d074a1d8418281fd1fb2223405f870102a6055442987af11450e962c0871b02921484451811306de0e92290c5210226214a290c4ff071a1482246c84107660edc5948897066604cc20a88d31046075c246871b20c9123641189a30a1a1d84380848d22a6055415e90091145142e27f848889d30ecc1da8a7a891b214c411815313461c0220ac4f309d104d649f812d0dd60ce4246863b026a07641d2850b0f8210541b7837b06da414442688670a431bcc01280170cd2056c355848503461e14059450b86721c743f5814905ea194a1d2c1d90dd60ce41d883b7074a2bb43ba877902221fac3e286530c36122420ac4d309fe13e47ef885287570ecc1db863b111104b6096887f025a238c42483390f6e152c29c862d07620edc375871103b20dec42c83a515da1de408887c50912134c27d8fdf11bd0e2e3868ab08587374c6b3826b1c3d04b61d5854b0a72151c2a08ee3025a211c41886df23ca1fa41618841094620f4287838b0f9643ac290438b8ba6175442187a910710b0e41891e50fd21b7c1d983b50a160e2c41482c3107e19743e585cf0baa2a3a096c6031dc6152c29c862d06fe42dc3ba871d025a105442b412da16e1dd43f586e50c3e42ec09646039dc6152c29c862d0dca1c42290c65d0c050eae771854b0a7218b41d588470dca201a20ac2c3118e235446d84d723510eae2a585390c5a1b7c30f882d0756105431d90bb0a421fbc3f888390f661dec87681a7239d10562a585390a8e1504096883d09462334420412d86fe187c36f83b107660edc29081d90c6a1ae420a84d309120444576812d094222b2416c6df105a148431d863d110523361bf8c55238d201e85b87750ef21c743e2871110ae231c16188db11aa135c7ef471180520ec400b83b702d21c440908806918f116c1d883b7118e12242518111119a04d462d48318a9614e42a3854107660edc31d863d107a2ca44184ab19ba6359c1348c98955b0cf431b42c389ea0b0a2c0c3b3076e18ec31e8580934702f405d89a28c070ed41db8602953b1bdc2fd4a9586f23f5a3dbc3b3076e04d409987b6911318f43db488387660edc4418b2911112a3e20b883894f7031c20f4a558dca03924d8c5d10ba6268e46183ab1119231e46384fb10ad24fe014801f004a005c35d417783a6054c0bb4911a14e43420e1c1c30db5238601f855d163a2b4238cc55d0e31233e018855722b207ea44dc55d03f515b62e985d1110e0eac45340538ada014a419c6cb0d511ede44d8b29119d1ebe012854704b21d3a3d4c3b3076a0d023a3c5dd22251bb627784e8870f0e1c7c846dd8f6e1eba301c83f07f220ca2c0c8971652232a28ecb29112513c627888db0dda2382278c6e70dd2235a274c3b5076e445a259ccd118b2035c72943d389e20b0a1d5c5e707660ed4068841e8683176c20b42c382ba42220fccd251a5612cc6944129922204a42c78a3500fa3f64889909914ba2a143798c1903c607e480b89f483f324442c78a3500fa0f4c54a8fd91e0a4264542908503f20d2c79c8355058609e41d08c74858727c46c442379e0a421a0fcc911152e07e4094901712220f4c782858f146a0e7c3a38a55151e1b6c3798a95217a2a141d9827304ea09dc11b86fb072232ea11bc3211e7205641aa804305d61ea20fcc9111e0a0f4c53d858f146a24441cf87471e0a295454786db0de64264542858108e204a454a83d307663ce48728741210a16bc1aa82c30a9e07e4274823704e6268a11bc9df0c0627720fcc96313be27742b08602825324442c78a35152a0f4c1cf874700d22a7484c8f05150a295454786db098a1b743798129045e3f3c842856100fa30640f181f906963ce41aa82370c0625b41d589b2846f293c52b8637136104a62c78a35153a11c484c8911073e1d1c7828a55151e1b6c3a0908523a21bcc36e84c507a642f454281fd00d224fc60c81e3039a0abc0948967149e26b452883411a2a40ec11b41298252295c4d88989067618da094c1290a3a1f043a18337046d04a6269812907fd24fe157893e951f28d454a85ad151d2a764888a97a10e) (ReplayFast.packedGroup 6 0x22841e9811510ee196c46882710f961a1425a81b2887343ac31e88d882cf0c041b68eba815f0ec415483b71029008e35a882502ce21540e8830106da0ec40118015015e21e4152809f01c61c4c3bb8439074631c41758c608d6b059c39e81f50046005405786b5199621a235ac6f706020ec40fb81f50b661a3c3528527039a06d41b58869114a2064427889d017e027c35a4755854e204a39ec1670a9a14ec31681f708721c3a0b3c1f51dc221a41db81670a92008c1fe830107620e3447d88a5113a1d544574739838206ec8cd406380c63f2231cc639033916be04d85af04b115fe2ce857e85c736841718d7c8e53033c0154723a0363bd484c44b7885627a2220c5a30ace15d4787800f00220f5c1ff843b077612da07cc0f90881019e2a185770aea019c015471b8a9e19942c3471783ae01ac38b914a8af315e48bd4351866e0d4200bc01714011c4600b89fc8777005c1dd443b802e10ea0b0c01702c11c0600b914e8ddb005c83546df802e41a235dc01721691ac600b902e8533005c14c4163802e058a0abc01702ad1a0e00b8c108cdf005c81a4661802e437232fc01721a5194e00b8fa48c7f005c8114159802e056231cc01720ed18ce00b8fe28c4b005c7e64603802e1f9a2ffc0171ef117be00b8f748b9f005c78645cd802e17322c0c0170c6500ae00b802a8a9f005c2a7456d8ada097c649456d9ac2098c63e45398a723be2064cf1d11de3b9c064454b98e6320a2a3c6790b7515067a485bb1d6e19e475a453984ea09dc66945238e5235920e1c1c10385148629d85430b19147622e88e08a2b0db4539422584460892289c6e71779143e01f873c817b02f44a1450d807e226a282cf330f0514062ac87a289e3120488c449d83c21272274c1dd2339131628984c489a3216c1d844cb811e35fa1fbc5df07ed00360068b748993005c14483b11fc1130653180a682f707640bd44b383a618fa254c32d21d102a637580a8845b00946a68d67045a2fd220acfff1ae10c061d881f50602105443483b720b50c0643481f703ea0c047e8837111391236063874088ab32241338c70865f20bc19788988873009c00a8120882b07dc0fa83011fa222721dbc2a307610c061db83b103ea0a8c3108dd483671dc43a88779017607747d6830103650cbe196832f10890ede0fb81f510fa10541db838506c6056c42544158a9a14ec3168415076207cc0fa8438882b10541d881f703e607d477682e11ab20a2c6a844399c5a37241458df2882b0ec40fb81f303ea378c703828b1b81103e01c8b52881307cc0fa880c880f40341c743f99b06363c16a8ce287a707dc0fa9172876f0dd443243b580da01bc40743b3837217fa1d8c8850757196487281f303ea20343688805004e00740118015103222dc44888bb082a1aea1d2c5490a76171c0fa8ee11b610de637880bd0c490dce21790c486a7269c6cf432998ee098c6ac432384be09d464643058e461dcc1d1423b9d5236741708e5e82cf18846d8411582ce0452046c017018e0e740a0864904761464607808d01e107960f284fb03390afe2bb823f1f7906f624880a083570d9c1b185ad166505e65de8be721b105562ee86b082a310cc487413586523f72096ccb91d4605b4693411583ee07d4339836a81630504324880280531bc47644025844a1ce200fc6cd0d55005e00b802510a1005e058889f005204b449f801702d2048c09a81db117a1ba400f83b107660ed41db83f91156140408a84e31a8a34cc254846316520c8c4494135803e22d2012c1790162227c804801f025a152c01483b3076e054200fc029003e009400b86bb07660edc09a8b2902f202c445e812d0a72227c45583791126055419988510dd628dc43641558cd21bd41c684fd02aa402209ac179202606ac1a988a710a204b44558029003e009400b86bb0246045409a41ab825a06f44554179917e05e418284db06f105e61bf83a50a9614e4096862b03560c1445e861d02f20dcc1d584090dbe14441d983b70d061fdc15f87ca87570ecc76543a58cba0de605883b5076e227c1fc88b086e7229c1a9c7a920a106f60de8ef2835704b445581bd03560dcc006854b0a7204b431588bd07660ed41db88bf11621b7c30e865d06a610e44568b2908aa224c453893f0c7a0ccc203918286a70ecc1db83db1d9906ae05883b5076e06ac45e83530a9614e4096862b07620ecc1da83b71d623afc4588439114e115445643738a9614e4096862b117a0ec41da837306a63ada1b9c54b0a7204b431583b506e60ecc1ed8ec686e722f41a9c61d117d06f605883b5076e06ae1fc889e82f30ed4767415182a20b2a0aac7650d55054659484a482931b2c35540b1917a052436f812d07660edc0a880b107a622ac458861d02aa2ca4456863b081e1ed43f5864e816302c44284151825a22f40a488ab02a222d20aac8bd029206ac44941518cbe078454140b182d2152c29c812d074a18ac45e80290762005c1db80b10a0a052445888ab024644220a4c3a5117d02c61d280b10cbe22fa058c149074a22f41d983b5076e055405886350d961b4426884c9037e134c0a8841f22fa05e41d288bd025a22fc45588a711721b7c30e85110ada33aa0aac3b5076e1b0c29184c881630e9445e812d07660ed41db80b12112134426986cd02a213a41b988bf1156)) (q (ReplayFast.packedGroup 6 0xa5c6ac826504c6367c63b910d1b2a21348dc485b8aee157c84c80a1092e249c30883bb225121364268297074235641318c7704ca367c8868d95166e366c42d83db10ae365a42dc3a1052e35641318c771b3609946cf910d1b2a0f6c6cb85752361213614b83a11ab2098c63b82651b3e44346ca884d10aa2fea426c297074235641318c7704ca367c8868d9501ea17dc6cd884d10a70f6c6cb42978742097c13b83231be244346f5829710a330541f08dee852f214c1d0825f064609dc6f8885100e60a5c3e448599bda215e2fc80e9008246fc21b8499092e249c28c87a31dd63e6214bc0e701d201048868deb16be0c041ed8ded237e15d421b8499052e038c2ff8b2090a70e8412f832304ee37c48868deb10a6305442ac3e10f91214e13b83a104be37c4191910d1bd603d42fb87c9109a0f6c6f64851874221446ac826504c6367c63b8d9b221a36541f083db17f604a46cb48518742097c13b83231be21f248868deb07c20f6c60a81291bd9213e1f48586909b01048df843d0165212e3aa80b287430e8441448498602160c2af85f90d6a153a0d5c3010056087c0af82c10355094e047825516660c04020807302c606ac1298efe905320a4139826104f609e46ab8d91214a31d2423c103005508a6414822f045208d46a8851117f520a66c4825f04ee09d46f28e79214a32aa33fc6790cfe38b2291c8290a45211617582ef1af1210e1758d7084a70b04129802a908335e477b8e548f2f1e5c487483f9f0a377c724483d98fe36d46ba483b8d1e1c0a41ccd71193e09fc713483183760724078482f8d8a1b442fd482d85d60bbc6d947978f2e1094517482985ee23c2413cdd91c7d20966ba8ddd04d63942410c9631041208e25086c50d961b4436985fb0ead20868638e1e8e134494850452984ea1c242948820903f155c2ad8d4a8e13036c01b8709103d208606d808522ae207e01b8b80903b474412c41efa27207bc383481b85ee340a20ac997082915b6814809d0ada35c41348dda90330bdc69348178db60b2a403c807102e331c1348dfe902f09ac1418c90898f131c0e148158776133a409c2f105e6342a408c81105d60b4c68948119a360b7c72c480f85ca0b4c703480798f636ac1388d5c900b240c212842f13e505e60bc83df1e61200638990b88ff33fd488780ee849b44342b3824c8fef3fb461247e7885a41023e8c42f00511ede8ba83648dbb3e0c7b5919685c71b741718cdc8f6b0d5440540a58aba0292264c4c905410186030805d0395177e0df8f7b1dd6177c20e463f8c7e1ed46a384691a611ed622e845f1a6918fe7a08d488b5715dc15f85f90c7e153c32184b287cb1ba41f28f2b10b9167634785ca87fb025c0e5414783a60cd40a343fb87fa0fec2d584cc8afb1b442be848d07a9018e2ce806281c7167407145798b3a15e231cc59d0c711c6e2ce871a8883167422047af8b3a47323d4c59d14051e8e2ce8a188987167426147918b3a29923c1c59d14d91c462ce87108a631674298476f8b3a41e23b4c59d0ed105962ce81648ed716748e447678b3a3c5a3abc59d22f11d562ce8a308ea716748e5473d8b3a343a389c59d1eed1c0e2ce915a808b167402246db8b3a414a084c59d02111ad62ce90548d0b167478446658b3a199232dc59d0ff118462ce8f348a9b16747b140ff8b3a03fa259c59d0db5072e2ce81ca860b074c1be8305096514de2ce806307a900262f683508007002400180a28a3f18345ae451180b208fc80a44ef9ea63d2226bc43313e5135629f8630896b11fc8b6443984d60b421a8c2770462233a0f0c1e10c760d421f3c4e109aa292a1c9c39303390f4e49b84d7125d0f261bd8eba876b0ed45528a9909be270a1dac3b51392135c4e043b589b2139454f43a59ee6289a1c9d10d09110d362a285370b8d07b600781ec86730ce44f742a983b2372a152c4ef21bd086e4928a3f043504560ec86eb0725038e0208da9005603a4518407988ea3cf2011c56117d1005600a807900460ec414480e30eaa0452071c015076a217a00ec1dd1b9500561528347003a005407142a583e607dc3a482a5003a005403b802306020db41548827101e3d5440e42a986020db4154806b108a20ec0ee8cf285530ec41548114854b007400a832101c50a3e3a48346848f382c72582e11ae1077e6388c9705c2329208ac1f7022906ce0fb81679c42359c1708e0481c701dc1034023804614ec2a185870bb60c042a6853b1f2e1e3c31640238046038c40c411597ea425c60e40e3884a2292011c02310d217ac1d240af9a1633dc1708cd6804706cc0b380af004622cc42781df06020db41d88247022a0a9404f80e30e261ddc3a5424786020db41d884d90552147a08ac865022a21ca0d9c167015e008c4088821102e045440f84d9102a0c041b683b70a3d059e0578301069a0e3a057c0af00460c041b681671d7620820b3c301076206cc0b388dd11820e344508877048e1d5c30883e70ea623ec3b5901911a106ce0d983c906020db41d8874b0a3e1de43b884d70e2a1dbc3a8877d114a01a41d881f320ae40b4308828f22361e4438180b900a50f26180836d076207dc0f988c1112a1b943a4914d11921de43b783c9205906ce180836d0762059c46086e50a221754813914d0ef21dc43b9876f0ea21f9482b86110872) (ReplayFast.packedGroup 6 0x25c37d47a986b6072a398c68f0d3612ca378d0bd04b1179643385e518820f6c61f45e587be0f8474b40fd809e03f22c5c6bb0d590e866198e7107ba39ca1b3cbd1195a0f7465743539cea30cc1f08e70865b06ec0e480f2854708142564297854625bc52c832d12e50a4e2e586630a9d09ee7598ed284e70ac419342658f461e0c2e5424f856224220d5c21d0dbe173c0e5407b84ca06ac1a9808f049e010403d80b284c3006c380407b80f60984127826503560d4c04780c51fb21cc414f800b0bca09cc2c5426184ca093c02087fe82f71bc40bd424f83560994127826110be301a130c27b074106ae03d826104ca0c042af82930bba17e44068f230b4a06ac3ed42938abe098403d885d19160a6a0cfc1bf0372067a130c26500f6098414b85dd2276462c7df80e905250a5e130826500f6287489d918b22760104380839f01d23fe43ed87a902be041c7dc85c884c301ec132855f0aee21dc2fc8297016a0d9c0688291142e452413087c88d6b063c0c281ca86a7093c428835284c3093c35a82611abe2fcc6ae80dd22611ad65fd882901ba24a21b3c5dd06023e1c00b87db02b61ad214bc301018a0a5c00b43298166466405b42978bba3efc4da86b50fb50a4e2ee913b00821c041cf83010f52173c15f4279905a338a132c29304f2093c8c2807b073e0c0463e832918f2443c5e5829707be099463d4329849e0a4c13c8c7d06520f845e54329849e0a4c13c8c7d230a0ca403d839f060221242ee887f06cd212643b8367a10e46fc1ed8c7a852f093c42c91848527093c8c2855f00f60a4c84383290b4a366c1b38bfb052e171a1b3d1bf221e365c1ed8d948527093c194918500f60e7c180829310ee21fc5fd8297849e461403d839f0602366c1f083df1b2a365c132c4411dea3c0a127c07b109a0314127826484e71b34180804101d201cc0b1829906cd093e13b8273049e09d465d8297109208fc752812907b63a7a426c27704e6097c1278df104ea32ec14b8865109331141f08ea484cb05d414f424f80f60c0413285a510a6177412787db0abe17e44248f23035706fc0d548498bf2157c3ed85dd0b4a0e7c18085770b56153c35a89b502b602d2200ce7b05ee3462127c07b10a6177413285a504ea09cc18088831fb247547919087190e093c0df82230abe17e442486b50a9e15cc2ba8f5f080221341588900910701ec42985dd04ca169413a8273073e0c042af85f90aee153c3cc86db194d21fe2af85a5047e16ac85e825a90fb145c31948778abe28ea439c059160d206640c8ea690cf3a7462183dd1d31214e42e826486471a4c3cc426584e6097c191910d1bd601ec7b087c907c20f6c60a91bf1bd9094e4fc85c68093012405941ab8d6a153c2b980450b9501ee12981ab00f64614132826104f6358c59988530a7a14d48d2858c90bf4684429cff51b49099612981ab00f646146cf82651ab22ccc29e85350b1a09041d0cbfb236e3fd46ca407b84a606ac03d90a5221a1f241d0885304c2217c1f08bf290bf090409483db1ab9214e129807b221a42941d087c910a60f845fd485384a601ec852910d07421f240d582410252214a03dc86704a60ca4831885f0452004400c807b0f15219e4338253230a21cc130827b10da358a439c253230a367c132886d1ab1219e0d589e50482094c2af887304c2219c852910d17e60e841ee89471ab921ce2af81ab13ca09041298bfb10ce429488683a107ba251c6cb486784a621662af90f106510ace1598d8090ab1e642a7485184c209ec6b148299b3210146cb43298652098413c8c6e874336541308d5a84a706ac139825f04ee09d41298df119762ccc29e85350b1a09041398277188a09d41d08cba84a7094c12f8273035620a4852910d1bd62154120885090ab09cc1298829214a097c8868deb16be27943e483e107b6216460a48298abe09cc19190630b4a217c008801900f608a42e3407b80f603ba129c27504ee097c13981ab04a637c465d8b330a7a14d42c68241188a0e8675283e1052f3a6c78c8049226629e2129c25f04e606ac3c580f5048208f41148323182a443442a8dea845317dc83185a51276025c42441ab87420a5c2d781ab10ce08a45fd82531052090c7fa8d9510e6249c84c83dd1b2d21ce129829710db15445994829852e21e4129c87304530a5c2d783a110ce36640d58229105221b45238b33091a14f46cd918904a6365a436c29710ce461483185a50022006404b82570abe01ec43685c690cf06ac14b85af074209dc4338877214a2ccc622853d0a6a21e41218ff51d36161c493909907ba3a7a43cd1d1166521de433887381de06aa433c27703560a5c2d783a1045220a443390a5148e2ccc750848d0a7a3a948c48e9f04a7101412989e290cf09d413b8297074232ec83185a50022006404b825700f6219c436c5f71091219e13b83a104ea32ec14b885d8abe43c20d5c297074221743c5824310ce217c8c28bfb1b360f841ef8d950356365a433c85f04ee09d465d8c4510be3a941f083df1d363a7c0d5c04900ca06aa42fc5770602418c2d2855f0032025c12b854f1cae19b41b3485d852e219442f829710ba461242fc29710be2196020919490bf0e8414b827704ea32ec42ed19320c5213665b8cb5080a32e2177c2ef1b4106ae599808f0a7a06ac12a42978742))))) (q (q (q (ReplayFast.packedGroup 6 0x21323d6d10d0b0646042fb85f90abe00543d68527095e12b424b84910f46215424447ad831a02d22cec4cb10190ac60e285bf053d0abe00582af100909de04b91da80ff09dc03f834a84ef1eb403f834b00f6002c03f807d02ea1e2c89d8bdb0562167409c91d118020d5413b8f39153a12b213bc07f0562002c03d836d0fda09dc035806f120e0aa447e42b18562002c15788e6903b0d1c12883550c860c7a03fc07f001647f203fc1ab103a01fa3d6ca3d12c501fe0d5807f047e421c3d6880d0016219203fc1ab00fe207637b8f5a84ef2fe413b8c3a8cb71ba47e590ca80ff06ac03f865b047a421c3d6c00b1f3e3e1232dc1ab02ea12b432d87958c9241fa32dc07f10cd19663cc888c81832fe41f08d8a80ff06ac2c180c1047a3c8c8438a171fea01fa2d5c4ad093319241a3407f80163e7c03f40c18b0a3fdc06085830356090c105800b09323e1c7b088ad117a285c19380dd00fd126603d8183095e12b40058e5d02ea44ec1cf84cb0522430c0e5849911de107c7cf8273131d134688787ac849f0ca412141ab8016093a060c0b50017002c06091c28017002c060807b03560e7c06286591fb21774268855f13f203bc07885ab0cb6078c1ca456f812e096a268c1ab0e8e3efc00580c100f6474426888a5217a1e5412d44d1801603ba0d5c00b01de443c060800b01de04a485e881d04bd002e00580c10695002e42780c5073e0304268807b118a15bc0f180ab030602b40d5829f1fb2002a0d5c57700c206aa462c0c50abe3bf47e7829e8adf213c060807b10f2163a005c00b0add21e645b8f5a909f01ec427886f8326228a427c8c5018201ec427818303c62544060809d1fea1b6443c859d0d0a21ba427c8c5109d01161cd8044918f485c4da48c5818227942fc809d00f63fd443ec6d91077157c8e8858d1076172a427d0b901822544427886f960e1672427c0c110f1195e37386568e7b039c07f85808b6315642ae8f9b1b710fee2b0868b0ead0ede2b087990c590ca62bb873c85670d547ae83fb0b61094e3d185c6837b157c8d891230d361a3c3ab40c1837a157c060825305650a662af884e837b0acc0de823f141906f607780c1076e06f411f82b31272002c3298a45053106f61598dbd056605d489d91990652011c7fa81751272082c11e820f073e030403d8587095a12bc2b08eff0732263c50490ad092e06f44418488856703041594621966610522cec8ad117a051443740c180f6160c0ba80c11fea16740f181990326060c8708739095a21f42fc88b900e6039c0e5862110521a3c30848b9833243842568183032602ac05681e30f7a3fb4400876b117207cc0fb828f040d22e6257802b0c663acc45c848890fb01ec060859d033243842568ff503261ce405580ad03c621f403980e7076e17fa43ec07b018216740cc90e11fea064c39c8183015602b40f185850b06407429b84ad0f7a20044118eb3076e00aa2cec0c102ea01ec46280e3095a12ac48f839881c717e485c8b211ea21614336859d21c22c34132849b01c5167685c8b211ea22bbc2fc80e310521672336d0b916423d442c2832d136a21f449c90a5008915361cd84b30a9a19b2462c175118601ea03fc07f04ee368a461c78f073121f62fc85850b0623041cb860310f9230644c86110876192410f82511f7d22fe44c85168b3b18443d1859c818303bc0ba80c1153a030411f824112c61f262568297840a3bfa060c175047e24e4039807b10ea0a5c0f38c4f221e03047d8825e852f21d40ba823f127209042c287c9237e296c49385af052e0e2a3e4c83100f6443c12f81f506ba169430886c1887612b212fc25f0d820f6c2b647a98f521da2060d0630f922cb406081ca8f5b02748c987ad17b61b623d6c04123e6464c3d68da88ddb01048c980b28c831bcc32084b28c4302ac31086ec911f223c0e545ad81561bb21aec5ad06b91eb63d686848ce7058c2e681ca84c719cc905425f84c6097c13a8c90917b22f46f4825f1b2122f613b8d8c91771d5405b436b82be072c083836a91731e6484f485180322142320c57907ae190431946c18d82097c13a8c8e86bb0d7412b46478ea63eda022c399071e191c2e08643008922de3798398916b05d402248b380c60f5a458c7990c6214cc32548af8d960d6418f48ad924209dc90248838d22220a32dc6f307621a3c32d43b18bba0a241d8839f1157170437985c30d1e229e32184b284c3006413048a586921fb44b14795895a0d543ca48a39642371a450c4b30afe190c10e430f861e12ca360c6c11ab5098e63d82631ab9217e42f8ed8913f11ac31f489d8c7e11bc761489b81b603745e5825f179922662d0866d8cda153a130c00f04c1191628b86450a9d225e2a2825a912b12bc24484930959224e1ae8390912324d447684a91245223e41484b2911b1d4c244488988ca11bc667488782123eda442cc6518da118c63448838d3a12ca43bc57907a9191e1c783990d36205c80646438c8e190c2a7416187760584267486f922a21ba433ceff12c5217e237846d1d81216665882751b1d214e49d829a8c3316942a7429992721b34368807300ea031414483b1073e474c07485810532042430c48518042050a426cd8f04be379a424c1cb095614c40a18109091120a624d84ac8fff0a241d8839f04b617343d447c986b6) (q (ReplayFast.packedGroup 6 0x30644ac8a8520390cae19d832b12b907fe00b8967149e284c25481fd03fe3f6450343318eea1c744af8331141d20763cc9100901f00a4527480d8d9a1ab2402c9a114a11fd637586e514ad1fce1bf837d13651f6651981eb149d1eb675d8a26880f101c1cc4795895a19244d4459d867a0cec4b5421983fa08642bfcadd0afd136e3a4901b16510dc62bc88b2835729444b38a4f14721d8c4d640c1965e2882022c4db1491005e1bd8017035644341b8804501810dc61bd801703564434022800b16d2388c713837107b638921b8c1ab10ae005e07781ab008a09b413a8301002e17dc43f8fd90b390d961b883811371057e1b4815f102e0d92315c7990c551dae01e8c5c8a3b384c70b8e1d1c0a386c28e8d668e2335e41348de08dfb35ac71d82e11c110ec62af86fc865b0e6c0e54045808a06ac2af80170df901160d58711008a064c04e85f9002e0cb42fc910f10f90cb6196883a808b1c441d881ab0bee231c2af8f51164201141c743b18356005c3ed90a5071a0ec47ec90b90f391cf60058c9d1ad609a46eb4711835620c42fc801710751c36235885e8de337946c4826b1cf102c605884ac8ce7002c7ff42679bd2099c73c466d8b9e1afa0d5c0170cda06ac005841504520f7c1f08827097209820d5c66d002e06ac20a910f04c2002c1ed8a85104d098600582608cdb005c8e881ab16663f647e7856310e6466443c800b0cda19cc1f08e231ad60a0471c467380162fd46158281184119b60058d711c4e0a0472442cf87b60b3a2d5cbd117f20a0c61d41ab841a36c400b859d1eb6031437981aa8b3b03bc8e886f08afb38446b382811c3d121e7d891a70a6d0d9e0058af516f20a0c598432986960a8a130c2611c7108a60058c128427084c14840e98de61aa2060c00b1c4e08a46104017802e002c06080e906f60ca21adcbf507c235aa194ce2718420f847fa8e22862726d40fe8add03c64664194422987c2388a074c0ef018308a407380e900ea01cc00b8301001616142c18241018217e42fb835b073a1c4414888bb0b961e8c189837b1ad2203c708435b818208a411f8fd9214a090400b835b1dfe0d9a22ac00b16b6099c59843678016359c1338dd286bb002c6b882671bb50d6e0058eff1c21030611f8fd90452005c00580c11ba908a600b820d045209b2161c00b107108a611f8fd9045109b600582c306b609fc1368d5486b7002c22a432f9ad238b417b8cfa864f170448f843b095509d659682748587002c85442af8016384464c827f1acd0a462e085c30bde229a106c00b0fe635a464d82831c55005e14885f9041a443400b87bd065a26d42c2800b10020abc2e585a30f4615f461242af852217dc2fc820d221a005c196858311720a4435290e1002e08342fb866d09590a4600b8583041a0cb400587f905221bcc1cc81e30fed0a463de89b5065a20043fc90bf00163c9c43b8c2484c3002c76e41b38b0616143248f3903660e6479c80ab015a00ac160839083671bcc3328f2710ee1f6200bc20d0522005c870819917c1005e12080171f7e14441518075041a471414885f70bf209042c280e701d2002c0d985cb0b42223c77f8b6683670a442fb820d221a09042c186a1036612b425780e3032609820d9c00b065e06ca148c241002e3efc2888585041a09e414790e1153a06641c78eff1ea21fd4312428f8f9209e600582c2841b0834077427580162d6c8558af484c31a9431984470911083600b800b048228f455841658016374c70f82711931005e0b28017214a3f643a3820d041e1f6c59681f50b0a2304256425f807a335a0d5c0f103c60e620b2c0170b4a2cb40fa85850b0617e42fb854f01de08fc49c835d13ce145c5fb84ac802f005c7ec823f1eb6466445b4017802e08f40b28a4721f62a741aa828f0959059600b824101dd053e074873c802f005c51e8820802f030487d835506b6442c12180170d8a1bcc1cc87bd03c60c6c19440c180ea07d48858a47011e43ec07480e7153a19cc2564017948e17ea005c00b002e47f203fc279105a0bb46a1407b8b0617dc2af80150a9e3e7c2d18740802f01fc03d814f0356005c2fc80c10b563d847c3856d1e0606e4157825f090e149a060c1ab002e002c060880d0ada08f411f820b064d030603f807b035617dc2af800b002a030411e82b1103a214a060c00b002a01fc0d585830abe16942a78291029e005c2fb81650486082c78c8eff10b20d9c13a80c082cb0984849414f835601fc2af807b029e16ac7e7880c829f06ac0058165221e005c0a7880d047a082c2b683278e1a226c193414f8016005403f81ab02ca160c2af85a50a9e0a442fc839f0bee1e6436d910f029d05960d5801700fe01ec0b2859d0b5716ac34788928b570e7c2fc87031fa905960d5801702ca16767b08f0304bd05962c181ab073e01fc2fb85f90abe002c00a807b0b4a153c14881650cb212bc2558527036e1daa148c39f0bee17e42af8f0301a2421445f8a4284e7157c2e541658a8a157c8b44017802e06ac03f85f90abe01ec7ea8fcf0ae616740b2401780f6002c00b9181208a02d200bc58300f6002c03f85f7035644ec5ed8049073e46042fc855f002a12bc32c854f002e16ac3d1401780fe17dc0d584ad0f2a01ec00584d1048644ec5ed839f0f5a42b42c1855f002a005c1488f9f04e6) (ReplayFast.packedGroup 6 0x2fc2fb824d02aa43840f3891f0d4a03a418984ab060206cc5cb80eb07b62e4a0aac0590bee04cc2c180bf002e257c0aa81eb12d22e5c0ff41eb8bee04cc2c1805901d212b40dd81b282ab0c04430887b06da0aa2099c155002e04cc4e789dd017e1bac4a780590de640440bc89d50b36275c324820502823ce459481eb1f9e200c1258e030abe1e4c7834133802e05544a789dd03b204cc0548dcb0fde1fa4390876110c50a2e38f8cf883ff12b40d9c5c30de618cc2f7851680b301647ec8155002e06cc8fd820b202d06ce02c8fd902aa005c0ff801700b21d1c7ec82bf12be46640d941ff8416274a0d9c82d03fd05e684c8575040a0f4202cc017042606cc87080bf03ce1bdc1488313075e055400b85eb01a6016470c8e7f1d06015454e82730b4a379c1458dc50a220f7461b4059817e06cc02c81e70dee0a441898179054f0e7437b81e7040a192479c84a3165207cc2bb89251c06185c2c283bb0c4a12ca0bcc01712be07643fa8a2b02f2288a02cc1b30dee0a440f380bf02aa005c2f580d323f60c4c1538e831c32015454e82730e5a16946f3828b1b8a016410f42a7802e06cc37b82911456079c18980bf21c20ebc8fd895f141e0a9c08a43139f6246fc81042a787c20f7c73e42918bb6463a0d9c01704260a441ce80bf002e1fe40d98e191cfe12b402a820503e615dc28880ef186e0f747418fed10b6078c46187f31ce906ce3fc8291073a02fc00b896912b20a9c3de80ef136a0c4c80e880103e6406c05081e30b0a20e436185f903661fcc1a942a78a22081421b4291854e15dc14842a7854e1fe400b80bf23f605542f580d3064e25a473f89d31c323a2c6e284af08b6090c8df8d8f1d0600fc14582011bce16bc7434327802e257c8fd831300d228ac08a8a0e862702fc0aa8017203a078c12189f4854f005c05f91fb02aa17ac06985f904e61cb42af88390b4a25a46f38b971c321e8c25684971d060a2c6e282918a220c4c427821e85170a2c36a421392be0cfc51541db8de607f456e81f30425038e32284b280b307f456e8059136a018205fc0e3047a038c0f98155002e07ac4ec81db13be0d242bb821b0bba176c05f41eb83ce1d1c2bb892483b7005c0aa894f064218dc4cd81e3095227541bf91ac817f0c844e6834513aa276405f85d513ba07ac206842106de275c86289d10c9222d2074c927183240747858fb281c7076c379834b0b0609041a3839d01c643840f3891f054a13f40778fed09562c845948c4908ad038e1a5834703b609042c285830f7a038c18086bb04361b442fb8625063e1834074421b873a1bcc14885fa81c70e742c1821b071e19a407786f30b061fe485c8f51054e0f546128175095a038c2fd42a78de625642ed86411e4d086e07786f303c61fe43fb8175117217ea0edc34b0b06090400b8347073a076c87081e701de3fd47f68a4117b20c0410d87f30bc9086e3df866d0e7e1d220edc34b068e0e742c182410642005c0ed895f105a294419c8a4e83b71ef44da80ef002e078c389901d1fda25a44af821b144e471c0ed836d23b20c0431a827b0cd9089608885228437295c1bf87d883ff293c5098805055106ae0128d6717f208ac6a74025804a0894118822f181905560aa81ab0de607fc1ce82210f7a0a9c36885d90bba086c0f382a5123e24947f684ab0df20c7a10dc22102aa03bc0d582a7002e01542ee85d90de6404410d832a854f08840d586f302aa1ef40ff8f070a4247447e786430d7d05560d586f303fe0e7411081550e8e0a9448f82a71c5e28d425586f90e910a9e87086f30bf63c1c84683270f0505560ff822102aa010415386d10bba38bc25c42a782aa01040d586f303fe088400b85fb1e0e29742e08959217a38048468ad512d21c0432186b106420a9a0aac0170b3a08840ff81ab0de621d480881551e0e3f3c4b48fd9054d06ae0ff822103561b442ec85dd07620ca40f387bd124a1afa194c3b10f7a005c0d5805503fe08841948795019a30923cac3b10356005c02a85db065512e61a587fa82ab0d2c0aa4329844212e43ca41ab844247441398a9d0762005c194919903550ca611091d104e62a741d880ef0f7a07fc1ce89b510024054194466d815602b401543b187621444062874700b2088400b8b0701e2078c0d542a79456289c4ff82a721890ec61d8882f0442423485e81ff109a010433648199032366a426c3b1105e08840ff88750d7d0ec611083b0835728ac5138a2d155a2692060c84d018206aa42ac3590ecd21368d481aa905b28b431b89a4865725a405c4325827e16b20ffc22103fe1bcc00b832b064a0a9c8eb8fcf1fb2282c4fd895b00de0452192c1ff04420d24379801706563864808832512d107fe110882d002e07fc3a3884d054e2784505899f13f6074c6e7484d844207fc0f3801706560d243a38faf09523864800910f237e0cc670983db1c2907fe110882d002e07fc198884d1fb21e7415f884fa17203ba426c2a704422132198c1ff105a253400b87f506560cc41d4484d93c2282c556899e83ff20b400b880503fd20e64938a691e4d20b600b8221069220b4192c7471f5e27fc1928a0e905b08840f184a9002e1fd41958969105a0a9c41c83131fb120e650389fb12b601bc8d5482d8656257c01481d914262944037813320610c4e15f83128953))) (q (q (ReplayFast.packedGroup 6 0x42e16582c902163eaa174c9770b5d0a5614a89e685cf082c10242c786560b1c17382ef19b90b9e17482e719cd0cae200832b1b260bd466d47ef8fde2a0417482ed1b351fbe54087ef1b1d226644c836888333b9403f42c785d60b941768d2e81d303a416343b3882e0ecc20c48598372216245dc2c911730e7418587a2916b1d0420c85e307ad22ce17b8bf4819f3bd480d80ce915b032c3418740914f3e0408c48a599d20bdc6a6416f9c960bdc6b8412d82de04b244fcc2901b23282233ce4d1a0e119c729489d88f23fba342c18b02fe1a12043c013010d226e77d84aa86b30c2c1ac84b29127032c20e488f911a340c72284651c65223671987191ae122261cd82c6910b3e04387487f9c824554616487d8dea437a43dc03100e121e611e8ed490ef03646254459894611621a7c935069e24b20b8c22b0446300a0b7c16f02e2319a439c6870d261d5a438ce271c960bcc6b848679c8e332406b8c5290cb3d740574863824a0b8a430d0ef08c2449a16dc2db0e023592155ca6105562a82067c419082e033c71e485f9dca1c3a3e7c1bf0372066a11dc309061608ec0e181ca8e53174c3e740cb81961ca2412c1190faa0b72335c41d019619aa00fc6c7003d0526362814885bb0b74574481980222d4230ac7030b110d868458f010c2a42c211dc1cb06c21f320f5c2c905c505ce0f5823a82bf057c16481730f5d057e1b4815f037e05cc41242dd85ba2c420f5c1eb1b6e0b64736432d865a0b2a2bcc5790a9d046640c81191b660bd4671484b8312212a42dc885111232fc6624859837e07241b8485780321bea427c931013e270a426c48522011dae3b58fba807b00f40198be4908b03ac5b983e115b5210e24b805e8b171bcc2c5482ba3de16ea1fec09307f91eb666587ac8f53279c3d4476782061d9a3b1c95f134a28b451087631455043612189f1021a20ac2fb86f714ba005c25c8f8a8b17005c00a858a908305d42fd48399dfe0814255456b801615aa35dc6bb1ead130e24984c29057043437b85fb02ea28f4415483787c2307a117c47d045d20b63a087ab019e0f5a1f1c3e31d2a19f474847c99c5a38ac33c8e28821b1f2408641ab92ce25ac4a48be312c904360d580171056002c256820504860432415ce13183e0f8470c46f191d2246c48b83d91215043608689d9085e23e206ac59901a9025604a83fe821b243408646278cd20e3a226cf7f154509be226907a84cf099c13786f0846b189c314854e82672644099422f8f32188a07bc22f046a300a02fc05f01ed209e0ca80b4904b03a416548058aea22ca3eccee90f7e1f6471642339ae2309c1198e18845b08b40d5802517e1200e7d18eaf1c311fee381854e8543179c06882a08ff315dc41b47f78abe3f3a325c4b30af2192a3facc2b17ea0a0c5e7426f84de0a046ab426784ce36423f9c1d91db51fbe1798e7485af0b5c6b247e9818a279a200c4011b111f661768d688f9b03a4166457d801615f23dfcee91c21060623f81808f571a0c20b47959db60ea43758abc8a2b29dc53f84eb12f904661798e8e822f046408b894a85c7145417147938d261a1c2f2419197123bd20c3c191030e072a3c1c30103262b623b5c68b0e050fc600b8a0d07e11ac60c6818303950c5e1ce80e9062d18fe2998fe6820f1ac466b40e9820e03a2129c2530b9105e609c8f230f15015602a863f08da05e23b0c6690e051d1e67e845d1a091b5667f86d51c811cfe535860d065b042c083832d05911c7e1a583308e030bc438044218842374a389cdb106aa0832380c2df1c0d0cc6198884519ae0bb468546dd85be382a36ac2f71ad91ac617a8d7885bb0b741798d8289fb13f42c746459086340a31bc2ed1c9518ce6b886179a06089617b8e4a815f0894057459b8b3616ba29cc03f0a7117961ce88a68bab3a8c664816b1a8108de11b90ac8b9b05d47fc459d8f5636c22cdd0ad1e3915fe01c876a8a7300dc01d8c6482a328a40a88a268a4728ac4af86dd144d10ce543892b08662a2226bc2750e6209b225bc905137a241425b84d68a431a0c20e45178ca60a7a129c5650d26094a288cd6b05ee38ea1f4c53307d1143e00591ae89fb005c03e44b980162502254c5391081115e005882488a7002c4134115867e0452224c241069510e61bd87f28853155c21c434f867e0d3a204c4090d75108601c87cc881b002c6ea43b180163f6a143c00b050d0aee00582ba854b1bd4152436f8016143a1a9c5c30b82005c00a854e869307f42bf427d850609f2198ccf91ace0bdc710426999ae33bc1348c6086570bc41798d1e865338446b382f119f10c9e6b58e390506327215fc00b19ae34241418c60854f167480b4291950e29d4214892a851733f46b582df1c11092e71d8d6b05ee33f2103c3311c3107ae17982dd1b09076e18d8d110b9d01fe03f90e282f3118444f8ebe82ab30dc1188d8e826727dc19f895680cf15cc2ba84af095a1734250844900cd03a608581ca817f0b1c22982c880b301d42c085cd0212128202acec3113a3af431f4017802e084c074813300b21bcc05f801702aa17ec7ad8f2700aa05e470c8969123e0a9c25541558b0617dc0ed821b040a0c04415887b040e21c41b688ea81d3016437980bf002e03a42fd8f2700aa38644b490e1123e13f47f2828b12bd03a6099858300b2) (ReplayFast.packedGroup 6 0x4322dcc92b085e2a1a1afc56106be16322bfc34b021915ee00b8fcf00fa043229cc90d183d142603588fe86e3125c1b84277980209dc0ce44f3802e173435444219c3e32642108e12899f084c02c4487810e45b2229c4a109550c9618083251ddd0aae01b912105550a566bf82950965106e5a9905f05a10cb61368135134908ee11d832c82ab1a7c0aa43238de6158434385c10bee0c8c3fd44079eba435c84a417184ae36c205cc17101710f9615c843106d50ade15b833b07510ab6317868b0c4d02ee05d85d3055a1b7a1b5c1d700d61bac19f91a301c90c5e37486e314ad0b3e12c8406852f13f4079428f9a220c64306854e84d7317c635826b18b907d629c857e83d72444823416399960b3c40340b781d61c6407d40699c261c646b34027802e009c27e823f048201a48438939141205d452280b19ae218dc70c4069802e154481e802709fa08fc039824100d201d4504828f018e16bc05888b5052e208203ac621107d01a603480271456257c51383e5141e13f41208027047e0a8a02cce131ace387471084690e3100ae38c8b34804f009c62791bf221e00ac27e4027804e13f420d910f237e00ae11f8241002e154481e816304262264103402789fa005c01386090b01009e27e807300563fd40138075016e039c04e81e709f6065425586d90bfd00ae2bd81e709fa090411f80e7062e00ac00b85270d861b241b580ff11523fcc0f5402b83ce13f411f81f508a6121c073802100e6133c1cf893914e21b4402c802b0955133e243801710d9121e00b858f0c12114c010855103ce3e3412c445380ea197c2c0808f17ed058e0f380170b1e01d41208551090e058c07384ab08a609e42be808f0e2d114e00b858f047e090441c8163802e1544243910f094610dc0158261082a0f6c229402b8946039c0f3910f002e163c0398075048218242a8823f2216023c5998c01005602dc49c8163062e13ec5228848890f079c5fb8f8d13ce36c222cc6c710190e8e22e80a4862712cc18587ae861f226c03b42ff921e28ac32d8a26855700dc0fd428d8a9e1d8460042158f2e22320f7c8ed055224d20bdc90b12360aa447441778c020ed2098d1c7149904be84385e7061d043e6e687a51bf1034e2848888807b00f407740c183ce3f1a01ec7bd136a00f445181e30a3208f4097403d807a03ba058c0c7210e22f201ec0c109a6005c2a88ff5013a043c11e8321026240f41a389b50f7a060405880c7210e204428c86b5081a07340bb8119049622cc01e80d282ef005c10a82ab02f61f32058cfb1016104c611e901f03ce04be7fa831311323092060c10f002e154481e8ff5047a0c844da8785164204bc1a380c11022282408c40c18d5e26d43c28439233e10340608489095a1244098412f8f7a26d400b855111523fd40f3901f21be0c4c7b886c50d86133c097845923ed04be22c84aa821f03bc11e8221021e3fd419080170c1212bc25688a9037a0d1c0a087491b5a06040bb812f071a202c285412f895a1d2432484af08b60db400b838f129a0d548cf81310922122426984f3110605d433f889f085a04bc45f4131802e25842608a09082a04c20bbc39107320b04336410f83ce407c2438ff5002e18242a883471ee229040bb84ab0e922ca40878e030cda0bfc1cc417783ce128c7e3839117b20e648038489015a02ac33685b90b9e042445780c513ce1eda098c0170d5222c4515412f930a2a641d1811302ed034e00b80d3134a21ac4af89ff14520e8c37785d30eea1de43b88c810e3a1c9c3a881af026204bc67281ef051922fe4e2842d138522ce1bd88b2917b023c83848b3944e10b45144307860e0cb2458c01712be28a40ec85f50745025e18480970395229655585b5154d221e00b8a088f9b002c3e64495892a221a33fcfc1154119f633e867f1ca919ee728867b1ca5226600b817512721aa210ac00b002e0852354c00b23c628a22f4c6c70d9a1aa2074c35501d105c60b885e8912f155c7e190a08fff22a488046f98df23ce23e6cc95135d16c62d88ec48c4f1ffc2594533860222620bbd06d02ed135635386270d5d0d7e29984d4812f025c1af88970f99128621d84a0913f10544464889a0c6101a408d08710d90fe640883f88ebb1d741d140df835e037a1ecca2b144e257c1ec8a0e88ab11545b442d985b233da433c20b210d21965ef88b3185921564328488909705d407a839f096507ae1c881ea824f2bdc093470199f61c046b448179112205a315c0b5008e212a2bcc7a30af108ce1a687d482ab159431540f7846603dc0aa44e589ca24da1a4cc57199a035c7254127808e049a10fc349043d0bc66b88e2705e2340a1e9c3d3126110064338401113d20063ea8cbc84d3002c134432780160c9a0c0c80103d904060808180908f1bd474945178756145a328c6c30ca109be27a826e86cf09d41b342958b520a5230cc1f7108d0d5e0fa861885670d5c15940678a86019a243c575090d1ffe36288b08e2f1ffc12c43fb8d2e0fea03dc01700f51b7e21887168ca31b3442a427f84fe35aa213c919084e245c2158a2e84ff388c13f8c9c83431b7c0d045d5823e0474015438980160e24716412d825a1752200c0dd01b62f521b2c3650ca10d7678a8a2885431694604904283230644150432b922e0ae452642ef86ba389a164c8a51b7d)) (q (ReplayFast.packedGroup 6 0x160c03280d300be153c1ab83530b46403c0e681110122047c08e88ad1f3e056c2b683d312be289c109831721a907360698017002a157c2c1806500be073439c861106a63fcc44a42098c22005c00a85830abe153c2d185f900f63e7c0df81b906e20d020e6c017002a157c2c1854f01a6443424081cd00f606fc0dc819c839b157c78780130bee17e403f870f1172205a02fc017002a157c2c1806501a617dc2fc8545169223d42f280cd07fe0e3402f825b1f3e082416e910d1e1e412400781cc841302442b683d880bf17dc2fc8017002a0d0425e874100be12441e78799037e06e42ea839283531b040d441cd802e160c2af80d30bee17e40e680b5221a027400b80150a9e12bc10485d50db107360698017002a073410d81a30baa12ba10dc0d3095e073400b80150b06157c2a788f5043610ec22382cf09410b7639c86588437034c25641cd802e00542c1855f0a9e034c0e6821b05ba111c25642dd81a612b400b80150b06157c2a785f70bf210ec25081a9059f0f542e582678bee1cc41ff84bc8437073400b80150b06157c06985f70bf2129421d854d071d07362c1855f0bf2038c2e580cd802e005411a80cc81c712bc069d045002e02d42fb85f90a4e005c00a855f0b0641140dd80d3095607340d9821b01c6169413687628437157c03241cd8bf2149c0dd80d30b0641142fb8017002a12ac0d9839883870d1c65e40d3a08a005c00a85f90a4e06ec0e186cb01a6086c21c8635039a160c2af8b49016a0d5c136821314be28aa10dc363108d034e2fc8527037606d482285830abe17dc00b801506da0e642e0835304361b6c1a38eff04ce0b3c06980111e1e1962133c017208a02d42fc852703723c8c3c481fd10062242104d10d01f619620e1c55f002e00542c185f90a4e06ec2fb8065096506a61dd81c31ed905de2c1855f002e00542a7835302ed05ce0d189a482b72eec2fb85f9002e00540b9836302b5013e027885282e72eec2fb85f9076e056e7688c1b02b62eec6d782e105da0bcc7348e891d46040c3ea83590595056e5dd87990db63b4473482e11b5d048e24284af0352049207dc0b5012311fc07d8091202641142e4409181f6011c059847f000e46540c9848501221d3c00f843d1f3e048c1a68824824711fc242801f0e9e1bcc3b382dc812303ec02380b30122001c31581c5232a064c2428b490b9202647cf812302b62092091c0070c5603ec3969091113903ee02380b32326024423f80070c5607148ca81890326121424180fb208a02647cf82dd06c20824188810c81f712140c98047232a001c31580fb094605047c0836105b903ee2428193219a011c003862b038a46540f6847f031241840be8531095a149c0b986c30d8e0c348c684c901ea048c07d4173a19a28f41eb82671459048e3e4867d0cf503ee2e28a2d14ce416c53740b7832a1aba003c3ef013a3c64003812301f602dc5bd82e116c902de3cd8123016e3c6404e800702e502de78c80eb0432027407d812315ba0dbc39b87870016011c05b83a308b611a45ab8bc68433088427e85048247048c36786c9073e13f478c82190b1d048e56e81fd21fa0f7424290fd0ac22b740fe86d3008e090c091830f095e404c88a43dd804e090a091c0470246009c04343d787c639ec73b86791cf10f2e005883d19420a0c728404587ce011452843638aca0c8c439433d948a15843058624861330042b7819a85c71c4c0a8429581260a5215bc0852205056e0ad836106c50ad601e834a84771b6c11d429390a20ff2111c6c50616205a104c755011e0c241b041ef8dd60cf415a83ca83ab01bc0ec86ef211e0ada097c39f0ad503763358590819b019435585ca80cb1684149404f8f3a215c3fc400980ca30c4735804f1e320022032c67f0012009c0218e6b07b6413473240099b0e345c0048c31004e40941758e5a801339ac004804f87c2398a004c8811c1e00246e18d870016088c02787191cc5013e0328d17221e013c73385630012370c6c382231cd63fdc7878ca9001e14a42018fb0809f00246e18c31009e39ac06e85631b0e088c0058b8b1fee32a40778015088239bc2ab85ed214209f439780010a5a1cec0b581ef041101967358e6507b6398c1ef910f186101462ab800b09de0dba004c6e3186201946548e0f1b0e08c4004875b019a398c2b180d71e260f040078d1705d6396c11e8879202a17ac14482ba8013033473185631c1e019465486e31862035c6c382310e0a0024732805110f63c6468b81450d1100263cf870b019a398c707806519521b8c61880d71b0e08c400581f3171642642018e6b0a52399c2208e6f215e2e1c2f680090e6610d42ca87d30b760e140ea40cd8dc61ad461840658dd20b8c5c583dd1cca426403285bf047a406c7828471019a0a7435884cb025e22dc2c7406587ba3994032857707ae383c0058e5b1e7247ea171c6df05c50f761ee86948dbf1b7c374cc310dc708fc27e46df9e32398c35ac3e11cd51a567fa8e628d1346d472d44bb89762e2233fd10f1cc50cbe3798138817f202c59480be820f0cbc409810680c301843ce46238016274a2e6c56108fa17343114677834a12ca32dd0130c6f13fc25746278c1a4022310d0cd202612ba304ceff0cee30da300c02701dd173e36288328b9b1a5434487990ff508661ce90fd0432) (ReplayFast.packedGroup 6 0x4bc7c083e1004e2f92097cd27023221f42e441199a4233ec07a813907c20f6c5f2823f152e348a075c00702c1037e03587210e2a037c84d40e789be19743b987e51f4d038e2218526819b00dc2ab841a8107075c7c7909a8057005c01585510fd100ae0738229082a3fd41f08260800f00ac0e481bb019a03ac04180f1000e1b5c89680e3110e1d0421e8f4f1fed038e066802b0902038c5a140eb80561b240dd912e810704bc04140cd9e7a00aa041c1191e3200ae0158add03fa2264097402b810600ac075839b073e2da45ad913716e2410c885825716f22bd42c98555050a086459882ab070a225a041c083048a00ac56e81bb03820e7c36c80cd013a066c4d287c302d5020e122802b01d6001c10c80cd02f22cc457a850d01061cdc385904f02d20aea0bccadd073e1f0a0b5c16b161d00ae01581c7073e1b6404e8831048603d456e81fd039201040bc42438db20274418839f01ea1b5c36485fa838f00ac08ccb0f023245945bd82f7166104665b282df166100ae015839f0376071c1218b7902322d6c0038af501d62cc42ae821900720d9c0fd87370e16103c0b48aee848703ac0158b310aba08640038af500720d9c0fd811107360e7c0e88b5b226e2dc48928b7283a3157401c81fb0e6e1e1c7ce87330fa61c2c397874518960744207402b8016001c4188add03fa07240bc8219000e20c40758add03fa43f4121839d090e3bfc22d802a83a307447a39171167e103c16884e70dc22a5439290da80df11f43b2406d80da01bc47642bb87360d945b4416b82d62da2159c02f16fd0ac623d83c4855318340fb85610e3618b20a7c007029d0a560e482948513001c315427f8082162a13ac3f102f106a637a81a884d31bdc79342238da2088a0fac3b903e9099e367865084cb005c42e42638ce20aca117cf690f2908ae261864684371a5c3b5421583c616b2104c4d71b6107fe0c28a5c83430c040d041cd8a8a22ea0e1c36d05b506ce2b287928353199c6fb4185808217ea0bbc44f094d05861fe825882b7095c12d82b107f9055600b8f9e828f00f41a141198b4a2cb43d440d7818a145a069cf81005102ce1548a14814707641be8fc5028d02463728aa88103178c2ba841680a301440488d3480a3028c0288ff50102350c0778f808147158c787800f077a028c69c85751e89028e0288bef07be350a040c05117de342c0698c6d01ae00bc00580b31a9617ac6738231103e42bc39b87330e161d6415d828906a2312c051859319ea020412c40d381223fd469a40b39a1602cc110805117de08ac3fb8cec8167342c02086228123350c1f0805117dd022611084fc80a3339c27e910f1a6a350c02891bf07b634e2028c0511a96010411f90871a16009c07a4051847e421c8878d351a1633b41b787330fa6002c2ae8d430bda01448a88d3d0b5e33d2004c2d3001101ee49a88ed09d624b2022c1a30659010600b8045011201048de8045008211f40448017104e46042c1855f002a02d40328b4909f601ec08c404181120274022872b002e209c36c91810b06157c2fb85f9002a12bc25585250366024413280b50166172c24b8649030a01042d2904b1dfe0d1c2e283a081231d5424d82648113011400b808901220e7456e81fd01a60d1c12140d3810e12d2048c045011211fc2af85f70bf2024408182650d6e205a048c5f70bf20114044847f02aa160c2af8017002a02442a7835706a60994069815b095619240e1415b832e0e5a069cf1b04c63d2a048c045011211fc2558017002a160c2fb81b316910226022872b0abe0224048800b0e7a44ac13f40918112034c022872b0bee17e404887990db6169a044c045011205dc0b0409181a601142fb85f9002e056c048417780163e4c6308c7105ee32920b0c1610112034c022872b0bee17e4110815b0ea61e6436d885b0e32152a0b0c089008a31f4633816105ee3e54666408981a601142fb85f9002e0224048c55f01220584352822f121e28ac516861f00fe40941a441619f260462048c56d22560b0a044c0d3008a160c2af85f70bf2005c00a8161001609947c980910a9e0d5c2d182690e223cdc3bf878d05ee35bc6aa8089080a210c6b6416181a617dc2fc801702b61e6436d890f01b602ba0adc0450b06157c2fb85f9002e00542a78265121e168c3d3882d092e0d02096c7a7121d034e022872b1f26005c0699025002e04bc42240e3963e0bdc5df40d3873a3bfc5898b3505ee2e62066c00b08a9017e1a3810c808b017c008855f1e1e006406985830bf2088400b8015019a056c096854f06ae0d4c2d183f702c20ed407187a30c6a05dc022856d05de022c41486b0808b011410a4177801628b4515861f05fd04b62fb8017002a160c0668b4901a607fc071c39f0ad62dca066c017002a157c2c1806500be0044010801901a617dc7cf807b087a224c5a4864104ea289c217890e80bf034c2c1855f0bee17e400b801500be0194071812d0a8a2d24066836d02ee0ffc0d48f9f04ce1d041a0843b10b106a600b80b502b60e940058c9f1d76213a0bbc5f90abe160c096854501c6034c2fb8017002a06a2096c0e3002e017c05a80150abe160c03280d30a9e0d5c1a985a300f6056c2b683b502ee26948038479072a04b203dc07b03920822048c00b06ce1b6c057405f81a612bc00b80150abe)))) (q (q (q (ReplayFast.packedGroup 6 0x184809818502ea176c7cf863280e3206c6b8406180ae188402b802500e600540cb86bb00ae065c5ff818b071a01d4039901300c215440ad40619b62030a02bc02500820a62027c057212500961a58025054e0214012807309fa14e2012c025009e0d2c0308071071a064c0c5817f0486024c0b5849b01621bec49d83150525024e038838d009e00940c9834b0162024c37d40718696013c03980b7038a0a2403840b7809e01cc05b8047031203ec0e740b7869601c64f882ae80c3404c0308637003d0186012834b009e01cc809838d0326018403880b193e20e2a038c4fd0b3e1b44005837703e24754843822d096e02c2030c00b21161fb40b340258696013c03980250bd2173c03081730cc619a44004061865e1f62012c04f00ea01cc33a8169071a01c4012832f054e359c7108e1f193200dc2ad80cd1ba63ea470b82b71e3d009603882a700e6013c03a838d032e25e40388bff05361a9c05b817f0316404c0b48bff12f203c40e2831b004a120c2574025810a13f46b3805900c20092078c0ff053a1bfc3c584211c4238742348e12816f065c0c58fa9052a35fc07f801120ba0a9c37f80850a3901c6027807513e22082027c71f00e604e40ba878b00e20e3400a804f02720cbc420404f8562013a038c62100e2041c27e8073002a04e40ba832f221a17042e181ed069602dc08640718c4201cc0d187cf0d1a1a64083813902ea09d42e085c300e20b1a061c15106a102de3018160815b21843a390ee80e701cc3004075832602da039c0f1015a005c03980f300ea197c06181c51e263ec40f18017202612bc13d84ff20c20474118889481e3078c07840758a9214ec1d585c700ea21a2079c1e3018e03c601380f280e7078c00b901301e20d4c063829701e63f4c0a78183033201cc06380ab015a078c2c0819b021222d40958358829f01cc06380ab015a078c180814f02ae066c3c288b509ee0d667b784c10a7a44721a9d013110d03c607880c7110d0d36350838d069a0d4c8098f8086a7091c6b887d50c2d0d460428522869f460423f804c845317dc0c2822886931b0c3799176868b03ec0934343892212aa09fc105008e3fac3c1817d031219b432f813f02d50cb62b0894685ff0bfc2e44325802241ba006c08500190c8e0ba8184863f174421187e2862f1de43e287e68627002c19843118de60a1217fc6a106020bfa07ecd4d1ae631c46b78d6501fa2fd2138c4670622341422f805084d705d414e80f4841f09ac138828319a9045610781148623119c230846d1c9d0c3e2b6916b107d051e47b89bb08562712003c007028d056e003815a8553001c154430d800e1932149c00705250ad600382b485ff001c1b142e7800e1a12156c00705590b76003867685b7001c2e642d1800e0c8a030c00700c10b3e0038324807b001c01e428d800e0a32161c0070625025e00380968477001c11d40e9800e03a215dc0070929093e003824e8567001c2bc42b1800e22aa155c0070c29057e003815e8457001c115429b800e1d9a142c0071039086e003821a84af001c3254253800e191a128c0071009061e0038186842b001c10a424d800e1ac2124c00704a5090e00387308463001c1fd41bd800e06f2114c0071075060600381808433001c29b4063800e018a0fcc0070c7107ce003871a83af001c3c841cf800e1dba0e5c0070ed107260038756838f001c28c41c1800e1c0a084c007021106ee00386648337001c2ff4179800e184207fc00701fd05ce00384b282d7001c0e54161800e22820aac0070de6199c381414d800e005c00a8f570cca08d208cc46b023104a638c8cd6822b470428b40db82aa282205fc14f09f9021608a834702ea04a406d88670416226414f829b010a07140b0831f029a160c2c28f03165202fc1288bd6829b045409480db04162264005890f1456257c4338a1f064205320b0c1150252036c10588990016243c515895f10ce287c1908649029b053451141158016257c0ba812901b628ac08a8085145224e40fe820b0492283a08ac00b1456002c4af8017121e075c035800b12be04a406d86eb067e04547988a0f05ce288a097c431084624a2094c50f002e12e208bc1690226045c4bf408d811a407a06dc6a9002e15aa040c20d026a05ca038c1f30bca0d12002c7b901f1000e06d8d211fea036c6908c630006443c5f2400399ba02046968003215e33ea001c7370e1602046968d270f8e33c466e82831e9a00142ab8037224a349406c8003170e1ccc3e987350fae1c1439787a101b634842b1812900e20f7c0e78d230aea27ac2fe812f001e3c44158913308b611d469580511a52154c2a3843f0dce0bb450d412f81b6348487b90f9091634a4440843e825333741188cfa81b7036c5f286e301b62f9422481291a460f6c693412981b62f9421b82051dfe346208cc46900a1036e1f08d26810333ec0b080811a4d0216005835c81030204094811881031cac693800719f604bc8868c63221e2f9406d856700160c040778f9f080605e46928081010a0acc383878d07da0fac2c981f90a9e183c30986110b1208840b54179800e443c5f2830108820f7c691416b8a52337206dc12f221a318c67d8d2701b6159c1de824d11da128c1a7416184ca13ca097c12f1a4e04a66908cfb07c20f6c5f280410252348a097cd211a4e) (ReplayFast.packedGroup 6 0x24c0e2802b0e26072a049c0970e7d022e06b80c5060d01ce79f842880c307dc34180c70475017e1b2806080b31a5c351805f00e6437c02c8073002e2912039c6a10092007c1b6861b071e23943898213057a1c4c030c085134a257c089875d05f1017e350805f00c244141aa838d0d46101c34b86a121be0d1c77f8165134a0e94513814b145501868828355071a1a8c2038df50d2e1a841b6809d0092437c77f834704f2269400b81ab0226346c67c8d1d0bda02cc529405f8c1a01243518073220a0d5420386970d16007c030805f00ea024c0b1808a80bf1834165910506aa017c2b082c480bf018402486a300be44141aa84071bea007c0458ccb028e045c1a38eff041e3472045c08523f6269451283051441018630686a3220a37d4024836d003e07dc314808b0c4a1c4c03089a48117017c882860d05960084351868b0d2e07dc13181c10469017e30682cb003644141aa86a300e6012434b868b06da07dc04586290d0601d40428093215a148410f81b90a4e1eb4171808700bd024e24b82568117022c30686a30d2e07dc29381b90126158434140938d2e01d418182ac811744141aa80490d2e1a2c1b680850f5a0b8c2ed856105b901860ba806080e718342b484810c610186341890f1452287c21587811c8e05b46814049816a007e00f80490436007c024834b00e601840ba8139065e0a142b084810af50186024834b09fa018403989f10afa14e2030c049003e01cc00a86870d260b441554049803e024c05880490312011c24281ce809302c404980610116007c02486a100e602dc109804104d60ca205bc0b1012601843a7801f009201cc02085650d421a4c1358025039a171a058c093003e0124350869f00e60714144819e8127007c024869f0d42068c04986070aca12143184093803e404c4d5801f00921a1c349817300e60054337408b803e01242b286a10d3e01cc00a808b034609b42d280930c1a37d41ab85710365024e02485a5003e1a84343869300e6005480482a104b6024c0b986611031024e2d285650da2181c08a83568117002c00f80490aca1a840398015202601840458047243a02c40f68af7051207140a180b7093e1b4421d841f0b82024a058c01f009201cc2b286870d2602c405bc041049102c600a86430b820722049cee505dd022e030874f001601cc57b8049003e1a8408d802480c3007c02485650d2601cc00a87db0b4a4024306828c80b312b43248074801b00343944057801a1f2a024c04900c2016402b80732026034c479842f0791012600f9013089a0184024808b041a2084256849900e9022e00f901300ae0164039849d089a08bc3bc861b013a09744a280df132901d634b868b02e5018602c805700e6404c24e8213045e1de43e281512082203c2fa8a4c80b3015c03990130016054400f893d0426186c02c90410f821fac32a405980160caa02bc0490f1d012e10980688093016402b80e1009201cc809804b00c23b9441f40618da206ec2ee817080b3015c2b8801f0ac21b3436386d100b205340e44059803e015c02480590ac23b7a02cc459032602741b68175003e01cc8098af7111623ec4c980ad052229d454383791255015e024801f0ac2404c3518057031e065402c840d0095016600f8073002a291c2d483090c4e194a02bc6a3041a012a02ac28f1dfd012e4b48350809314ac00f403b8076097c6b5403b807e00ec67e40258e02070c16c8cd6803f196c0128073002a0154025804900e6007c07a83308097012c02b807500e6012400f806101ea404c7728e19107e084a025c0570d5e012c021818b02fe01cc00a8059010e032a02cc04f02d5012e02b807500e60094024801f00c203d4025801104423c4c51e882100b1012e02b86af031605fc00f8049004a093c0128049003e015c357897901160e3403a807317fe018407a822104aa024c104804b099d024e30c81da8117062c0bf82e70422093a030c02500e6005402ac0410d75007e02a8049004a018436886c717fe17742f0801f0126022c83e87bb041609dc11983188117018402481750bce177403990131dfe3b9470c406180aa00940458061016210247ab40b1811601840208024812719a45ee408b80aa0124012907f041625e40a4838d10a501860248073202601841b6838d1dfe42147728e1900161bc415c813080c3012403990131dfe1efc00581510fdd015601280550de617740c2405580c23bd402a804900e6404c77287ee80c313dc6238f610191015634e86a5032e0e34024807320263d6c8428418809301cc8098061016e0e34049808b210a012434e86911dca02c40ba82c30e1d012604580b7071a421402a809300920184012807320262ffc061819d037e477414e820b01d2217a061c1b91ba20a7a058c0610c65022e0398093016e03d402a838d00920184809863302a216747724055812602dc1c6806100e6404c02a868f0d361b440584055812602dc34780730d36212c1a6404980c201cc04980b7071a0664061808b019a202c0688049122640e402a404980921222068c0b7071a033440580c30332024c030807320260344285880b04e210cc31940d181160122066c061015e030c049806100e6404c00580f501a2109c38740c3816e404c5e0824c816f024c03080732026229a058c2c31109024e01280730de6)) (q (ReplayFast.packedGroup 6 0xe8c042845b10fe0d0c7274045801e01140428e52808b17ac11080010a1a1ccc3e980310b6e1c62018c041001e00c40428e5080630884000850d0e6e1e1c01f802100620104000800f0b0a160c1108017002a395402881750e32116c22e84af1dae1bdc022403184420004007801100821c3438c4001801e004400e82210062012c02a808b010a38dc6b58c23193a155c0b6800101b238ca045c0110082022a02ac08500a9025e007802300b209fa02ac0310022144402a805b802e012202ac11100460a2a025c0310022010400b800b064e098457b8d6b1c720a0471181110496147c14540318022010400b804b0062002c193826119fa011c8ca404b802202146b54031801e004400e8041006209a402a804b0246016c045c0851c710116082804480b716c411085eb01162c9c0fd872f0e661d143e9805b1e3a150202dc5eb012e021402d40979c6e043c660408b802e04dc0428e3b05e6388a02ac01100a900c604580850061024e00b80fb095d00c6008801d0082088467e8e391846155c01884ad095e07ec091848b08b611e43978e3b1c6a1e8487a82f31c120efc711408b801e004402082210bd6021471b8cfd1c723274850873302461f4c02dc5471c7501560428cfc8033002c38c400f810a004400e8c250082003c2c180170032016c3798f2700a9016e2c180410022003c00e805b212211f423f808b0126025c2088187020d025e00b809908fa11fc00a8331020e0d1c1a783910582032a049c47f08fa02ba045c01708e642fc84880190bb6140c27a83cd0a0e07a425f816a80b7160c020800f00b6006613491ea801f12bc00886f7003218bc02083230a4a09a400e8583002e01846128fb107a2124410c800f0202254c4958079884a29d200cc041002212bc37b832304d2007400b801f003233847d88c248033004425786f7064601041348061002e06147ad801d184a3ec400c8a051b6204b2022c22b04a6075c40a8493098d00ee72a82f71aed004678c8ff51e7a01e41d784f11e26004401d8041217e20bc00b80150d76016c37b84c51af60c8c2fd8a050732011202dc01700ab3e7c030403b808242fc00b80150d760074134803b00aa016c4c28aa306722a9202dc42f00c101561e9907b009f23dc2728930807709a400b8401126202147298d0705ea3f0200ec041105e08fc1208017003a0c74108804f1b5200ea00ec241003a015402d82c6803b005c043801d0103010c849807f85ce048200ec01709a20db402a8241008201fc040808b002e00740bd4081808220fc12091fb1c3101fe00b800b02f601fc00ec081003a10942178a3304d2293a040c425085e28441348a128077443c02082210bd6021401d80930102327471c8d6b04fa01542cb8599206e254c71884bb1bad0206042846f010201546bc408185d60202049c03b010a022c8878041044217ac67e8d0919ae318413e805503a2165c81b895319de12ec680403ba21e021401d808101160884049812919f9024e042910f01260bac6b54093810a08fc02082210bd61c646bb820101aa35bc1748d548117443c11f82410082002c04588211b620afc19382e900aa12a479b877f05d61e346388d6f1aee2d1420191bf1ada0f6c0304035806a35cc16a87b51ac9022e00b86ec810309040428cf91ace0bdc02a8e2080b7443c1208085002e010c040807700b6081a040c04104820202030c085011601841208e190c8a0104040c82f002e0202045c085008239246b885850b06088400b80150bd63fd41e08f3d193e340c22d827d214214bc2c985970b321cbc2a78e431bb61e845c484b1089603e47224061810a35c40208017011619cc41f9195008e0184319408b810a309c0208e491ae2161411080170bd622344678c2508b6165c2cc8e431bb63c7413484a50922223c04282210782024c446808b184a116c1a18e44812739246b88281107e04dc713408b9c66223423181231c95020684982111dfd012e78c823f0082005c02580fb095e09a484c8c250dee0c8a025c0850082012c257826921323c6411f8c2480973c642c291b5047e0104042804b00ce0c9c034c3e1107d012e22d82210095019e00587f480c301042c1882f1ae2340c15486dc80ab019c02a804100c2121423e80170dda0214040405587861124030845b00ce0884020801709a2022c03486f700a9022e8b084490546005c2688eff00ce0104110806108b611241e18069904202140344067878611242b0857a80c30d7c3178061008212bc13491bf0ac206942c18017002a15840f981bb0c16038c0db845280c312bc37b8017002a15840c283230c4a18bc30686a3090e009202ad1610892158403086d10bb2175c02a4061830a13f202fc35b1ae100ae188862e8043156480240138ac2017c3068669059a008400981f70bde00ac0f381b9004e019a02fc0610d8a017c01581e7036e18343188477055212b42ba882280c3016402f806f0d59017e01581b7036a016430681f70d261a1c132810b06d20c2c45c880b056612840f384ac8057016400b860d011600ac349868704ca01840af88b9002e171a015c059005601bc22c402b80561cfc306801704761bd4318832d243100ae0df802b00b2024c7d5801f134a074c19082bd0c36017a049c1c50c1a022c0fb80eb0a7a0d1c18581f2805718340458059081a) (ReplayFast.packedGroup 6 0x2c44bf80ad2026004405984d309ba260c0d485b310fa00744c3808512be00441c0831f12fa30143bb87df0ee61d3437788ed086202742f982451ec225c2059c95f003a261c8098011180a1de41c08085016623b4218809f035902ce80980110166054c15289828167257c00e89872026004460287790e4e074c1c3897e816326141d8806e815b186c4af801d130e02141bd80a52026004480187750fd6262451e8654814b257c1bd801d130e02144c283170e9502660088125013101f64c48a3d2189007600b88ed010a01f44c2801d0fa101f600089f1015a005c47681dd010a262410187790e2a1dd43a1895500fa022c052823912e207f43be800100aa15fa056c01711da0774042898904061de438a87750fd61d0c00089550dee022c05e823912fa07f42ed913d002207bc05486350c7625d40b98f5f13021d24333897b057a07ac4c540a58ef21c543ba874312aa005c4768085011602f411c897d03fa064204ec381013e0a1a04cc1170055010679e80410035014e2788f1900a5025e06d80a71f0100e6042813500710246042801b0ace01041de408d8722007c1c7408983fe3092017c3a71ffa0242004c16700120b5c6bc4013847a00f401883470c7e004c8674025804a2c9c5fe802f18f101fe0428c1e80ef04bc53e8425126501c67c083411f3d01be00f801080db406c819841c8047021400dc02300da392c23b8d710036340c17882df0c5e0164705406d80e2006e78c802308f2006c25584911849008e037806d1c9612140118d0280db01bc6b8806d0906206a036cd710c3601bc30b801b184e35c41768e191c66186c22d824710e2040c1df82670446327c077807f1c9201b403b407f82f206f2037c06f1ae2185c03782471c8a01bc7258f191c66118c00d8089036201fc11085bd01ed02267258f191c66118c0d8801b01723c6403fce331ae21c644388325061d01de141871880df01dc72281231a0611942308e331c8e15a47ca806f0386389a03bc01b00ee023405c407780ee048c68140778222025c2b48d7105be1d94705401b8036022403b807f0c66025e7198d711a060bc416f8e0b0c1a01647cb89cb0e3220fc8fa867280ff006c68180771c6611bc72591351f2a0bc203bc01b1a0635c41e182248037009c02180772282121400d804300fe21c2011c16f1ae2044417882df1c16016401140958df21c8c10240458abe0112049cd7705c23832034c069236102362bb8030811701b4284895480f707040224069a2ba163a033c0010695018608186fe80ab3cf4020c0850082005c02a80db094601ec212851480ab010423d84750092176c8ef841d00aa06fc26686cb038a01244d44055809201042ed841d06820254025c53d0a6a0112020c04b00823e02025c0410092036c05386d11fea012443a89a88083021423d80490946015403090df01821b1c0538f5900960104211897d14fe1acc53b406189460214025843100f5016e218890e80ab120c23d8ff5009207942ef83b3010a45f4097804a80a702141984051925a10bc548404b89462a4c4c384eb154d01262b18575008900261768008808b16340008586808301042118999157e13ac55d4041931a2acc2758aae8073068c00840358aea00c2019c6c102e500c620980011f7500ae0428cf8804b00e4019803f17950086110858e803b00044f8401983c64184180866d0346047c0d040119296271c00889bf010a13aa008c9c7066e271c00889c3010a43143e888bf002e23da008c9c70dd600444db8649028202144a581d9067e0ea43ba8743003a005c47b806b0042267400c82388043007437b801711ee271c4a5808506d610944dd85db0309007604289c712960cfc37581d9075200444db89c507ca17d447b8f5903ce02344e389c512960cfc00889b70c920504042899d03aa00660fe86be8023252c4e3833300222714042863d0cae1fc43bd87f28023271c375801711ee0214839400f8dc21f743fe8450800b040c8a140018442010400e8011001e00040228019000a00940108017002a0214018871908b602b419e802a804b002c15f83cb041a019c6d8882105d605146bb8c7102da00d2002c01900820014000801d00d2019a002c0250042025c11e8019008a00040078011003a01041108017002a17ac0158175067a02b400240258042025c11e8001008a0064007801d008208842f5845b08ee001638c81f5010a35d46bb8cd71aca35cc3f080fd01aa18143bf8d550f42001200cc02100020884025805b0c5e116c38c802100b6272c00c8097047a01140078041002e002c01280b500c2411406d90871e4e2ccc1a44019802e0124025801905d60b7c0228021000200742c28be907f20f8461740198096011401080010b0a088402d862f17d2116c00c8cf905a633da025c011003a021402f4045824600860078041002e008400580450796115c6ba8e511ca60a047148beb05ee341a022c0210082000400e8061008a0f8403340458022003c010800b00c201140008221002e02d40f690450126046405285b90efe0cc442a84890e7608f417e90f90592014c36a40458042002c018c011003a017a010c5eb008200740008031008a02145fa8d771af200cc2a38f3f00410116018800f010a35d2018c0310442000428687330fa61cdc3c38011003a17ac02287190a8e))) (q (q (ReplayFast.packedGroup 6 0x38ec19880290482005461640298002163a010c0730042021478c800500bd00860008038800f112400c8069000b009400380310c360bb41798021179e077c64c8c9b00c2102c64e8ca108d200a438c8c89044e001464240219e3200c400382f30c3600942ab801b004200b401e887707c2375c37e8e2322c638c201ed0a10e6e1e1c61180510a02102c614402180020082018c123185a3c6400a8e3a800f0094141803509520bb40ef8007218d00966bb8025007a121472a803118560bcc03a8e2a807b00f472a8123004900f60188c2b004a010c8378092800f001c01dc20d0e260232003c007008e21bc864840c8063005471c8f19004b342401a803a802b0f8400d400180ce008c00a8001007a00c40678024806300f4029402580da003403f833b13da109402d401580ce00f400a8001054e01ac03f401580ce00f40188001004a005404d8f1d0b363ea42d780490aea0434026804f00ba056479c4015806200546d84031800213f403380851fea04342bb8031007d00b62ab802c80e328a4218803280a7014c0864025802a0092034c0071145018e0318068809700541f4402580ce000427e8f19006a17ac025845b08fe01c403689f1004a16ac61d8c3d186a01e461c407180e2012e00084fd1e3204342bb804b095612bc37b8819024a4504859821d07fe0252009c0850025019600f806480df02140328067002601bc0038ff5033200d481b8183031a003c2518251184901e633c882a8027004c03e40778026462a03ac01300ed00be009802e80e7004c1a24071802603ea036c013011501ae009890c80d3004c8494065802602d202dc01311fd015e009891c8067004c4874027926e004e0098a3d00a600cc0118085004e20da01fc0090fb100a601f867908d200a2028c085184100ce0428e12805301cc3f040178b92005600b80150032024401986f70abe000403d84fd00520192019c033002e008c03a801501b602041394033804601d406d85db002e01c406e80150102170c3798667006500f600084fc807300640344037801a044c008400986620efc0044035806e00d4009c0170b1e009c3de8012806b00dc00b80310ae2009c2a1804b0a7e0b6c01a87ff0c7e005c278887d012e12b46288608806f0144018853f109a00dc01885710a86012c29f82db016a00e201bc031003e18fa016c0370e1100a62bb810c80330d2c000801901060d2c0138087007900662af8019010e0d2a00cc01900520d2a00cc0190b92404c05a802d0d3e048c01c402d8b92006480980b521e200b400d826d00b628a2016d0f104d6172480990f100321bd418083e900ca211c2e381bf0a66073443140198b92171c8788c8b0dea1a942d1887d0a4e06e41358741003100a6013803c801f00b4544806d125610c43778085001a01ac007801100520c8407281af00ad00a6006800f066a0262007c02920262a34036892b005a2a240428335001d01b60148023005a2a242118a75004e407a014c00d066a00a2016c00100d900a60428a87005200b41d6406d810a006c2c78017125601e4036858f013a02142ed8269012213f4044409d802e16e2036c58f1516021400b86f712562a1c099837280bb08dc10b805d00d9021e00082fe80df009c8c986e3013a0a64025808704b236c40374087a10e021a04ec0270dd9021e042801881073e0401140818a6a15142d187aa80df01bc0064077810e020203ac57500890146018863f0ae615c403a4007800e01442554007800e03ea00cc0770035001e2428193060206540be8019015602fc0c0813d000d01460c983010246014407d80ab017e0ad2028c12303260c040ca817d0312011c837812700a204fc05580bf02d600f406284db000d01f67c0801a80df28a448789ff017628aa031c2e7101101460db805080af0cd40514051838a0b3a016c02d002e015c28d80db00a2057403780a7091a0fd47e981e300c6134c253830d018e04ec10a807c80df146c2698057005a01440ae86cd20f605dc037407d83c607e4076406f83c6036c06382bb061901460168017085a1db2016c0570a36036c2698f81005a01442dc84e300dd014633385db210601441f9801502aa08d2028c6f30d4e08a4355402d885e00b2027d11d01420432016c51b01b63e040278057126e1384495802d00a2078449a402d8bb6111486186cb0d8607fc01640578a3601f402b842f002e0f4a03ec083002e10b403e8a9a810710bc497807d89b201ba02bc51b085a3e82017c09f126616d449b401d914a28aa007c43100d629540d78082801b003c042800d00fa2612007c00d130a00742168986801b02744c5801d130e257c2da800d12fe1b8404283831312187400787eb0c9e1ae435e85f10d010036011809d131600744c388350862108c476897d03ce031c052801109f6128c86f89810d861b1c246841d078e02840178b89001a0db41ba90b112f500be0ae907b04de071c03184790cda4122006c9890c7600744c3809d13161b840428983032219744b8800d0ba61ecc02b848f0ee2069c01740a5803a261c21888ed1312108c4be80c7013a262c0429047070a1dd407387b10fd6260c27690df0d8a1b1c251841d015226041e380a112ea18ec289848f0642305a04ec95f003a261c0529013002230143ba87eb013a128c4c48981147a144a04ec95f12fe) (ReplayFast.packedGroup 3 0x12a2009c00b0081000e001801f006d000e0098019001600ac00d8cd705a60b9467b80590005006e18980198032004c03282be8027007c79480130249005601a801b0042015400a4001800201c2006c001005d001e0008013002e001c0058025003a001c009801700160cdc006861f1c4200a41c4400d8002004c554802707ca0032014c06f0c3e12a2003c085000228a40098017004a001c00e83371c42187c02b83e512d9001e0008013002e009400e8001002628b430f8029064228a401984e90eea1d7c1bf8111000e0bea009c0010026007c37a84f909aa012c0224015805a092c00a8864805b112419840298082)) (q (ReplayFast.packedGroup 2 0x1c002840d011e01dc0064007806a002c002800900de00160058035000a00ec00380ae800b00d425480130016009430d8004800f000c7f48006801b002c00a4007800e003a002c0190b66006c00c845b0b66000c10680630b66002c1068327000a11a463883cb001a065c008401b857e11bc19340198b66) (ReplayFast.packedGroup 0 0x30002008a001c003002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26501 : (runProg 6 (evenMask 217) (s26501,get4 s26501 0) p26501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,(R Z5319 u86 86),Z927,Z927⟩,⟨Z1923,(R Z6756 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7472 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z4318,Z194,Z194⟩,⟨Z1094,(R (R Z5795 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u108 Z2176 108),(R Z6915 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3199,Z7650,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z437 65),Z4776,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,Z6087,Z1361,Z1361⟩,⟨(R Z2396 u102 102),(R Z7087 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3327⟩,⟨⟨Z704,(R (R (R Z5023 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨(R u32 Z1514 32),Z6406,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2636 113),(R Z7218 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R (R Z5383 u38 38) u86 86) u102 102),Z970,Z970⟩,⟨(R u36 Z2035 36),(R Z6795 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u26 Z2981 26),(R Z7511 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z269 u38 38),Z4498,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1181,(R (R Z5811 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2241,(R Z6955 u88 88),Z2241,Z2241⟩,⟨Z3221,Z7710,Z3221,Z3221⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4810,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,Z6146,Z1394,Z1394⟩,⟨(R Z2479 u44 44),Z7118,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3437⟩,⟨⟨Z721,(R Z5075 u86 86),Z721,Z721⟩,⟨(R u32 Z1617 32),Z6535,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2731 113),(R Z7247 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1016 116),(R Z5403 u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2108,Z6830,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z7538 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4634,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,Z5875,Z1273,Z1273⟩,⟨Z2331,Z6997,Z2331,Z2331⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7764,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4892 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z6203 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2532 113),(R Z7154 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3506⟩,⟨⟨(R u79 Z749 79),(R (R Z5160 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6651 u104 104),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2781,Z7321,Z2781,Z2781⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4262 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1078,(R (R Z5477 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2143,(R Z6887 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z7587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z375,(R Z4724 u124 124),Z375,Z375⟩,⟨(R u26 Z1297 26),Z5995,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2360,(R Z7044 u82 82),Z2360,Z2360⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z4944 u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z6310,Z1492,Z1492⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z7195 u82 82) u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3572⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5213 u38 38) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u36 Z1831 36),Z6735,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2847 127),(R Z7410 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z5324 u86 86),Z941,Z941⟩,⟨Z1989,(R Z6763 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R Z7491 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4348,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5799 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2187,(R Z6932 u88 88),Z2187,Z2187⟩,⟨Z3209,(R Z7669 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z447 65),(R Z4784 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z6103 u82 82),Z1370,Z1370⟩,⟨Z2401,(R Z7093 u88 88),Z2401,Z2401⟩,Z3375⟩,⟨⟨Z708,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z708,Z708⟩,⟨(R u26 Z1518 26),Z6442,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z7227 u82 82),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,(R (R (R Z5387 u38 38) u86 86) u102 102),Z975,Z975⟩,⟨Z2039,(R Z6802 u88 88),Z2039,Z2039⟩,⟨Z3008,(R Z7518 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4594 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u32 Z1190 32),(R (R Z5815 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6970,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3225,Z7729,Z3225,Z3225⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4868 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),Z6166,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2510 49),Z7122,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3458⟩,⟨⟨(R u15 Z730 15),(R Z5081 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6547,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2739 113),(R (R Z7258 u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4120 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1045,(R Z5408 u86 86),Z1045,Z1045⟩,⟨Z2113,(R Z6841 u104 104),Z2113,Z2113⟩,⟨(R u127 Z3063 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4678,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5931,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R Z7018 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7780 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4905 u76 76) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6218 u82 82),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2536 113),Z7169,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3525⟩,⟨⟨(R u79 Z754 79),(R (R Z5164 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),Z6671,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7352,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R (R (R Z4278 u38 38) u86 86) u102 102),Z141,Z141⟩,⟨Z1082,Z5489,Z1082,Z1082⟩,⟨Z2153,Z6895,Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R Z7614 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z390,(R (R Z4735 u76 76) u86 86),Z390,Z390⟩,⟨(R u26 Z1301 26),Z6026,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2369 u38 38),(R Z7054 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3270 63)⟩,⟨⟨Z671,(R (R Z4949 u76 76) u86 86),Z671,Z671⟩,⟨Z1497,(R Z6358 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2575 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5244,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1892 u38 38),Z6740,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,Z7432,Z2855,Z2855⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,(R Z5344 u86 86),Z951,Z951⟩,⟨Z2016,Z6778,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z7501 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4434 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5803 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u108 Z2217 108),Z6937,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3213,Z7683,Z3213,Z3213⟩⟩,⟨⟨Z459,(R Z4791 u86 86),Z459,Z459⟩,⟨Z1381,Z6118,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7098,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3394⟩,⟨⟨Z713,(R (R Z5040 u76 76) u124 124),Z713,Z713⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6455,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z7236 u82 82),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4072 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5394 u86 86),Z982,Z982⟩,⟨(R u36 Z2049 36),Z6817,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7523 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4604 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1196 32),Z5828,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2295,(R Z6975 u104 104),Z2295,Z2295⟩,⟨Z3229,Z7740,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4872 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1402,(R (R Z6178 u82 82) u88 88),Z1402,Z1402⟩,⟨(R u49 Z2524 49),Z7131,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨(R u15 Z737 15),(R (R Z5086 u86 86) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6566,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,(R (R Z7276 u82 82) u104 104),Z2750,Z2750⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4156 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z5414 u86 86),Z1064,Z1064⟩,⟨Z2122,Z6862,Z2122,Z2122⟩,⟨(R Z3093 u52 52),(R Z7562 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4694,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1289 26),Z5958,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2347,Z7033,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z7829 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4922 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1470 u31 31),Z6242,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2541,(R Z7177 u82 82),Z2541,Z2541⟩,Z3536⟩,⟨⟨(R u15 Z760 15),(R Z5196 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),Z6719,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7382 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3787⟩⟩,⟨⟨⟨Z162,(R Z4290 u86 86),Z162,Z162⟩,⟨Z1086,Z5688,Z1086,Z1086⟩,⟨(R Z2157 u44 44),(R (R Z6903 u82 82) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3165 127),Z7633,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4747 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1305 26),(R Z6034 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2378,Z7071,Z2378,Z2378⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z691,(R (R (R Z4957 u38 38) u76 76) u102 102),Z691,Z691⟩,⟨(R u32 Z1502 32),(R Z6370 u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5283 u38 38) u102 102) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z6748 u82 82),Z1897,Z1897⟩,⟨(R Z2881 u52 52),Z7442,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R Z5351 u86 86),Z965,Z965⟩,⟨(R Z2025 u104 104),Z6791,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R (R Z7505 u88 88) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R Z4462 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R (R Z5807 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6947 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3217,(R Z7690 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u26 Z478 26),(R Z4796 u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1389,Z6131,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7107,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3420⟩,⟨⟨Z717,(R Z5055 u76 76),Z717,Z717⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6490,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2707 49),(R Z7240 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4092 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u52 52),(R Z5399 u86 86),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2084,Z6825,Z2084,Z2084⟩,⟨(R u63 Z3023 63),(R Z7529 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4612 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u32 Z1202 32),Z5856,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2318,(R Z6985 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R Z7752 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1410 26),(R Z6194 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),Z7144,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨(R u79 Z744 79),(R (R Z5129 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z6599,Z1712,Z1712⟩,⟨(R Z2776 u38 38),(R Z7292 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4188,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z5441 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z6880,Z2135,Z2135⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7571 u104 104),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z366,(R Z4714 u124 124),Z366,Z366⟩,⟨(R u26 Z1293 26),(R Z5963 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2352,(R Z7040 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3262 127),Z7851,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4935 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1480,Z6291,Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R Z7191 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3547⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5204 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1817,(R Z6731 u82 82),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7402 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3826⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4302 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1090,(R (R Z5791 u38 38) u102 102),Z1090,Z1090⟩,⟨(R u108 Z2166 108),(R Z6907 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3194,Z7641,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),(R Z4768 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1311 26),Z6062,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2386,(R Z7083 u88 88),Z2386,Z2386⟩,Z3317⟩,⟨⟨Z695,(R (R Z4989 u76 76) u124 124),Z695,Z695⟩,⟨Z1510,(R Z6394 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u26 Z875 26),Z5307,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1918 u102 102),(R Z6752 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2896 116),Z7449,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R Z5320 u86 86),Z938,Z938⟩,⟨Z1977,(R (R Z6757 u82 82) u104 104),Z1977,Z1977⟩,⟨(R u49 Z2926 49),Z7488,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4320,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,(R (R Z5796 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u108 Z2177 108),(R Z6916 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3200,(R Z7653 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z440 65),Z4780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),Z6098,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2398 u102 102),(R (R Z7088 u88 88) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3328⟩,⟨⟨Z705,(R (R (R Z5024 u38 38) u76 76) u102 102),Z705,Z705⟩,⟨(R u32 Z1515 32),Z6410,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u116 Z2680 116),(R (R Z7220 u82 82) u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R (R Z5384 u38 38) u86 86) u102 102),Z971,Z971⟩,⟨(R u36 Z2036 36),(R Z6796 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u26 Z2984 26),(R Z7512 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z270 u38 38),Z4500,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 Z1184 32),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2269 108),(R Z6957 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3222,(R Z7714 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4829 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z6147,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u108 Z2492 108),Z7119,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3452⟩,⟨⟨Z722,(R Z5076 u86 86),Z722,Z722⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6539,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2732 113),(R (R Z7250 u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4112 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5404 u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2109,(R Z6832 u104 104),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4636,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z5879,Z1274,Z1274⟩,⟨Z2338,Z6999,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z7765,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4893,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6206 u82 82) u104 104),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z7157 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3510⟩,⟨⟨(R u79 Z750 79),(R (R Z5161 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),Z6659,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2790,Z7331,Z2790,Z2790⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4264 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1079,(R (R Z5478 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2144,Z6890,Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z7596,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z377,(R Z4732 u124 124),Z377,Z377⟩,⟨(R u26 Z1298 26),Z6007,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2361,(R (R Z7046 u82 82) u104 104),Z2361,Z2361⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z4946 u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z6347,Z1494,Z1494⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7200 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3575⟩,⟨⟨(R u79 Z786 79),Z5214,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6736,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u127 Z2849 127),Z7412,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,(R (R Z5325 u86 86) u124 124),Z948,Z948⟩,⟨Z2001,(R Z6765 u88 88),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R (R (R Z5800 u38 38) u102 102) u124 124),Z1130,Z1130⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,⟨Z3210,(R Z7671 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),(R Z4786 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z6106,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7094 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3378⟩,⟨⟨Z709,(R (R (R Z5028 u38 38) u76 76) u102 102),Z709,Z709⟩,⟨(R u26 Z1519 26),Z6446,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7228 u82 82),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4058 u76 76) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),Z976,Z976⟩,⟨Z2040,(R Z6804 u88 88),Z2040,Z2040⟩,⟨(R Z3012 u124 124),(R Z7520 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z275,(R (R Z4596 u38 38) u102 102),Z275,Z275⟩,⟨(R u32 Z1191 32),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6971,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3226,Z7732,Z3226,Z3226⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4869 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1399 32),Z6167,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2511 49),Z7124,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3460⟩,⟨⟨(R u15 Z731 15),(R Z5082 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6555,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7263 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4126 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5411 u86 86),Z1046,Z1046⟩,⟨Z2115,Z6846,Z2115,Z2115⟩,⟨(R Z3068 u124 124),(R (R Z7551 u88 88) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4680,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5939,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R Z7020 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z7781 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R Z6227 u82 82),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2537 113),Z7172,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3527⟩,⟨⟨(R u79 Z757 79),Z5178,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1785,(R Z6714 u82 82),Z1785,Z1785⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7355 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3765⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4279 u38 38) u86 86) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1083,(R Z5492 u124 124),Z1083,Z1083⟩,⟨Z2154,Z6899,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z7617 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4738 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1302 26),Z6027,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2370 u38 38),(R Z7061 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z688,(R (R (R Z4950 u76 76) u86 86) u124 124),Z688,Z688⟩,⟨Z1499,(R Z6362 u88 88),Z1499,Z1499⟩,⟨Z2594,(R (R Z7205 u82 82) u88 88),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z6744,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z7434,Z2859,Z2859⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R Z5348 u86 86),Z952,Z952⟩,⟨Z2019,(R Z6779 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z7502 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4436 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z5804 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2218 108),(R Z6939 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3214,Z7684,Z3214,Z3214⟩⟩,⟨⟨(R u26 Z471 26),(R Z4792 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1383,Z6122,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7100 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3395⟩,⟨⟨Z714,(R Z5042 u76 76),Z714,Z714⟩,⟨(R (R Z1549 u90 90) u96 96),Z6458,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2700,(R Z7237 u82 82),Z2700,Z2700⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4076 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R (R Z5395 u86 86) u124 124),Z984,Z984⟩,⟨Z2050,Z6818,Z2050,Z2050⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z7524 u88 88) u104 104),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4606 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u32 Z1197 32),(R Z5837 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2300,Z6980,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7741 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4873 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R Z6182 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z7133,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3491⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5087 u86 86),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R (R Z7277 u82 82) u104 104),Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4176,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R (R Z5415 u86 86) u124 124),Z1069,Z1069⟩,⟨Z2125,(R Z6865 u104 104),Z2125,Z2125⟩,⟨(R Z3094 u44 44),(R Z7563 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,Z4696,Z353,Z353⟩,⟨(R u26 Z1290 26),Z5959,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2348,Z7036,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7832 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4924 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1471 u31 31),Z6246,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2546 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3538⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1813 u100 100),Z6721,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7399 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩⟩,⟨⟨⟨Z173,(R Z4294 u86 86),Z173,Z173⟩,⟨Z1087,Z5693,Z1087,Z1087⟩,⟨(R u108 Z2163 108),(R Z6904 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3166 127),Z7634,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4749 u76 76) u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1306 26),(R Z6035 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2380,Z7080,Z2380,Z2380⟩,(R u127 Z3292 127)⟩,⟨⟨Z692,(R (R Z4964 u76 76) u124 124),Z692,Z692⟩,⟨(R u32 Z1503 32),(R (R Z6374 u88 88) u104 104),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7209 u82 82) u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5288,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z6749 u82 82),Z1911,Z1911⟩,⟨Z2883,Z7443,Z2883,Z2883⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4016 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R (R Z5354 u38 38) u86 86) u102 102),Z966,Z966⟩,⟨(R Z2027 u104 104),Z6792,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R Z7506 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z4468,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R (R Z5808 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2225 108),(R Z6948 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3218,Z7695,Z3218,Z3218⟩⟩,⟨⟨Z481,(R (R Z4797 u86 86) u124 124),Z481,Z481⟩,⟨Z1390,Z6135,Z1390,Z1390⟩,⟨Z2454,(R Z7111 u104 104),Z2454,Z2454⟩,Z3432⟩,⟨⟨Z718,(R Z5057 u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6491,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2718 49),(R (R Z7241 u82 82) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4098 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z5400 u86 86),Z1004,Z1004⟩,⟨Z2104,Z6827,Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7530 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1205,Z5861,Z1205,Z1205⟩,⟨Z2326,Z6990,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7753 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4884,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),(R Z6195 u82 82),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2529 113),Z7146,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨(R u79 Z745 79),(R (R Z5157 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),(R Z6638 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2777 u38 38),(R Z7308 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4190 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R (R Z5473 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2136,Z6883,Z2136,Z2136⟩,⟨Z3124,Z7577,Z3124,Z3124⟩⟩,⟨⟨Z369,(R Z4716 u124 124),Z369,Z369⟩,⟨(R u26 Z1294 26),(R Z5974 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2354,(R Z7041 u82 82),Z2354,Z2354⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4937 u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,(R Z6294 u88 88),Z1481,Z1481⟩,⟨(R u49 Z2550 49),(R Z7192 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3550⟩,⟨⟨(R u15 Z765 15),(R Z5205 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1819 36),Z6732,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2840 127),(R (R Z7404 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4306 u86 86) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1091,(R (R Z5792 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u108 Z2173 108),(R Z6908 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3195,Z7642,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z424 1),Z4769,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1314 26),Z6063,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2387,(R Z7084 u88 88),Z2387,Z2387⟩,Z3323⟩,⟨⟨Z697,(R (R (R Z4993 u38 38) u76 76) u102 102),Z697,Z697⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6398 u88 88),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2633 113),(R Z7215 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨Z887,(R Z5314 u86 86),Z887,Z887⟩,⟨(R Z1919 u102 102),(R Z6753 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7451,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z939,(R Z5321 u86 86),Z939,Z939⟩,⟨Z1978,(R Z6760 u82 82),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R Z7489 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4334 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,(R (R Z5797 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u108 Z2178 108),(R Z6918 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3201,Z7658,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),Z4781,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u31 31),Z6099,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2399 u102 102),(R Z7089 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3357⟩,⟨⟨Z706,(R (R (R Z5025 u38 38) u76 76) u102 102),Z706,Z706⟩,⟨(R u32 Z1516 32),Z6411,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u116 Z2686 116),(R Z7223 u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,(R (R (R Z5385 u38 38) u86 86) u102 102),Z972,Z972⟩,⟨(R u36 Z2037 36),(R Z6797 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2986,(R Z7513 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4590 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1185,(R (R Z5813 u38 38) u102 102),Z1185,Z1185⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z6958 u88 88),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3223,(R Z7716 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4836 u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),Z6155,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u108 Z2493 108),Z7120,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3455⟩,⟨⟨Z723,(R (R (R Z5079 u38 38) u86 86) u102 102),Z723,Z723⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6543 u104 104),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2733 113),(R Z7255 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4114 u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5405 u86 86),Z1023,Z1023⟩,⟨Z2110,Z6837,Z2110,Z2110⟩,⟨(R u127 Z3061 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4648,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,Z5883,Z1280,Z1280⟩,⟨Z2339,Z7000,Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z7768,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z579,(R Z4899 u124 124),Z579,Z579⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z6210 u82 82),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2534 113),Z7159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),(R (R Z5162 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1763 u102 102),Z6667,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2800 u102 102),(R Z7336 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4266 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1080,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1080,Z1080⟩,⟨Z2145,Z6891,Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z7604,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z378,(R Z4733 u76 76),Z378,Z378⟩,⟨(R u26 Z1299 26),Z6015,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2364,(R Z7051 u82 82),Z2364,Z2364⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4947 u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,(R Z6350 u88 88),Z1495,Z1495⟩,⟨(R u113 Z2572 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3578⟩,⟨⟨(R u79 Z788 79),Z5219,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6737,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z2850 127),Z7423,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,(R Z5326 u86 86),Z949,Z949⟩,⟨Z2002,Z6767,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z7499 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4356,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u31 31),(R (R Z5801 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2212 u44 44),Z6935,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,(R Z7672 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z450 65),(R Z4787 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,Z6110,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7096,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3380⟩,⟨⟨Z711,(R Z5035 u76 76),Z711,Z711⟩,⟨Z1536,Z6447,Z1536,Z1536⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z7229 u82 82),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,Z3661⟩⟩,⟨⟨⟨Z35,(R Z4064 u76 76),Z35,Z35⟩,⟨Z978,(R (R (R Z5389 u38 38) u86 86) u102 102),Z978,Z978⟩,⟨(R u36 Z2047 36),(R Z6805 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7521 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z284,(R (R Z4600 u38 38) u102 102),Z284,Z284⟩,⟨Z1192,Z5818,Z1192,Z1192⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6972,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨Z3227,(R Z7734 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z512,(R (R Z4870 u38 38) u102 102),Z512,Z512⟩,⟨(R u32 Z1400 32),(R Z6170 u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2514 49),Z7126,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R u15 Z732 15),(R Z5084 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6562,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7264 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3713⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4128 u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1048,(R Z5412 u86 86),Z1048,Z1048⟩,⟨Z2116,(R Z6849 u104 104),Z2116,Z2116⟩,⟨Z3075,(R Z7553 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z343 79),(R Z4688 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5951,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R Z7021 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z7786,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4917 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,(R Z6230 u82 82),Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3528⟩,⟨⟨Z758,(R Z5193 u86 86),Z758,Z758⟩,⟨Z1808,Z6716,Z1808,Z1808⟩,⟨(R (R Z2805 u86 86) u102 102),Z7358,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3773⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1084,(R Z5506 u124 124),Z1084,Z1084⟩,⟨Z2155,Z6900,Z2155,Z2155⟩,⟨(R u127 Z3163 127),Z7629,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1303 26),Z6028,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2375,Z7067,Z2375,Z2375⟩,(R u63 Z3272 63)⟩,⟨⟨Z689,(R (R Z4951 u76 76) u86 86),Z689,Z689⟩,⟨Z1500,(R Z6363 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2610 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5277 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z6746,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2875,Z7435,Z2875,Z2875⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R Z5349 u86 86),Z960,Z960⟩,⟨Z2022,Z6782,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z7503 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4454,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,(R (R (R Z5805 u38 38) u102 102) u124 124),Z1171,Z1171⟩,⟨(R u108 Z2219 108),Z6944,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3215,Z7687,Z3215,Z3215⟩⟩,⟨⟨Z472,(R Z4793 u86 86),Z472,Z472⟩,⟨Z1387,Z6126,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7105,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨Z715,(R (R Z5052 u76 76) u124 124),Z715,Z715⟩,⟨(R (R Z1550 u86 86) u96 96),Z6459,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2705 49),(R Z7238 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z987,(R Z5396 u86 86),Z987,Z987⟩,⟨(R Z2054 u38 38),Z6819,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3018,(R Z7525 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4608 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u32 Z1199 32),(R Z5845 u124 124),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2304,Z6983,Z2304,Z2304⟩,⟨(R u63 Z3234 63),Z7744,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z6186 u82 82),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u113 Z2526 113),Z7136,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨(R u79 Z742 79),(R (R Z5093 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6579,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,(R Z7288 u82 82),Z2768,Z2768⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4178,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z5416 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2133,(R Z6867 u104 104),Z2133,Z2133⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7566 u88 88),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z359,(R Z4704 u124 124),Z359,Z359⟩,⟨(R u26 Z1291 26),Z5960,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2349,(R Z7038 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3260 127),Z7839,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,Z6255,Z1478,Z1478⟩,⟨(R u49 Z2547 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨(R u15 Z762 15),(R Z5200 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z6727,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7400 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩⟩,⟨⟨⟨Z179,(R Z4296 u86 86),Z179,Z179⟩,⟨Z1088,(R (R Z5789 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u108 Z2164 108),(R Z6905 u82 82),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3177,(R Z7636 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4752 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1307 26),(R Z6046 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2381,Z7081,Z2381,Z2381⟩,(R u127 Z3293 127)⟩,⟨⟨Z693,(R (R (R Z4982 u38 38) u76 76) u102 102),Z693,Z693⟩,⟨(R u32 Z1504 32),(R (R Z6375 u88 88) u104 104),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7211 u82 82) u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5289,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R (R Z6750 u82 82) u88 88),Z1912,Z1912⟩,⟨(R Z2884 u52 52),Z7445,(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z5359 u86 86),Z967,Z967⟩,⟨(R Z2028 u104 104),(R Z6793 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,(R Z7508 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z247,(R (R Z4478 u38 38) u102 102),Z247,Z247⟩,⟨(R Z1179 u88 88),(R (R (R Z5809 u38 38) u102 102) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R Z6949 u88 88),Z2229,Z2229⟩,⟨Z3219,(R Z7698 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z492,(R Z4798 u86 86),Z492,Z492⟩,⟨Z1392,Z6138,Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z7116,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3434⟩,⟨⟨Z719,(R (R Z5064 u38 38) u102 102),Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6494,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7244 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4100 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1005 116),(R (R Z5401 u86 86) u124 124),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2105,Z6828,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R (R Z7532 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,(R Z5869 u124 124),Z1235,Z1235⟩,⟨Z2329,Z6991,Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z7755,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4886,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),(R Z6199 u82 82),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2530 113),Z7151,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨(R u79 Z747 79),(R (R Z5158 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6647 u104 104),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2778 u38 38),(R (R Z7313 u88 88) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R (R Z5474 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2141,(R Z6884 u82 82),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z7581 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z372,Z4718,Z372,Z372⟩,⟨(R u26 Z1295 26),Z5982,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2355,(R Z7042 u82 82),Z2355,Z2355⟩,Z3264⟩,⟨⟨(R u79 Z648 79),(R (R Z4939 u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1482,Z6298,Z1482,Z1482⟩,⟨(R u49 Z2551 49),(R Z7193 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3564⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5206 u86 86) u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u36 Z1822 36),Z6733,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2841 127),(R Z7407 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4310 u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1092,(R (R Z5793 u38 38) u102 102),Z1092,Z1092⟩,⟨(R u108 Z2174 108),(R (R Z6910 u82 82) u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3196,Z7643,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),Z4771,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z6067,Z1341,Z1341⟩,⟨Z2390,(R Z7085 u88 88),Z2390,Z2390⟩,Z3324⟩,⟨⟨Z702,(R (R (R Z5021 u38 38) u76 76) u102 102),Z702,Z702⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6399 u88 88),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2634 113),(R Z7216 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨Z917,(R Z5315 u86 86),Z917,Z917⟩,⟨(R Z1920 u102 102),(R Z6754 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z7454 u104 104),Z2912,Z2912⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R Z5323 u86 86),Z940,Z940⟩,⟨Z1980,(R Z6762 u82 82),Z1980,Z1980⟩,⟨(R u113 Z2940 113),(R Z7490 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4336 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,(R (R Z5798 u38 38) u102 102),Z1100,Z1100⟩,⟨Z2180,Z6921,Z2180,Z2180⟩,⟨Z3208,(R Z7660 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z446 65),(R Z4782 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z6102 u82 82),Z1369,Z1369⟩,⟨(R Z2400 u102 102),(R Z7091 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3372⟩,⟨⟨Z707,(R (R (R Z5026 u38 38) u76 76) u102 102),Z707,Z707⟩,⟨(R u26 Z1517 26),Z6434,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z7226 u82 82),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R (R Z5386 u38 38) u86 86) u102 102),Z973,Z973⟩,⟨Z2038,(R (R Z6799 u88 88) u104 104),Z2038,Z2038⟩,⟨Z2997,(R (R Z7515 u88 88) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4592 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 Z1187 32),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6960,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3224,(R Z7717 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4843,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z6162,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2504 u104 104),(R Z7121 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3456⟩,⟨⟨(R u15 Z727 15),(R Z5080 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6546,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2738 113),(R Z7256 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4116 u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R Z5407 u86 86),Z1025,Z1025⟩,⟨Z2112,Z6838,Z2112,Z2112⟩,⟨(R u127 Z3062 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4668 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5915,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2340,Z7007,Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z7775,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z586,(R Z4901 u124 124),Z586,Z586⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R Z6211 u82 82),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2535 113),Z7162,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z6670,Z1765,Z1765⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7346 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R Z4268 u86 86),Z139,Z139⟩,⟨Z1081,(R (R Z5480 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2146,(R Z6894 u104 104),Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z7611,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z380,(R Z4734 u76 76),Z380,Z380⟩,⟨(R u26 Z1300 26),Z6023,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2367,(R Z7052 u82 82),Z2367,Z2367⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z4948 u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z6354 u88 88),Z1496,Z1496⟩,⟨(R u113 Z2573 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3579⟩,⟨⟨(R u79 Z793 79),Z5221,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6739,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z7427 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R (R (R Z5343 u38 38) u86 86) u102 102),Z950,Z950⟩,⟨Z2015,(R Z6772 u104 104),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z7500 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4368,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u31 31),(R (R Z5802 u38 38) u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2214 u44 44),Z6936,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3212,Z7676,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z6114 u88 88),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7097,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3392⟩,⟨⟨Z712,(R Z5037 u76 76),Z712,Z712⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6454,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R Z7231 u82 82) u104 104),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4070 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,(R Z5393 u86 86),Z981,Z981⟩,⟨(R u36 Z2048 36),Z6806,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7522 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4602 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u32 Z1193 32),Z5827,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6973,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨Z3228,Z7739,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4871 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1401 32),(R Z6174 u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2518 49),Z7127,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3488⟩,⟨⟨(R u15 Z735 15),(R Z5085 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6563,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7274 u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4154 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R (R Z5413 u86 86) u124 124),Z1063,Z1063⟩,⟨Z2121,Z6855,Z2121,Z2121⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7556 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4692,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z5955,Z1287,Z1287⟩,⟨Z2345,Z7026,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z7802 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4921 u76 76) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,(R Z6231 u82 82),Z1452,Z1452⟩,⟨(R u113 Z2540 113),(R Z7176 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3531⟩,⟨⟨(R u15 Z759 15),(R Z5195 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z6717 u88 88),Z1809,Z1809⟩,⟨Z2806,Z7360,Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4282 u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1085,(R (R Z5679 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2156,(R Z6902 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3164 127),Z7632,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4745 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),Z6030,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2377,(R Z7068 u88 88),Z2377,Z2377⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z690,(R Z4953 u76 76),Z690,Z690⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6367 u88 88),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R Z2619 u52 52),(R (R Z7207 u82 82) u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5282 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6747,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2880 u52 52),(R Z7437 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R (R Z5350 u86 86) u124 124),Z964,Z964⟩,⟨(R Z2024 u104 104),(R Z6786 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7504 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4456,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1174,(R (R Z5806 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u108 Z2223 108),(R Z6946 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3216,Z7688,Z3216,Z3216⟩⟩,⟨⟨(R u26 Z475 26),(R Z4795 u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,Z6130,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7106,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3399⟩,⟨⟨Z716,(R (R Z5054 u76 76) u124 124),Z716,Z716⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6466 u104 104),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2706 49),(R Z7239 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z994 u52 52),(R Z5398 u86 86),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2083,(R Z6822 u104 104),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z7527 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4610 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u32 Z1200 32),(R Z5855 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2312,Z6984,Z2312,Z2312⟩,⟨(R u63 Z3235 63),Z7747,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4875 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z6190 u82 82),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u113 Z2527 113),Z7139,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R u79 Z743 79),(R (R Z5118 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6595,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,(R Z7289 u82 82),Z2775,Z2775⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4184 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R (R Z5417 u86 86) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2134,(R Z6868 u104 104),Z2134,Z2134⟩,⟨(R (R Z3096 u44 44) u52 52),Z7567,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z365,Z4712,Z365,Z365⟩,⟨(R u26 Z1292 26),(R Z5962 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2351,(R (R Z7039 u82 82) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3261 127),Z7842,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4930 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1479,Z6290,Z1479,Z1479⟩,⟨(R u49 Z2548 49),(R Z7190 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨(R u15 Z763 15),(R Z5202 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),Z6729,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7401 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4298 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1089,(R (R Z5790 u38 38) u102 102),Z1089,Z1089⟩,⟨(R u108 Z2165 108),(R Z6906 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3186,Z7639,Z3186,Z3186⟩⟩,⟨⟨Z406,(R (R Z4759 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1308 26),Z6050,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2384,(R Z7082 u88 88),Z2384,Z2384⟩,(R u127 Z3298 127)⟩,⟨⟨Z694,(R Z4986 u76 76),Z694,Z694⟩,⟨(R u26 Z1507 26),(R Z6379 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7213 u82 82) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5296 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R Z6751 u82 82),Z1913,Z1913⟩,⟨(R u116 Z2886 116),(R Z7446 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5382 u38 38) u86 86) u102 102),Z969,Z969⟩,⟨Z2029,(R Z6794 u88 88),Z2029,Z2029⟩,⟨(R u26 Z2978 26),(R Z7510 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z261,(R (R Z4480 u38 38) u102 102),Z261,Z261⟩,⟨(R Z1180 u88 88),(R (R Z5810 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2235,(R (R Z6952 u88 88) u104 104),Z2235,Z2235⟩,⟨Z3220,Z7703,Z3220,Z3220⟩⟩,⟨⟨Z503,(R (R Z4804 u38 38) u102 102),Z503,Z503⟩,⟨Z1393,(R Z6142 u104 104),Z1393,Z1393⟩,⟨Z2478,Z7117,Z2478,Z2478⟩,Z3436⟩,⟨⟨Z720,(R Z5073 u86 86),Z720,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6495,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R Z7246 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4104 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1006 116),(R Z5402 u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2107,Z6829,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z7537 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4620 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1236 26),(R Z5872 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2330,Z6995,Z2330,Z2330⟩,⟨(R u63 Z3242 63),Z7758,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4889,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),(R Z6202 u82 82),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2531 113),(R Z7152 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3501⟩,⟨⟨(R u79 Z748 79),(R (R Z5159 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6650 u104 104),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2779 u38 38),(R Z7319 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4218 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1077,(R (R Z5476 u38 38) u102 102),Z1077,Z1077⟩,⟨Z2142,Z6886,Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z7584,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z374,Z4720,Z374,Z374⟩,⟨(R u26 Z1296 26),Z5991,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2358,(R Z7043 u82 82),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,Z6306,Z1490,Z1490⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7194 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3566⟩,⟨⟨(R u15 Z767 15),(R Z5207 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1825 36),(R Z6734 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2846 127),(R Z7409 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4312 u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1093,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1093,Z1093⟩,⟨(R u108 Z2175 108),(R Z6913 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3197,(R Z7645 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4775 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z6079,Z1343,Z1343⟩,⟨Z2393,(R Z7086 u88 88),Z2393,Z2393⟩,Z3325⟩,⟨⟨Z703,(R (R (R Z5022 u38 38) u76 76) u102 102),Z703,Z703⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6402,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2635 113),(R Z7217 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨Z922,(R (R (R Z5318 u38 38) u86 86) u102 102),Z922,Z922⟩,⟨(R Z1922 u102 102),(R Z6755 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2917 49),Z7459,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26501 ok26501)
