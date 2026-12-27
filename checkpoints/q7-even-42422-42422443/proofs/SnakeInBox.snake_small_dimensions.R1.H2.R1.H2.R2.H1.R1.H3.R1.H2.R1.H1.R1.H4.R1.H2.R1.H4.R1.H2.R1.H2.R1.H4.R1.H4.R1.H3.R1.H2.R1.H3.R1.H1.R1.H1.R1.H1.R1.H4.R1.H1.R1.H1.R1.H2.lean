import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 882786897804951572) (lf 57349)) (node (lf 12953329809) (lf 13422100504) (lf 12953329809) (lf 12953329809)) (node (lf 918844288368394372) (lf 138552827412566) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7181262891) (lf 6979838012) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061023700435124228) (lf 3342685) (lf 8707809048879858073636) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 10469310492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 1116994970223018042) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 666607518621007880) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 1134996726765027356) (lf 828760191998033970) (lf 1812111379)) (node (lf 4094074901) (lf 12080021544) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882073) (lf 1117012568046501978) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389501021) (lf 8707854069482969071624) (lf 8389501021) (lf 8389501021))) (node (node (lf 6107144219) (lf 810727101253746704) (lf 115455700910140) (lf 6107144219)) (node (lf 33539064487963) (lf 131953073193006) (lf 33539064487963) (lf 33539064487963)) (node (lf 942183) (lf 81368088805396) (lf 942183) (lf 942183)) (node (lf 3391755) (lf 972892974139195404) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1204359) (lf 3547567) (lf 6272640672762163413028) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 16107044888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093634) (lf 900825490670485556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868452) (lf 1062957271447273535) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033271307) (lf 3309933) (lf 7453313359374526644262) (lf 5033271307)) (node (lf 16174669969) (lf 10469670940) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 8043708263219759530048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1638595) (lf 8707755013380910923826) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 864790088797028392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 105013293342740) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 747687700647411724) (lf 1007711) (lf 1007711))) (node (node (lf 18143888187405) (lf 112159850037264) (lf 972885278631592004) (lf 18143888187405)) (node (lf 68723839311931) (lf 13423263798) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 105014366797860) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 801730897652367396) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1116992771199516696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 927840484922605620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211047) (lf 1062964968028889170) (lf 7584211047) (lf 7584211047))) (node (node (lf 1206980094170578948) (lf 3473785) (lf 8707745999584586399782) (lf 1206980094170578948)) (node (lf 92487031301390908245950482) (lf 6863008536317934354460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933397) (lf 131955087179888) (lf 5704933397) (lf 5704933397)) (node (lf 8658034793) (lf 7748434226463977652232) (lf 8658034793) (lf 8658034793))) (node (node (lf 85771907383428) (lf 837769597188259894) (lf 7748515317645549535288) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 112163071459368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 972852292678778888) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 828755793682972684) (lf 8658067569) (lf 8658067569))) (node (node (lf 120956816408724) (lf 918833289694183440) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581247) (lf 13691781184) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 882796792805621798) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 765693307493105684) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 945846087204700196) (lf 9597689991)) (node (lf 57728185999397) (lf 138551887888408) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793849541) (lf 109963377279030) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946281) (lf 972852292208394248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 89619861667856) (lf 8117396148228301717546) (lf 13892968591)) (node (lf 31339638579221) (lf 1080973872201596956) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 1117024662405972080) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255135803) (lf 74773770502152) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 117661435715670) (lf 8117540271112959230008) (lf 14429905047)) (node (lf 66524279119897) (lf 136353133035560) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 107756703440908) (lf 139103053652125) (lf 139103053652125)) (node (lf 3187075) (lf 101162049536012) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 7896134284241535614992) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 1671252) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 97863514710066) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 7969822183543728963604) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548869) (lf 3506491) (lf 7748542319452104507412) (lf 548869)) (node (lf 319523) (lf 136347495235608) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 129755190755388) (lf 15906726059) (lf 15906726059))) (node (node (lf 110510650499207) (lf 3195235) (lf 6789167522324991524902) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 109961632088092) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130855776862350) (lf 112163609378880) (lf 130855776862350) (lf 130855776862350)) (node (lf 1126035163082014898) (lf 6567779555349635563528) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3422773267) (lf 13691543592) (lf 7969822200036403380274) (lf 3422773267)) (node (lf 99517816152213) (lf 1638440) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 1135043459230433400) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 765693303332175884) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 85771570872336) (lf 120953259130940) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 105565196386356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 882786897200971796) (lf 942115) (lf 942115)) (node (lf 3244301) (lf 1062968266563715084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3260741) (lf 7231871364596804927524) (lf 1597579)) (node (lf 125355399856260) (lf 864790088797028376) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 112163609280564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 972886377539240006) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 8707691956389057855526) (lf 80396297311661228071944203)) (node (lf 16107552912) (lf 136349911810076) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 1135012667535818816) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 8117315064743311228936) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 1597524) (lf 990889781536456754) (lf 46731190542357)) (node (lf 135802102669491) (lf 1135006070465789992) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139035) (lf 860268901815189512) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 90163980304396) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1116971880478474256) (lf 1062957271447568452) (lf 51129237020685)) (node (lf 35738221977629) (lf 117659958689846) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 909817291058266148) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 6567788569145960087572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 828752495416639524) (lf 11074084997)) (node (lf 819750800901554310) (lf 1135009369000722456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 981883680853753908) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 120953259155548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301739535) (lf 3219847) (lf 8707836071577133973542) (lf 5301739535)) (node (lf 133602945179827) (lf 8855274910680699322396) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973385237) (lf 1117005970708299854) (lf 5973385237) (lf 5973385237)) (node (lf 113643749955258445145505848) (lf 7231952413996934955016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 98966516703364) (lf 1116994973108994106) (lf 8707746009480191049784) (lf 98966516703364)) (node (lf 31339772813337) (lf 13691846696) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567303803656110108) (lf 1062924286098661384) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8657969217) (lf 1062942977795899404) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 900822189719633936) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 972882534013272102) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 7231925398996240449556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 1062939679261163556) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 136353133035544) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1062970472097464516) (lf 112162400534582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8657969261) (lf 6051198663690790535176) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140973581) (lf 1335320) (lf 891806189405831210) (lf 1140973581)) (node (lf 4094074931) (lf 963882480913006620) (lf 4094074931) (lf 4094074931)) (node (lf 135804250415255) (lf 981897982155374670) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980598971) (lf 8117450172732132589576) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 136353133650040) (lf 1062950674377801784) (lf 31337759285257)) (node (lf 66524279021593) (lf 138546787287080) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 111057050353676) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 115454224334860) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 85764591550488) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 16644669560) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 882806686598291512) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506479) (lf 882786895388966932) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548875) (lf 3326269) (lf 8117513229723985657876) (lf 548875)) (node (lf 1368227) (lf 12214255640) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 112163609231406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 909834883244310596) (lf 16846250155) (lf 16846250155))) (node (node (lf 900799099506311300) (lf 3178857) (lf 6789203551122010554406) (lf 900799099506311300)) (node (lf 16040452267) (lf 95667980976156) (lf 16040452267) (lf 16040452267)) (node (lf 22549217296) (lf 927853686309896256) (lf 22549217296) (lf 22549217296)) (node (lf 8389599285) (lf 7453223270889304653832) (lf 8389599285) (lf 8389599285))) (node (node (lf 10403094675) (lf 136350381572136) (lf 945853783786094642) (lf 10403094675)) (node (lf 101167217918100) (lf 14362001448) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354006221000) (lf 9150548944137946316878) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754468946156) (lf 882786895388639244) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14698111123) (lf 702640712344371216) (lf 7969903274725300846660) (lf 14698111123)) (node (lf 138001260044443) (lf 12080283700) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 972858889748545556) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 6272631656766815633428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3211591) (lf 747687705076613156) (lf 1089541)) (node (lf 30239724216359) (lf 98961684070424) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 981894682009878580) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007368016167116) (lf 945866978798223434) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624369291) (lf 3228021) (lf 972868784883204134) (lf 13624369291)) (node (lf 1466419) (lf 900818891990007836) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 9298140903429819285568) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 6789167505832317108232) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 16644333688) (lf 891813885987225656) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 100061195714600) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 747672311309844488) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 945846087204503564) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 990907373722501202) (lf 85837127663781805736280084)) (node (lf 11658630518499585720348) (lf 105565599039546) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7047258149) (lf 105014367158308) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7748380189865518874644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 7748461263454904713252) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 963875879145439256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 9298122882434240004148) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 738665108095467528) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 3506557) (lf 801734196187250730) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 864776895999770652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704818709) (lf 131954818023508) (lf 5704818709) (lf 5704818709)) (node (lf 140754200477880) (lf 8117396129536604045320) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3691192343) (lf 13691846691) (lf 8707755016679445807160) (lf 3691192343)) (node (lf 31339772715033) (lf 119860189937704) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853197) (lf 90166329114636) (lf 14832853197) (lf 14832853197)) (node (lf 17249050817) (lf 97863514603532) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 981894679593959440) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 13826064462) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 1062954526560845862) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 8117369114535909539860) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13356032135) (lf 3342681) (lf 8117450188125295378468) (lf 13356032135)) (node (lf 58827831894059) (lf 119852807913496) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464516) (lf 864793388674187322) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663541484) (lf 6789068426640514777096) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2214731789) (lf 13691805720) (lf 7453367404769078444074) (lf 2214731789)) (node (lf 33538930286629) (lf 963856087936303132) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068102) (lf 119860458373204) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846250171) (lf 7969903241739952013320) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054144109948558278664) (lf 1117005970372755534) (lf 972885277557686332) (lf 84628054144109948558278664)) (node (lf 136902151184565) (lf 98967723868206) (lf 136902151184565) (lf 136902151184565)) (node (lf 14765719712) (lf 120952655151116) (lf 14765719712) (lf 14765719712)) (node (lf 3318163) (lf 891820483057057804) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 864776894657298456) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 136353267253326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 105015709335608) (lf 7449976939) (lf 7449976939)) (node (lf 3227955) (lf 990873288056471572) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 972858890352525332) (lf 1204357)) (node (lf 55528894308389) (lf 1671192) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 1116988373153251374) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 990899676537126980) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3178861) (lf 8707664934791293583398) (lf 1138699)) (node (lf 131403384971431) (lf 105563585773596) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1080976073640771648) (lf 1728595) (lf 1728595)) (node (lf 13724936103172049109044) (lf 738665112659066888) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 14161207443) (lf 12215148598) (lf 7453367409167124955186) (lf 14161207443)) (node (lf 1499191) (lf 16912449576) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 981902372551442516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754468831452) (lf 972858889278226444) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 8043618171440365453450) (lf 810727101253877776) (lf 8117513256112264724548) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 136351522422836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 1062930883168428052) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7231862348601457147924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 7231889378995314442276) (lf 4630585349)) (node (lf 56628540137479) (lf 864791188308672536) (lf 56628540137479) (lf 56628540137479)) (node (lf 118760746287240) (lf 112162266316852) (lf 118760746287240) (lf 118760746287240)) (node (lf 1135037413930598604) (lf 1062960569982378058) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 7453367402570055188518) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 7896017197248293535772) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241820755) (lf 113263389507662) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 765686710423339016) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 112162266964020) (lf 101162049568824) (lf 83418980840616371656237060)) (node (lf 7010591510958326464662) (lf 109963645501480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820175514) (lf 882780300131205128) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1958079) (lf 91263491948556) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 131951059927056) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 131953878499386) (lf 532543) (lf 532543)) (node (lf 827461) (lf 860285396503117862) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 6567806583544469602324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 8707691955289546227748) (lf 2617319431)) (node (lf 31338833174537) (lf 13422460952) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043708269824413548682) (lf 900825490804703286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 828737101985054728) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3408255) (lf 7231952432688632627242) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 112163609083932) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103366625961301253300994070) (lf 1117010368754810966) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140754200232120) (lf 891787497708158984) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12282159251) (lf 136352865214584) (lf 7969939296925250109496) (lf 12282159251)) (node (lf 35737953542169) (lf 13690896424) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733389981) (lf 97862910623756) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105585) (lf 891813885987192844) (lf 2105585) (lf 2105585))) (node (node (lf 1319063) (lf 963882480107700240) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 16107765872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 990885382885965866) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 7231952420594004721684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293831) (lf 3178845) (lf 909817291662245924) (lf 22541129293831)) (node (lf 837765199679471754) (lf 1117010363385823256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302181903) (lf 112163609329722) (lf 5302181903) (lf 5302181903)) (node (lf 942163) (lf 7453151213295266594824) (lf 942163) (lf 942163))) (node (node (lf 10805715081) (lf 837759151358033948) (lf 882798992432857130) (lf 10805715081)) (node (lf 3825639461) (lf 8043744272225569259548) (lf 3825639461) (lf 3825639461)) (node (lf 1108003719927611542) (lf 981902380201885782) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615725) (lf 8117540244724680163336) (lf 8389615725) (lf 8389615725))) (node (node (lf 84628054252200188107194376) (lf 1117012567442522202) (lf 108858631045180) (lf 84628054252200188107194376)) (node (lf 136352328261814) (lf 13423198254) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 860277698713649172) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 990899676335603724) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 327704) (lf 4362346513) (lf 4362346513)) (node (lf 112713432342661) (lf 16643981396) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960523) (lf 108858027065404) (lf 7449960523) (lf 7449960523)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8707745989688981749780) (lf 90117)) (node (lf 1319057) (lf 13690535960) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 131956025983066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 12818645052) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740061028098481635332) (lf 3318163) (lf 8707836070477622345764) (lf 9740061028098481635332)) (node (lf 1433647) (lf 810733698323644444) (lf 1433647) (lf 1433647)) (node (lf 130855776895174) (lf 1135009369000935482) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846315731) (lf 8707529810309797806088) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1335336) (lf 7231952437086679138354) (lf 3422724115)) (node (lf 3557072917) (lf 12214255656) (lf 3557072917) (lf 3557072917)) (node (lf 66526426865689) (lf 1135026966556016730) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389500989) (lf 1062924286098735112) (lf 8389500989) (lf 8389500989))) (node (node (lf 6107389979) (lf 112159849906192) (lf 1062964968028782652) (lf 6107389979)) (node (lf 67624059232307) (lf 136351119769646) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 81370236289044) (lf 942187) (lf 942187)) (node (lf 3457291) (lf 115455700910092) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1335431) (lf 3178821) (lf 6567788577942053109796) (lf 1335431)) (node (lf 10773348927598900822020) (lf 16643981336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 918839889179967540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 1062957277017636932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 3342701) (lf 7748461264554416341030) (lf 2885804043)) (node (lf 16174817425) (lf 117658213859356) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 963875879145603136) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 747672308961034248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1671331) (lf 8707809056576439468082) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 109963242799144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 107764958093380) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 765702099425329164) (lf 974943) (lf 974943))) (node (node (lf 33537319477269) (lf 79170474672144) (lf 8707836088069808390212) (lf 33537319477269)) (node (lf 33539064504349) (lf 13691699254) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 882810541331480612) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 8117306064141126238228) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 7231925407792333471780) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 864793387331960856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 8043708256622689763380) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 990910671653404760) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930116) (lf 3506553) (lf 7748542329347709157414) (lf 1206980094371930116)) (node (lf 92487031319405306755432466) (lf 900822190524940316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241853525) (lf 136353133691000) (lf 6241853525) (lf 6241853525)) (node (lf 8121032793) (lf 801715507442368520) (lf 8121032793) (lf 8121032793))) (node (node (lf 98966516703378) (lf 112163273752630) (lf 7969876246530466807864) (lf 98966516703378)) (node (lf 1515577) (lf 105558753935400) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 990866690986729480) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 93462515236876) (lf 8658067521) (lf 8658067521))) (node (node (lf 120957017759892) (lf 810727103401459728) (lf 120957017759892) (lf 120957017759892)) (node (lf 1564859) (lf 12885590080) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 891817740720455718) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 8707628896098669903892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 972867685371576356) (lf 10134560903)) (node (lf 57727112224777) (lf 113263388508184) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 963880283634581558) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211053) (lf 990866690986311688) (lf 7584211053) (lf 7584211053))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 828755796904312874) (lf 7600842263877932630150)) (node (lf 3825639475) (lf 1117002669220626460) (lf 3825639475) (lf 3825639475)) (node (lf 119311441748119) (lf 1135039060915486832) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599027) (lf 1062924286098374664) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 131955086876784) (lf 972878681561825336) (lf 963870385950048390)) (node (lf 35737953443865) (lf 138552156323880) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135028616763637916) (lf 107764957872140) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3195139) (lf 1062950674377408524) (lf 3195139) (lf 3195139))) (node (node (lf 1564827) (lf 981863889644453904) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 14362968150) (lf 1614019) (lf 1614019)) (node (lf 66527500738601) (lf 97863514972210) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408175) (lf 8117396136133673811988) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 90119) (lf 3178813) (lf 909808495569223700) (lf 90119)) (node (lf 352291) (lf 138546786926616) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 138555109113976) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 129749620613180) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499205) (lf 3260771) (lf 765703200144965670) (lf 110510650499205)) (node (lf 11142328850567594819598) (lf 85767544438812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071970524325265550) (lf 109964048367680) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389599347) (lf 6789140484234552836104) (lf 8389599347) (lf 8389599347))) (node (node (lf 5570256915) (lf 13691805736) (lf 828760194950823986) (lf 5570256915)) (node (lf 101716973625493) (lf 1671208) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885015) (lf 963883575726997582) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180253) (lf 801722100888010764) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 6641530507245635469328) (lf 129749620686908) (lf 12550643867)) (node (lf 102816351084699) (lf 13423247412) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 891794096455729172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260685) (lf 120953259130892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3293509) (lf 7305658340891777351716) (lf 1335443)) (node (lf 1026919682161262724) (lf 109963242799128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125765) (lf 927851486481334324) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823949) (lf 990900776048754758) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 3539313) (lf 882796790993616934) (lf 11476787339)) (node (lf 131954281660560) (lf 138548935098396) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 8043744292016778559552) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 747672311913824264) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 14362632278) (lf 8707854092572713254962) (lf 46732801155093)) (node (lf 101717107859607) (lf 864791188308672552) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 666607518017028104) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 882795691481792524) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 1134986279256391696) (lf 7969939306820854759498) (lf 51131384569877)) (node (lf 68723839311925) (lf 131953610063926) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 945846088077295652) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 6789149498030877360148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 7231952429390097743908) (lf 13221568645)) (node (lf 1035927981531652258) (lf 109964048203800) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509478091) (lf 1080962874132299828) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 3375485) (lf 990883184466690086) (lf 5301723147)) (node (lf 102816485367955) (lf 9150422815860589019164) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241820741) (lf 1135020369217814606) (lf 6241820741) (lf 6241820741)) (node (lf 136905775325369) (lf 7453313342881852227592) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 1135009371618508858) (lf 7453376419664914595896) (lf 1237015)) (node (lf 35737953558569) (lf 113263120072744) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846287716380) (lf 105013292728332) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050873) (lf 828760191729549324) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 900825488254566416) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 136352327729216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 990896932522786854) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 7305712375291212873748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 138552156323864) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 1117004869988712502) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577380161132323242088) (lf 6124985639985762959368) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973577) (lf 1597464) (lf 909820588183748650) (lf 1140973577)) (node (lf 29140480991253) (lf 1080976071224852508) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1117005970976735310) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 882780300735184904) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945329673) (lf 138552156323907) (lf 891820483057057852) (lf 48929945329673)) (node (lf 106115288719541) (lf 1117010363385823272) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248788697) (lf 115461539381260) (lf 17248788697) (lf 17248788697)) (node (lf 3260675) (lf 120952453562380) (lf 3260675) (lf 3260675))) (node (node (lf 855771900466610318) (lf 10469212184) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613893) (lf 16913105020) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 882810542673657912) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522863) (lf 891794094777925652) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 945837292588253204) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 12482723864) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 109962840408110) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 945863686705791044) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960357789828) (lf 3211625) (lf 801731997163995174) (lf 109960357789828)) (node (lf 11745419407) (lf 98966515908636) (lf 11745419407) (lf 11745419407)) (node (lf 184725470298128) (lf 112163071623232) (lf 184725470298128) (lf 184725470298128)) (node (lf 8120868917) (lf 7748371176069194350600) (lf 8120868917) (lf 8120868917))) (node (node (lf 12013707411) (lf 11678277678) (lf 990889780730888242) (lf 12013707411)) (node (lf 828761849185206420) (lf 14630469672) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 140754468946140) (lf 891794094777597964) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550627467) (lf 8043483056850111528976) (lf 909834883848290372) (lf 12550627467)) (node (lf 855786745484361882) (lf 117659824472116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 6567779561946705330196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8707610890496253411364) (lf 872488965)) (node (lf 30239321546759) (lf 963869282075574296) (lf 30239321546759) (lf 30239321546759)) (node (lf 118760746303684) (lf 1080973873812209716) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135039063399416036) (lf 972888576562495562) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3277173) (lf 990883183661121574) (lf 13624500363)) (node (lf 32439284441139) (lf 918833290499489820) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 9150666030031676768320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 765686707470549000) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237074) (lf 16912769148) (lf 909828284765143096) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 963870381587218472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241098) (lf 74771019038728) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056383) (lf 90166933094412) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 13422952464) (lf 8707854110164899299410) (lf 85837127663781805736280076)) (node (lf 11658900736126696767540) (lf 13423296570) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 893029) (lf 90166933577764) (lf 893029) (lf 893029)) (node (lf 3408159) (lf 7969741118750436147220) (lf 3408159) (lf 3408159)))) (node (node (node (lf 882795696851320965) (lf 3195219) (lf 7969822192339821985828) (lf 882795696851320965)) (node (lf 31338833174565) (lf 1116998268757737496) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 9298140896832749518900) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 747672307484426248) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3539325) (lf 7231925411090868355114) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 8855301932278463594524) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762089264516544363790356) (lf 136352864600148) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058410315055288) (lf 828737105206640648) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838675991) (lf 13691846819) (lf 7969903268128231079992) (lf 5838675991)) (node (lf 66524279136297) (lf 136352864600104) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 105014500835340) (lf 16980353243) (lf 16980353243)) (node (lf 17249018097) (lf 1062947375842476044) (lf 17249018097) (lf 17249018097))) (node (node (lf 778263) (lf 1117002668415320080) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 1638484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 860288695306485802) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 801722104512135188) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 882795693897973796) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 136347495596056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129757137707204) (lf 8855301948771138011194) (lf 129757137707204) (lf 129757137707204)) (node (lf 1990771) (lf 666607515668217864) (lf 1990771) (lf 1990771))) (node (node (lf 2214731785) (lf 136350381572120) (lf 7748515309948968140842) (lf 2214731785)) (node (lf 33538930286613) (lf 1080949679992766492) (lf 33538930286613) (lf 33538930286613)) (node (lf 972895731106496662) (lf 131955086458964) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846119099) (lf 8117513223126915891208) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210772) (lf 119857706909780) (lf 990899676335603772) (lf 84628054252200188107210772)) (node (lf 105565532897460) (lf 100067235512366) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752254075040) (lf 12818645004) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326211) (lf 909834881834975244) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 109961631989784) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 14362001492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 1062954527768805432) (lf 8255283307) (lf 8255283307)) (node (lf 3277107) (lf 81370840268820) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 8707836061681529323540) (lf 1335429)) (node (lf 10773132748219717271556) (lf 688152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118210990497927) (lf 7084369478396991160372) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639371844329750628) (lf 107759119401023) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1006739467) (lf 3195245) (lf 828753594928267302) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 13423050780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 1117004870659801152) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918085474065219636) (lf 8707601867903835865096) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 12013756563) (lf 12483584058) (lf 8117450195821876772914) (lf 12013756563)) (node (lf 31339772796967) (lf 109962840096808) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1135024762163740756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 990873288056143884) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 819734300642836496) (lf 945863680867319876) (lf 1286173)) (node (lf 9224227823600260169882) (lf 138550545711156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 860278799299035172) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 7305649324896429572116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 7748398213060121411620) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 109963377033240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 963882482523619380) (lf 1663051) (lf 1663051)) (node (lf 1135039063399366860) (lf 972892974609006674) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 7748515307749944885286) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 8043591149838238384156) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995624981) (lf 13691846740) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 6789203534629336137736) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516339626131) (lf 112163273736244) (lf 1062950674377441336) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 102260219002920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 891787499385962504) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058960071049406) (lf 882796790993436684) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 121506840682645) (lf 136349106503696) (lf 121506840682645) (lf 121506840682645)) (node (lf 516155) (lf 136351925076026) (lf 516155) (lf 516155)) (node (lf 827429) (lf 860288695038050342) (lf 827429) (lf 827429)) (node (lf 3522847) (lf 6789167512429386874900) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 882795691481989156) (lf 4764803079)) (node (lf 57728185999399) (lf 117661166649368) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 918839889314185270) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 74770817318920) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3441023) (lf 7305739408983605051434) (lf 13892706443)) (node (lf 1482805) (lf 927851484870721564) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1080983770759037018) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 909801896486076424) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 113263389204558) (lf 8117513249515194957880) (lf 14429642899)) (node (lf 66524816023605) (lf 117661435084840) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353229) (lf 105015708942348) (lf 16980353229) (lf 16980353229)) (node (lf 17248952513) (lf 909828284765110284) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319055) (lf 981896878617214992) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 16644636792) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 860288695843356722) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 7305739396888977145876) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 7969939285930133831716) (lf 13745036271621)) (node (lf 1053944579064422562) (lf 1135024762163740696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028197556239) (lf 981894682412531770) (lf 61028197556239) (lf 61028197556239)) (node (lf 942131) (lf 7748299118475156291592) (lf 942131) (lf 942131))) (node (node (lf 87970662170760) (lf 864780749122306076) (lf 8707746001783609655338) (lf 87970662170760)) (node (lf 3825639445) (lf 9298239962830412316700) (lf 3825639445) (lf 3825639445)) (node (lf 1777753) (lf 1117010369023246422) (lf 1777753) (lf 1777753)) (node (lf 8389615677) (lf 972852293282758664) (lf 8389615677) (lf 8389615677))) (node (node (lf 1269787) (lf 702640708586242064) (lf 1062958370958917692) (lf 1269787)) (node (lf 136352328261812) (lf 13691633710) (lf 136352328261812) (lf 136352328261812)) (node (lf 876645) (lf 738671709124853780) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 107759119400972) (lf 3227913) (lf 3227913))) (node (node (lf 10805813393) (lf 98959536488472) (lf 10805813393) (lf 10805813393)) (node (lf 125907571875973) (lf 16912449620) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960491) (lf 111057050353724) (lf 7449960491) (lf 7449960491)) (node (lf 3424567) (lf 7748515297854340235284) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 7748524305053594992660) (lf 155653)) (node (lf 1581217) (lf 5637472280) (lf 1581217) (lf 1581217)) (node (lf 1026930679425286276) (lf 136354072559706) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 6980100156) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740061028098951421958) (lf 3514795) (lf 990882084955062308) (lf 9740061028098951421958)) (node (lf 61026049777679) (lf 837755296490520604) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813011087502) (lf 9298239979323086733370) (lf 113813011087502) (lf 113813011087502)) (node (lf 16846315699) (lf 6125057697579801018376) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 548904) (lf 7305739413381651562546) (lf 5570207763)) (node (lf 101716973740197) (lf 12482723880) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549304248486510676) (lf 1117024662674407536) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389369917) (lf 738671705165299724) (lf 8389369917) (lf 8389369917))) (node (node (lf 85232590957988797898440714) (lf 79170474541072) (lf 118754235842620) (lf 85232590957988797898440714)) (node (lf 67623924883483) (lf 100067638165556) (lf 67623924883483) (lf 67623924883483)) (node (lf 876611) (lf 882786895388991508) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 1062964968028782604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3195205) (lf 6789149506826970382372) (lf 1204363)) (node (lf 98967120789636) (lf 16912449560) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486430125394151096454) (lf 864790090139303988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057873101) (lf 1062957271447494724) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885902347) (lf 3211631) (lf 7969822193439333613606) (lf 2885902347)) (node (lf 12886327440) (lf 119857237147676) (lf 12886327440) (lf 12886327440)) (node (lf 102158438020456222074355730) (lf 1080969471202066496) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798679) (lf 7231871349203642138632) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509587) (lf 1671363) (lf 972875383026942002) (lf 46731190509587)) (node (lf 101717107957927) (lf 112162266054696) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 12818645087) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 801730896981164044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537319477261) (lf 963849490866176016) (lf 990899677141106756) (lf 33537319477261)) (node (lf 68723570860085) (lf 113261912113206) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 882795693293994020) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 738671709728833556) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 801730900605157412) (lf 4630814725)) (node (lf 100617059360903) (lf 109963645501464) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 9298086853637220974644) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 118754235899992) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3539321) (lf 909818391173873702) (lf 1171471)) (node (lf 102816619602099) (lf 918836589034422300) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973385285) (lf 138552156946556) (lf 5973385285) (lf 5973385285)) (node (lf 8121032761) (lf 8707664918298619166728) (lf 8121032761) (lf 8121032761))) (node (node (lf 98966046916740) (lf 1116992774085738550) (lf 8117450199120411656248) (lf 98966046916740)) (node (lf 35737953558581) (lf 1116998268757737512) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556701) (lf 990866691188293640) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 882798990016725004) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 8043591143241168617488) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 117660629778496) (lf 1564855) (lf 1564855)) (node (lf 129757741613220) (lf 909832139229970470) (lf 129757741613220) (lf 129757741613220)) (node (lf 3309861) (lf 6789203541226405904404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 990882084149493796) (lf 11208302727)) (node (lf 57728185999369) (lf 13690896408) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629963) (lf 1117002670965456950) (lf 130306960629963) (lf 130306960629963)) (node (lf 70926084186217) (lf 74773770108936) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187857) (lf 109962102702096) (lf 8707691958588081111082) (lf 1187857)) (node (lf 33538661834789) (lf 1135017067730141212) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 1135043458961997944) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599019) (lf 7453367386077380771848) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 131955086458947) (lf 8707836081472738623544) (lf 13745439023113)) (node (lf 66524816023593) (lf 117653516222504) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 107758515421196) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 107756703416332) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 14631403610) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1062947375842582578) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 828743702276407316) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155655) (lf 3244349) (lf 8707773011286746021908) (lf 155655)) (node (lf 417827) (lf 11677319192) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 810743596075876398) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174032212100) (lf 3309923) (lf 7231889380094826070054) (lf 79174032212100)) (node (lf 11745452199) (lf 1116978477548240924) (lf 11745452199) (lf 11745452199)) (node (lf 7583948817) (lf 1117002671636545600) (lf 7583948817) (lf 7583948817)) (node (lf 8389599333) (lf 738665109706276872) (lf 8389599333) (lf 8389599333))) (node (node (lf 5570453523) (lf 113260637044776) (lf 8707691962986127622194) (lf 5570453523)) (node (lf 828761849185206420) (lf 13825065000) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043081) (lf 981897974504915022) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653533) (lf 828743699054886924) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 7084252365015470014480) (lf 7748524331441874059332) (lf 14698127515)) (node (lf 138001260109995) (lf 13691682868) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 909808494965243924) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 129749620686860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342661) (lf 7453232293481722200100) (lf 1597587)) (node (lf 1026919682161262724) (lf 112162266054680) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 109963243061300) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 108858631249990) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 3178869) (lf 891803990382575654) (lf 13624270987)) (node (lf 131954281660560) (lf 918829991964557340) (lf 131954281660560) (lf 131954281660560)) (node (lf 981902380672499858) (lf 9150548936441364922432) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 8707610875103090622472) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 14631067738) (lf 1062947375842918450) (lf 46732801187861)) (node (lf 135802102669479) (lf 109963377033256) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 738665112055087112) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 891802890870751244) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 98965710602256) (lf 8707836091368343273546) (lf 51131384569869)) (node (lf 68723839311901) (lf 136351656640566) (lf 68723839311901) (lf 68723839311901)) (node (lf 860261) (lf 972867685841567780) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 747678906030800916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 7305739405685070168100) (lf 11074183301)) (node (lf 1035923583015338118) (lf 112163071459352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455051) (lf 1135006070466052148) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 129749620686943) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 3391869) (lf 1062940778773151782) (lf 5301723143)) (node (lf 133603213615283) (lf 900825489059872796) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995510293) (lf 117661166649428) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956054201) (lf 7748461248061741924360) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1677910035) (lf 112163072270400) (lf 7969885253729721565240) (lf 1677910035)) (node (lf 35737953558553) (lf 13422460968) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788973043740) (lf 81370235961356) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050865) (lf 97860561813516) (lf 17249050865) (lf 17249050865))) (node (node (lf 516123) (lf 112163608985616) (lf 516123) (lf 516123)) (node (lf 11806492703664705601592) (lf 138551351017536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 105014501376038) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 7453286327881157722132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 7453367401470543560740) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 963883575726948376) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 129756131049668) (lf 8043708257722201391158) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194349) (lf 6272559592575707807752) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143082815497) (lf 102265520603160) (lf 93465468174378) (lf 18143082815497)) (node (lf 3557187621) (lf 1135019266753396764) (lf 3557187621) (lf 3557187621)) (node (lf 118211661586583) (lf 1135020369486250062) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 8707745983091911983112) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846101) (lf 138552156905596) (lf 909834881834975292) (lf 48932092846101)) (node (lf 136901614297269) (lf 1135024762163740712) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832836769) (lf 115455096930316) (lf 14832836769) (lf 14832836769)) (node (lf 3285391) (lf 6979813388) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 810733698323546136) (lf 1318945) (lf 1318945)) (node (lf 1459221260487139394) (lf 13825114190) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860028456) (lf 909832140437930040) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162419) (lf 909808493555843092) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8707809040083765051412) (lf 1106053)) (node (lf 1466531) (lf 12885426200) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 112161863663662) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 945863680263340100) (lf 1941613) (lf 1941613))) (node (node (lf 109960827576454) (lf 3228009) (lf 7231925408891845099558) (lf 109960827576454)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 184725470298128) (lf 963882483328925760) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389304373) (lf 7969732104954111623176) (lf 8389304373) (lf 8389304373))) (node (node (lf 14161191059) (lf 12080930868) (lf 97863514685490) (lf 14161191059)) (node (lf 99517749035156) (lf 16107044904) (lf 99517749035156) (lf 99517749035156)) (node (lf 51133398278219) (lf 9150566958536455831630) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 909808493555515404) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 8707773037675025088580) (lf 14698111115)) (node (lf 1126004372998078634) (lf 119858847760436) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 81370840555540) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 6789140490831622602772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 6789167521225479897124) (lf 1409359877)) (node (lf 30239724199943) (lf 981883680853491736) (lf 30239724199943) (lf 30239724199943)) (node (lf 110514207752328) (lf 1135017069340753972) (lf 110514207752328) (lf 110514207752328)) (node (lf 1080994218402152652) (lf 990902975072010314) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 909820593553129611) (lf 3309941) (lf 91266444918822) (lf 909820593553129611)) (node (lf 30240126951443) (lf 7600869292068403839004) (lf 30240126951443) (lf 30240126951443)) (node (lf 5973385299) (lf 9298239982621621616704) (lf 5973385299) (lf 5973385299)) (node (lf 16577781975) (lf 7231889363602151653384) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 16913031292) (lf 945857082320977976) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 1116992771199516712) (lf 135801968418967) (lf 135801968418967)) (node (lf 990912328639266970) (lf 74773166522376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023663) (lf 801731996492808204) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 13691387920) (lf 1062964968028962898) (lf 85837127663780156267462668)) (node (lf 11658900734477227950108) (lf 13691732026) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693637) (lf 1062939679261450276) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 747678908983590932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3227987) (lf 8117396144929766834212) (lf 1105927)) (node (lf 22542605918217) (lf 1135012667535654936) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768011) (lf 9298239976024551850036) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 765686706262343688) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 3359103) (lf 801734199140040746) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 9150449837458353291292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 138551887888468) (lf 1761367) (lf 1761367)) (node (lf 136905708208312) (lf 8707691939896383438856) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3691175955) (lf 113263120769102) (lf 909828286778523704) (lf 3691175955)) (node (lf 66524279136281) (lf 138551887888424) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 91265840758796) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 101159096745996) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614215221262) (lf 1135017066924834832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 14362935382) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 8707664924895688933396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3391835) (lf 8707745998485074772004) (lf 1122313)) (node (lf 10994736881380117200906) (lf 138546787287064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 974963) (lf 7231790284410349322248) (lf 974963) (lf 974963))) (node (node (lf 10035172900632860393480) (lf 136352529055768) (lf 7969876238833885413418) (lf 10035172900632860393480)) (node (lf 4094107701) (lf 1116978477548601372) (lf 4094107701) (lf 4094107701)) (node (lf 1108004270019068054) (lf 136353133035604) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9298289549712696230074) (lf 945830695518486536) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252196339615170568) (lf 136352529055828) (lf 107759119401020) (lf 84628054252196339615170568)) (node (lf 1116998273120780468) (lf 102266258800686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17181671584) (lf 6980100108) (lf 17181671584) (lf 17181671584)) (node (lf 3350935) (lf 945863679390810124) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 112160655245336) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 14630469716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 107764957872188) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 1062930883168141332) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 990873288862040084) (lf 1597573)) (node (lf 10773348927599102173218) (lf 14362001432) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127008023109831) (lf 900822192135553076) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868458) (lf 107764958167108) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1812045835) (lf 3244397) (lf 7231952430489609371686) (lf 1812045835)) (node (lf 12953444497) (lf 13691486236) (lf 12953444497) (lf 12953444497)) (node (lf 50033483997203) (lf 1135019269169315904) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936099872574701620) (lf 6272640657369000624136) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 14161240211) (lf 12886237248) (lf 882803390479368242) (lf 14161240211)) (node (lf 65424633258023) (lf 819754091852234792) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 9150566962934502342742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 81370839941132) (lf 1056863) (lf 1056863))) (node (node (lf 15944730714125) (lf 864770297587630096) (lf 8707809066472044118084) (lf 15944730714125)) (node (lf 35738222026805) (lf 102266795671606) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 765702102982148132) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 7453223277486374420500) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 765702103586127908) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 112162400288792) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829174300683) (lf 1080976072835465268) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 990907373118521426) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 3424633) (lf 7969876236634862157862) (lf 1206973497100812292)) (node (lf 63225878470707) (lf 8855247889082935050268) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933445) (lf 117661436018774) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 801715504489578504) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 98961684070435) (lf 7305793459875714990136) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1135009369000722472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 909801897895477256) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 945847186716147724) (lf 2105473) (lf 2105473))) (node (node (lf 87971467575444) (lf 138548129792016) (lf 87971467575444) (lf 87971467575444)) (node (lf 516151) (lf 138550948364346) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 105014501015590) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 765693304540315668) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 891802890870947876) (lf 4764852231)) (node (lf 57727112241161) (lf 119860189937688) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 9150449851752004452406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 882780298318807048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3506559) (lf 7453313361573549899818) (lf 11745222791)) (node (lf 33538930286643) (lf 109961632448540) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215052822) (lf 1117012567778066522) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 945830694041911304) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 13691543636) (lf 945857083797553208) (lf 12282159239)) (node (lf 31339638497305) (lf 119860458373160) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 12818284556) (lf 14832738461) (lf 14832738461)) (node (lf 2105537) (lf 945857082320945164) (lf 2105537) (lf 2105537))) (node (node (lf 1564833) (lf 1117004867438575632) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 16913072252) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 882810542271004722) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260715) (lf 7453313349478921994260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 8117513238520078680100) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 1135026961187029016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 1135017069743407162) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7969660047360073564168) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 109961632047132) (lf 945849387216158762) (lf 1204243)) (node (lf 33538661720085) (lf 9298275991627431346204) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 1135024767532761174) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658067565) (lf 8707836055084459556872) (lf 8658067565) (lf 8658067565))) (node (node (lf 1946378251) (lf 79167521751056) (lf 111057654333500) (lf 1946378251)) (node (lf 1531963) (lf 11677630510) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 860278798225293332) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 1062957271447273484) (lf 3293449) (lf 3293449))) (node (node (lf 12953329821) (lf 100059182333976) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311429) (lf 131955757547606) (lf 125907840311429) (lf 125907840311429)) (node (lf 8255266891) (lf 115455096930364) (lf 8255266891) (lf 8255266891)) (node (lf 3473719) (lf 7969876226739257507860) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 8707754996888236507156) (lf 286725)) (node (lf 303139) (lf 117653515862040) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 136355548954736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 129749620351036) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740061028098951421956) (lf 3162467) (lf 1062939679261524004) (lf 9740061028098951421956)) (node (lf 11142112669538808283150) (lf 864776894657396764) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130855776895118) (lf 9298276008120105762874) (lf 130855776895118) (lf 130855776895118)) (node (lf 16309182643) (lf 6272631650169745866760) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 102265520603176) (lf 7453313365971596410930) (lf 3422740499)) (node (lf 101716973740181) (lf 12885426216) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248486510616) (lf 1135039061183922288) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68726792364093) (lf 747678904554258444) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 702640709391581200) (lf 1062968266563715132) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 102266661453876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 882810540257738772) (lf 942147) (lf 942147)) (node (lf 3195149) (lf 118754235842572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3227973) (lf 747687702123823140) (lf 1335435)) (node (lf 125356406513826) (lf 819754091852234776) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 9298023803242437673012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639757) (lf 909835982755938374) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033517067) (lf 3285391) (lf 828753597881057318) (lf 5033517067)) (node (lf 16107700398) (lf 131951865233436) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 1116998268757901376) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 7748380183268449107976) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 1335380) (lf 8707836078174203740210) (lf 29139004497941)) (node (lf 101717107957911) (lf 98961684070440) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 74773166129160) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 828752495148040204) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 981863889644093456) (lf 8707854102468317904964) (lf 33537050976269)) (node (lf 68723570860061) (lf 12214501430) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 891802892548751396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244315) (lf 8707601874500905631764) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 8707664933691781955620) (lf 10000343173)) (node (lf 127005875364007) (lf 102260219002904) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 963869282075836468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1062968266563772504) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3187075) (lf 945847188192903206) (lf 3154255887)) (node (lf 100617462112403) (lf 837755298235498524) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972254741) (lf 113263120121934) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120901689) (lf 828737102253850632) (lf 8120901689) (lf 8120901689))) (node (node (lf 810733704834072708) (lf 864793393975787578) (lf 882806689014251576) (lf 810733704834072708)) (node (lf 31339772813353) (lf 1135012667535654952) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846287716436) (lf 74773770788872) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658034753) (lf 93465468026892) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 9297969740255699828752) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 119859653066816) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 945860936248999974) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 801722101559345172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3178841) (lf 90166933291044) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 117661435084824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130306960629957) (lf 927853685638807606) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194665) (lf 1062924286097981448) (lf 7584194665) (lf 7584194665))) (node (node (lf 9346855575561) (lf 112161125957648) (lf 882798990016872490) (lf 9346855575561)) (node (lf 33538661834773) (lf 112160655704092) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 113263388557390) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599003) (lf 7748515291257270468616) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 136353133387896) (lf 990893080071340088) (lf 18143619751945)) (node (lf 66524816023577) (lf 136347495596072) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 108858027065356) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 108856349261836) (lf 3227907) (lf 3227907))) (node (node (lf 1564823) (lf 9298140877041540218896) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 16107798640) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 105015708975160) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 8707691946493453205524) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 7969939277134040809492) (lf 155659)) (node (lf 1351843) (lf 12080021528) (lf 1351843) (lf 1351843)) (node (lf 12027736546106338197510) (lf 918836590242381870) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 909834889686761540) (lf 16846250187) (lf 16846250187))) (node (node (lf 900799099506311300) (lf 3342691) (lf 765703203097755686) (lf 900799099506311300)) (node (lf 11745452175) (lf 1134992876326158364) (lf 11745452175) (lf 11745452175)) (node (lf 22549495886) (lf 1135017070146060352) (lf 22549495886) (lf 22549495886)) (node (lf 8389599317) (lf 7231862342004387381256) (lf 8389599317) (lf 8389599317))) (node (node (lf 10134659219) (lf 131952334995496) (lf 882803388063383602) (lf 10134659219)) (node (lf 101167217918116) (lf 688168) (lf 101167217918116) (lf 101167217918116)) (node (lf 16711885001) (lf 8043744299713359953998) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910172) (lf 81367887151116) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627475) (lf 900805697044971536) (lf 8707755023276515573828) (lf 12550627475)) (node (lf 138001260109979) (lf 113261777895476) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 945837291984273428) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 6125057704176870785044) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8117315080136474017828) (lf 7158066364012550996100)) (node (lf 1368103) (lf 927840484519739416) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 963880283500363828) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590605) (lf 1062958370959122502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476885643) (lf 3195253) (lf 945847186716327974) (lf 11476885643)) (node (lf 16107700368) (lf 7084360458003596869660) (lf 16107700368) (lf 16107700368)) (node (lf 1089988771729391762) (lf 9298122889031309770816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 6567806576947399835656) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 16107462768) (lf 882806686598266936) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 112162400288808) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 860278797419986952) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 909817289648668684) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 100065222246416) (lf 8707836095766389784658) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 138550679928886) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 990882084351082532) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7231871355800711905300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 7453313358275015016484) (lf 13221666949)) (node (lf 1035927981061849222) (lf 105558753935384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 8043744285419708792884) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 666607512983797768) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 3416479) (lf 6789203553321033809962) (lf 5301985295)) (node (lf 133603213631667) (lf 918839887569354780) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820693) (lf 119860189937748) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477912) (lf 7969822176946659196936) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1677910023) (lf 1135012670153392192) (lf 891813888269008952) (lf 1677910023)) (node (lf 66524816023607) (lf 117661166649384) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287667228) (lf 105014366601228) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2105597) (lf 882803388063301644) (lf 2105597) (lf 2105597))) (node (node (lf 778267) (lf 109960827142160) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 1671368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 91266445205542) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 7969795161945964691476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 7748515306650433257508) (lf 13355901063)) (node (lf 1400875) (lf 981897974504865816) (lf 1400875) (lf 1400875)) (node (lf 129757137707210) (lf 918839889582620730) (lf 129757137707210) (lf 129757137707210)) (node (lf 17248952557) (lf 6567707497755597504520) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140957193) (lf 13691543576) (lf 7305793452179133595690) (lf 1140957193)) (node (lf 3557187605) (lf 8043708243428550230044) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 117661435084884) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 7748542312855034740744) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 113260637093966) (lf 945863679390810172) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 1135043453861691432) (lf 136902151184567) (lf 136902151184567)) (node (lf 17181671640) (lf 118753631862796) (lf 17181671640) (lf 17181671640)) (node (lf 3293443) (lf 129749620326412) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 837755296490422296) (lf 2214830105) (lf 2214830105)) (node (lf 1459212463387459588) (lf 117661569302606) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 972882535221231672) (lf 1925227) (lf 1925227)) (node (lf 3195187) (lf 972858889278554132) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8117540251321749930004) (lf 1138821)) (node (lf 1351717) (lf 1638424) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 1135019267961356334) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 972885278027612228) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 109960827576452) (lf 3309929) (lf 801732000116785190) (lf 109960827576452)) (node (lf 96218744414351) (lf 102265050841116) (lf 96218744414351) (lf 96218744414351)) (node (lf 22549495824) (lf 981896881838440512) (lf 22549495824) (lf 22549495824)) (node (lf 13724936103172049240116) (lf 8117306057544056471560) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 12013723795) (lf 12080144436) (lf 1062947375842558002) (lf 12013723795)) (node (lf 101167217803412) (lf 16643981352) (lf 101167217803412) (lf 101167217803412)) (node (lf 67626072694811) (lf 9298140911126400680014) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105000063196) (lf 945837291111350284) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14698373275) (lf 9664004112) (lf 7969939303522319876164) (lf 14698373275)) (node (lf 1126004372998078618) (lf 131953475846196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 1062930883168165908) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 738671706776043540) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 765702100633337892) (lf 2483101701)) (node (lf 56628540203047) (lf 1135006070465789976) (lf 56628540203047) (lf 56628540203047)) (node (lf 118760746303624) (lf 927853685504589876) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135039063399416012) (lf 111057654505546) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 15944059559947) (lf 3342709) (lf 1062940778772791334) (lf 15944059559947)) (node (lf 32439150206995) (lf 810733700471226396) (lf 32439150206995) (lf 32439150206995)) (node (lf 48933972369429) (lf 9298276011418640646208) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 7748398197666958622728) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 112163273687086) (lf 972878680487854136) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 864793387331960872) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241050) (lf 882810539452432392) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2023615) (lf 828753594659684364) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 9664364560) (lf 1062968266563846232) (lf 85837127663781805736230924)) (node (lf 11658900736126696718364) (lf 12482936890) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693605) (lf 860280998456541222) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 8707610881700160389140) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 828752498369429540) (lf 1006706695)) (node (lf 57727112241189) (lf 13691846680) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456770) (lf 900822192269770806) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 801715503818178568) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3383707) (lf 828755793951522858) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 9298023790048298139676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 981902379933450326) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315055288) (lf 882780298319200264) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838921751) (lf 131954818441328) (lf 8707773031077955321912) (lf 5838921751)) (node (lf 35737953542185) (lf 113263388508200) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766861) (lf 93464864047116) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018049) (lf 882806686598234124) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 112159850397712) (lf 1319067) (lf 1319067)) (node (lf 17248559289) (lf 14631370842) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 882798991828877354) (lf 16577781959) (lf 16577781959)) (node (lf 3522857) (lf 828743699323617300) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 891802893152731172) (lf 13745036271623)) (node (lf 102816082649227) (lf 981902372551442456) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214727) (lf 9298023806540972556346) (lf 5302214727) (lf 5302214727)) (node (lf 1007731) (lf 7305577260705321746440) (lf 1007731) (lf 1007731))) (node (node (lf 9731956873) (lf 10940022812) (lf 8117450191423830261802) (lf 9731956873)) (node (lf 31339638464533) (lf 1134992876326518812) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 138552156323924) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072701) (lf 8707809033486695284744) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 1117010368419266646) (lf 1062957271447273532) (lf 84628054252200188107210760)) (node (lf 136351858475188) (lf 105564793733166) (lf 136351858475188) (lf 136351858475188)) (node (lf 17181638816) (lf 129749620613132) (lf 17181638816) (lf 17181638816)) (node (lf 3178761) (lf 972885277557686284) (lf 3178761) (lf 3178761))) (node (node (lf 4362346521) (lf 1116978477548142616) (lf 4362346521) (lf 4362346521)) (node (lf 125907840344261) (lf 16107044948) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742763) (lf 107758515421244) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 7305793440084505690132) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1062930883168501780) (lf 1138823)) (node (lf 10773348921001831055364) (lf 14630469656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 918836590645035060) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441399517284) (lf 107759119622212) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885787659) (lf 3260781) (lf 7305739406784581795878) (lf 2885787659)) (node (lf 16174817455) (lf 113260167282716) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222141603906) (lf 7896134310629814681664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103171109584948) (lf 6567788562548890320904) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 14161436819) (lf 1638563) (lf 8707746006181656166450) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 837768490630152232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 9298140915524447191126) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 1062930883167813644) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025421) (lf 109960826781712) (lf 8117540277710028996676) (lf 33537051025421)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 860288694903832612) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 7748371182666264117268) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 6789203550022498926628) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 963870381587218456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519692063694914) (lf 1135019268364009524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 115455701016658) (lf 7584211051) (lf 7584211051))) (node (node (lf 1206980094371930122) (lf 3449251) (lf 882796793409601574) (lf 1206980094371930122)) (node (lf 92487031319406406334308386) (lf 9297969746852769595420) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 46734814781461) (lf 119860459274330) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147497) (lf 7231925392399170682888) (lf 8121147497) (lf 8121147497))) (node (node (lf 810733704834072708) (lf 98961684193332) (lf 7453367412465659838520) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 109964048203816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 945830694914506760) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 91266444738572) (lf 8658067577) (lf 8658067577))) (node (node (lf 120957017759898) (lf 900818891184701456) (lf 120957017759898) (lf 120957017759898)) (node (lf 516143) (lf 13423345728) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 882810541465698342) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 7231889370199221420052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 909817289648865316) (lf 4765048839)) (node (lf 31338833158153) (lf 136352864600088) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 112163609296950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 945830694041518088) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 3539327) (lf 7969822195638356869162) (lf 13892706439)) (node (lf 31339638579237) (lf 981894680399265820) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 1135026966287581274) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 990866690986704904) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 13691805780) (lf 8707809059874974351416) (lf 14429642887)) (node (lf 66524279119913) (lf 131955086458920) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 6375833612) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 972878680487821324) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 1135019265948090384) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 13826097230) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 882803389875388466) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 7748461254658811691028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3293533) (lf 945846088681275428) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 1117024657037197336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 1135019268766662714) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 8117233999950018412552) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 1116999920441557020) (lf 972870984980430890) (lf 1543675923)) (node (lf 4094074917) (lf 11677319208) (lf 4094074917) (lf 4094074917)) (node (lf 48934106603545) (lf 1080983771027472474) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658067517) (lf 990866691792273416) (lf 8658067517) (lf 8658067517))) (node (node (lf 3959660571) (lf 9663873040) (lf 990907372917112892) (lf 3959660571)) (node (lf 33539064487979) (lf 117659421818926) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 765693306889125908) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 108858631045132) (lf 3326217) (lf 3326217))) (node (node (lf 1319069) (lf 105557411561496) (lf 1319069) (lf 1319069)) (node (lf 1026932878649893058) (lf 136353804124246) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8255266859) (lf 118753631862844) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 8117450179329202356244) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p37230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cc86f85f7040e026400f85950b1a09cc141824c8803087c7af803d0166437c2fb8615042e1714103801f002e16a42c9858d0b9e095c8e087bd0ec2221c2c583dd229a10b4212844d0801087e2d485950b26163c417921520a6081c92d9257228616fc0259165005e48c47f0804124c6487485285cf043e1ef43e187610eda221c459923922c2215c1ef85f50b15487641785950b264854829925b24ae450c025802f24c648c47f080410b7e459410385a90b1e163490e921f049a437c14185f704461ef43e187610eda1f6445982732472029c8b08857a2a6118442b52638cf219ec8ac811f2211487690a905324623f84020882f24b6081c2d482210f861db445987c10ed2227492b91430b7e459490e923924c6458291cc701099e1a7290ed21520a648c47f08041105e496c10385a904421ef43b088870f861db42c992572286012c2df9165243a437c2fb923922a60f7c2c585cd24d2453291cc5a90b26163c42bc85708b9487641785950b1a4872918c82f0b2a164c90a905324b6495c8a1804b005e03f410385a90b1e044c884867b246208743de87610fda0b0c1be926721be0a0491c828d214948e62c7882f242a414c92d85950b26495c8a1804b005e044c88480fd040e19ec2d485bf22ca48c410e87bd0ec21fb4161837d24ce437c1408283022a456491c84b922c2221c3e483e10b9e162c11f85f500be454c8a6846124d310b42005267a42a414c103882f0b2a164c92d92572286012c0178113221219ec07e85a90b7e4594918821d0f7a1d843f682c1063204548ac888707c216342fb858b0b9e093c852421d840e0872918d21520a620bc2ca858d1bde095c852824d052648c2932c207007a088a91cc7c30eda22cc91c9136a4c71184930d15324bf199c92ec5f50c35496e2ca859306060bb47f09109008e044c0175257a42a414c02283db040e495c0238fe1242620ac3b887c5241d495e90a9053008a20bc2d485950b2600bc92b882b0ee21f14022913724b3081c929c2ff0445485641785950b26012401785c3228616a47af803f242a494c92bc3db24260fd47f084bd022a4562929c8270ed2227492952558bee186a929c5c122ca44dc920c7030c3948562e0866722c920be4179136912717042df9053008a450a417c82f00ca429410485a9242a414c12b804505fe450c2df91651126087290ac82f0b8648548a1482f905e0194852821f228649048298067229a0f742d485c122ca0fc44138769113a44dc38192518cce1872927c5a90b824594926d24924971c0c89b524987e2187c923c827248b22e444e52438cbe0aa2920c065214a08242d48257247b48a4110421f841216a42e1905304ae087a417c067229a0154010882f228648f491fc5c320a548f6010805500ce453441791430b7e45943de8761110e1f643e48065214a08242e683dd0b5216542c8825704820c6491e90df0bee162c33d910905b20df413a809f1ebd20be3e2877110561ef43b0882f0b9a0f742d485930b2210441f984d5097a12bc8ac523d80ce45342e68065214a1ef43b087c900aa082412b823f050648ee2ca858f04f9224e03290a504ae16a4449523985fe48de381869c91271efc3b2889300ce453491ac5cd2467199c2f452318b2a164c023802f23f603e4046521f8b2a163412b921ea45f16a41f8485790ae133c26091610a3e456242bc8571166482c34e870122c148b63b688b30d3948ae10385a9044648a617f9136a44f1ae40b0833ca44b456428f84b0a44720ec4638822a443199c30d521fa14a4876146824c805316fc8b291630b52163404c83df0cce00a430d91d9088500a6014801f08ea11dc90dc425229948662589158a42f0f6c1f89215807e3d7a909c5b9008613441fa52118982041409b520f8b760c0c111520d8d72058427a520b8a26147c8ac83e10cf204142515209826e481e3e18799914e1e62902c83b118e1e12901c1530d4247fe0bb86c902931e9444288c282871b243fc88d71175025e0a480190285025604b8015012918861f391fe8c3b18842bd861ca40347ec09f51ff8c2602cc22d51fd8de20e523e7c57f0bd1001e00380050f9d47ee088810f03d5477632d84868e330f8c20047178e2e1c9c38c40098012000c8ee47cf8cf60b023bac7750f9d20de4418836a3f30a3415451f7918e20ea8fac3e3080d47ce3b0882ea3bf001c00282e923bd47c61f185c3080d47be46387d8a3db0b6c0a351eb906220f28f4c76d10ad479e004800123cb173420751e388ce101a8f0c7651125477e1bf867b05851fce3b687f290631d9441851dd8bea110a112c20f061608923f7c3e308091f2e3e588c90fdd210e22188430fbd476e30f91d99076231c44c51d791921f2a8eac20f0449474e089814690871dc44214229841e08a28e8c8c70f911f6e45c87da845b083c11651cf8b9e17aa8e6c115028d18ee0ad815f005d18de31d858f0c6d472e0ae8159005d4726038824e9197200c46b88ca87a30ee41e8448b8e560f941f3848aa38f06e40dd81eaa387076c0f081bea383081c10f51bfa382470c8df51c185ea47028e2c72d0e4e062c1cb51c385c60be482051bfa37e470617482ff207d46fe82482ed220146f689c8667227546ee034806d03d546e68dc91bb006600dc78251bba37239a401e8e4ea37300d401d80411ca1) (ReplayFast.packedGroup 6 0x101296fc64d0c96169a96ec187005d22f645f88bca5b74b6c96e89ff069e27f296ec36706aa2caa96dc36906a60d9451c52d99dc239940d38e80a5af4b5c96c81ab035a393a96cce7f034e398a96bce731cb606a476f52d580ca4b4e023808ca4ef170c93b52d18fda208a967c3db008604d493c83f2895f1a1c25752cd831207aa95fcb35257d2eee5dd8aa8a5971ad420c84f6895f047c25752c99ed23c3c25f8f64a58f0f9c30985a697772f2c1cf8bba872f0f0c1cb52c580923176032808c880f11842034b3598ba0d8c1a68b3498bb2d141a88c5ca5873a8c73581a71ca54b060288406a57f2904504834b14a54af608a84b0a5774ac495952b9808e050495bc02101194ad616c802f04ee064c1cc52b380ca093a958c5d90baa1cea160c20d0581320657a8c81073e329a957cbff09363012956c3e9022a12ba955c6e9072d4aa62fb820b105d4a9e3a883d8a54b0fa425752a394760d2c52552a18b8208a294fc8970efb220c3be529d808e024a94dc0c705150e661e18398a5330f0c3748398a52f062c0df52958c2602cc13f5293a50e4a32948c5af0bd54a3e32c86550b4d0fbe1ed83eea51b082c04f8274a5171d642bb52898b5e0fca943d1ef0f094a1639787270dad210e1ef860110864a02941c03f07e94a0610580a704e90fd62da83f49057220c415422b8b860144115527f820a010418184c1241e481e90381348f37220c3cd527d86d21a6a93dc3db0352484c4499279905a1e76409879ca4ef014411452758aba15d2939cef3097a3ba2938c4cf09823bca937c5970b321bd2936c58f0b221bd2884c5db221149ae09681b0a4d31ccc398872f048e0d040f2829aa4cf035c243526387821d7410283d8a4c31d742ba525b8c8a0efc0638288a4af1d0c1e7524f87b616d41f8524d813e087a925c5b30e06187a91fc5b70bee082c04f926504e648f68f787bca4631fb43c9522f8dca1d2c39d521d8eba4872915c16b099204d2912c29b015a038422d47ed918e1fb290fc20f06160134115521d840a15da90dc0d701f541d62d99074a433047c2594321877a0c8290bc03907e201fc90ac5871049482e01c83f0a3bb0f9403580e1085109361088071052a09328ecc325221147260c6818908b1458640a87e191ae1f828a9c1dd03d203ea3d5c8cf0f55074635181d08dcb1b9437185a6a29b084412651098422472286fc0e123b907461de82310c8a0a2c0e8832292d70f0c378864b0e7522761e186f30e75070e343811f05a907060e081d7038520be2c5882f0c3d224e17784d1020604da3bcc5b104411dc62e8805f08211da68e08765810216263df858791921de2014d16300523b3c3b2905304c616242d487710b7e45948e087c10ed222742c392608fb3066c28987c98dee158a3b8c0291d9e1d948298263040e16242d4923d00523b3c8a185890b0e454c1ef85a90f8a1dc441583f08ecb00a476785890b0e454c1ef85c3228616a42e091650bea493236cc6e90e751b5636c87290da9162601c8037247e450a2c3c58700523b3c2d485930b1e16241ed83e1228645642e185bf20a6459413187d908ba147c29591610e02199c4b589650e9a1c3a2c4c58700523b3c2d485930b1e16248a185c30b7e414c8b282630fb2116c7af847504c647043df8765108e1f223ecc46122c21c0433391c10c3a1d8692287c08b13161c2c9858f07d648bc41587710f8a1d842c4845d0fb2170423947d980523b3c2d49053040e098c91e45898ec216240148ecf245e20943b2877907d61f6422490df0b82224c1319052a1bf45848b287010872199c66a8cd10e9a1b9c387489380523b3c7af843901de224c0404def90be235c3cf48938b26163402a805b24351f662c4802907d637ba3b0c589005248bc4128765108e208c3b0885107d61f64289851f241645647f08679094603f40869109112637be21c8cba912711942ac85c5009a0c240a347d98b0e00a476785930b1e117422f846508ea45947af87c981de199c249458989a2132c25e8fe122c2456408a88928b0f16a42c391430b12485a3b6c2632381162641387690f1200a47678f5f0132087a2c3c0291d9e3d7c01980990b52170c829840184c647043e087690f12087e01980ef017900a62ca85930b2216346f7821f003e009404c80290b02160c2c486790cf6456488484012286170c2df905322ca161c8a980b321be3d7c01e922b0f7a1d843e487d904ea1db41be90a505b2095c18c824100be4534216842709da13ac19f4587843e10048a185bf22ca00a433c91590b0e160c04c80250b52164c2c884b10a26199c22291d90c3510062008f5ea3db47cc411440187d600a42c385830802171401f924e9127164c2c884bd244900a601491651ebe10062d4821f0b7e450c90b882b0ee21f1441387690f1217048298893040e026401280170182483c111819b23da3f82014c21f0b5200a482985c32286485c4138769080222748a980b321be20ee2fb9220880317d410f802920a6170c8a185a90cce1004925861688030f6c04c80250b52164c2c88899113a1d843b4883b104e11141f68513097a4862014c615043e16a410382170b8a10041ef85f5005210b48a686670b9a186c42bc58b105f22644638886805317d40144401a2a63d7c01e8401214a1db43ec87610f7a48aa3b6c21f22a6)) (q (ReplayFast.packedGroup 6 0x1b7c1c453538eb215d29a8c60904f54d3e3a1934d87a24d2e38488a5102d4d268f0889aa68f1d3c2ad9310a68b1f1c4165343879e4d069718176a67f472c19f533d825205ca99dc6a702ae137299cc8730f514cde3d587b291a71c243d7c7af11a54cd60c1851ca66701948a653318b7e0ffa98bd31707a14cbe0a98176a65b1d0c1e8532b8b82089a994c5db084d4c9e0f080faa64b4c343b0861ea647113405a527583fe49d2990c1970de614e298fc12903614c763a483d0a63715542ba53198ca219c298bc79110394bc62af92f0a62b012411648ab903e22aa989c75f10454c461018574a5fb1eac3d052f183fe15d2972d25701254b8e3d2881ca5b7060436e92bf8936146a95dc55109554ad6323828aa53747a44145289911e1daa93fc6dd0a3549ee0ff85768f6b20ac3da5259815602cc243525780c2018c0f5524983aa222a91cc64f091148ae2dc92fca44b193c3385217882613da907c04923a9482e00a8021028d480e10a92b4a3cb150497248df87b6492246ec2112575236e1ed921691b30f9c91241d186a6074246bc5012405235610892f0919f00d491548cd8b6648e2464c56525c5231e01c92889087029c421440787ce101a45fc3bf253522e696d92be91670ee492b48a9840e49fa1fac3db07e9229e1ed920a9127010c93d488587ba4792441c041241d21de2dd92588ef3081c3bc48218086224a10dc20704350f4e1dc83d285130efc1444275841609d2139c20b04e5111e1ef844688170f74205441187ba1042191c3bd064509061048240847b082411e423f841208fa11dc2090475090e104824285170efc1454287877e0a1a221c3df08850c7e1de831e8443081c1104223840e088a161c20d05850afe10682be879f0ee41e743cd87720f321e5c3b907950fc61ed83f087db0f6c1f644a187c21282206c3dd0819103e1ee840e893f0f8424f44a587c2129228ec5650a3914662b285188f4f20843d3481f9042207a400c82110011fae41087ea8faf20843eb41d5910a075242ec88510b91eb644287ac9027221443b4791910a1e423d2c8850f49004e40980129023204c40847c790261f1a3c7c8130f1d1dfe409877e8fef204c3fb476f91061dba43fc88310fd21be441886e909b220c426478d91061e3242cc88310b11dce45487728fcf22a43f347d591521f52431c8bf10c502a646780a8914b233c4664875919e21d2402c8cf1009221e46b88868f03235c3c0487391ae21ca42fc8d710bd200e46b88028ff3235c3fc488f914e22ca43ec8a710f921b6453886c901f229c40741859172061243dc8b910f5212645c8848907f22e441f480d917220323c4c8b90f111926464864890d3232443448479192211a3dcc8c70f711d7e463875e90a3231c428472591be1c92446c8d90e49222e46e87249113236c392488791aa1c92324c8a50c91162e445858a8f7722242c547b9910e162a3dbc88f0b151ed6446858a83ab1ee40ea47b18f6e07523d3c7bb03a91e0e3da81d48f031ec40ea41858f4e0612054c78101511dce3c180a880271dcc009476f8ede004a3b5c76b00251d9e3b380128ec71d8c009475f8ebe004a929c2070b66494a987c04f23e90e1e1dd838687130eec1c4451b8aca146a26dc56709b513662b384d889bb159c26e444187be1102222c3df088910fe1ef843e89470f8425152f584264bd28f1c3e323c54b861e192e0880b0f8c20252a787824a9a959c21125654b061f192c0a58f084c96352ab87864aaa95ec3e9257947662ed91d8a503180494051c987ce472290cc6872431484e1ed9212a61b16dc932477187ba1dc28fec3c323f90896026822485370f1c14d4227841e089a13cc21304f109f6109827c84f7084c13d440387c6100a1ffc3e307fd117e1f3845e88b30f9c22c445787ce115a19dc3c506750cfe1e2833e86830f141a044ab87d212aa1cdc3c307350e561e1839487270f0c1c9424f8422093a125c21104950946108825084ff084c13f42d1842a0b4216ac21505a912ce1f484b2895b0fa4256424984220922213c3e5084d0ce61e28338867b0f1419e42d9842a0b62169c21505a50b5e10a82d68503084c140442987ca10a2212c3e5084910861f2842088470f94211445b87ce116a22ec3e708b912c61f484b087b30f041ec519787ca465a94ac213252908ae107822a838708540e15227878a489a985c103058248c409b530988ce18e23d1c8bf0f4509362ed824c8f671ecc0ea5307826e4c1693c83f28fa722fc3e953038ffe219644288648ff722fc3fd5301a5f21a6a97fc18b03794bf634d92fb87e64be641588b4a5ef040c96752f5851e02ac13e52f38f3622d2978c06901ba4532977c5d90da1478e2df91e2a547188c31485a6a32f01c42ed8428a17b085437486e305b1037606e80d9005d0fce1ed83f2a01f403c25a84c9098a3fea807d00f098212f47fe500fa01e13448cb50bba17642f4500834d165942f61b192a2a177292c62c8351167d12be1f484ae9f6742ec85e84d11f6542ee26484c51f5d3ec69778fb109a242ea977c4c1097a3eba976c20f00924acc2c68228a5d705fc0d8519989824662974c4d10982466a973c19501a207aa972c17f0ace4b8c24d887310ea235c46787a910c206c40e384da8f5f20843d752e383061b8424d851aa5c31ba41ca44058096) (q (ReplayFast.packedGroup 6 0x4d843bc4dbb8ad2033c0ea4db790621d8a6cdc67b286135f642c87c49aa71dbc3e24d2f8b7e47d210ecdc71afa511c6df8d2f009e47d4a238dbf1a5e087439987390e5a16fc6e686711ba21c3c3338dbd1a0d34be6dd8d9b1a5e00f46a94d2fa88e36fc1e183c71b9637442df84631aa637146e18d2f0bde180413d8db69b8736eca198d9a9a5f0284a238dbf0f7a1f148fb878d088602f423b80ef1b8634bc9fbc42d0809372e9fb8d529b7b08746de8dcaa7ef504c6dd8d9b0b6e08746e593f705b64c343e092450c3e36f63838dbc9b730f1c1e082a4843b36ec6cd93f705b60874a218dbe92cb019c049421d9b8e35f402791e31ba2512c6e68667282636e439c872d0ce21c6498785a91b76366c10393f705b6259430d889911461ee43e385cd043a370c131940aa897371c6be8dbb1b364fdc16d94471b7e013c8f184611ba237146a985b7282600f498680a128931ef43e287c123ee1e349228443017a123430d54479b76366c9fb944585b6510e2de8045044651063e2943f90560fc2a1bd375036150d63e2878d01814dce9b982229b9317342054dc79b8e13446df8dc90b7e3744a0994351b9a1f049228dbb1b3616ec9104dc99b8e13446df94350f8a37343be84c91b9236ec6cd804127f2354c6978263286e0ffc2158dc300b650f60778080a86f371c2688dbf099237249fc8d2f099e372c6a994350f8a1e34a1b543b89be50e60338426a86f11846e294258142087a6e3cdc7286a4fdc16d8dbb1b3601043e2879b284a04da641c39f075a320aa1acdbb1b360104a19d4330b623732a19cdbb1b364fdc16d8222a8631b0c264869aa85f0e9c5d847a58ffe1e940b9542d8ce20a9aa12cdbd034e354a6dcc67b284a36e26e3c1050206371c6dc942b87860f14a14c11f0d0e0b62a13c04b080550961e183c50ce619e416c811f1b8d504e2fb94131b6d508e9228618a843086ca0fd40d0179507628f85628fd71fac392541b84f609e42c78017045136eea0d8dbb0e5a1cdc6e686d10d8a288c1e283c11669506e9fb8305061636f46dc8d7d1aa6506c93b8dbea837069c33d810327ee0b6c1ed84d110421e4c3cc87ed10520b0c941837f1ba236dca0cc3c3078e4d4293ed27d0269505e09a92f30d35505604f80c0a8270f0c1e385ef0bea0a040598dc4a8230dfca07c5f7251950363c487c0a81710b469754078d862e62a01c5bf08ce0ffaa00c5cd00b610429ffc4df25594ff633e810d09414fee08a8144a7f310c420253f7a7f236e49fb9402a7f34fe46cd83c507824ffca0153f9845a36e41158dbf28164ff41e283c127f635f4a03804309a2500460d867b05821fd43f6879b115a04d434d836727f108b61e183c505a60b442c88019045950069fb82ef1b714fee1e183c507824ecca0193fb1b710dd6a008374a81737342d885af1b3608ac6df53fd878a0f041b993fca81319ec34d540787860f1407e810305a236e2981d30309b94ff69fe83c11b765016a02834b06a228a2a02c9fb069a2c82a01c3c507823734a008b9906ea1b146dd54018e5a0f1439b83c106e61b429ffc2df27f14ff69fb8db9078a0f049fdc2e327f30dcc6dd53f787860f1416982d12766164400c8d7d045a0c0c6cd53f5878a0f1c9f9c06504914f4e28093d2a7e30eec36f8886983b2ac461a83a718394fbe9a291c0a6c71a149b153ed8dbe1c229f5c75926214fa6101928aa7cf1d7c3c98134a7cb07ec0df53e380b200e404193e1a42a0fba9efc1970de614da369c7550da54f7606880d3005d4dee3a7937a870f05fc36f8386a7b7081493053d98d6e0d029ebc2030aed4f56353815706454f4e0a986a109b54f463fd8806a79f16f41f948d3874e234a163d1cb005e0b1c19e53cd86aa05443518322a797058427c53c982a2054c5d453c7830e06f29e2c11d023207aa94bc1bf252e062413f53c3808e05029bec3c3031607aa670c0df0c9e4df2664c18b0731274e4e98ce1091a33229c3c27d0ca64e1a9e0c65b01c21222991c0db26454eae0ab93aaa77f013c0a253bd8c1209f299ac6e12669496e0fc925b0e921f8440a83d2a4d706042a0926aa777078497a8398a773055c35381d50ffe0c820b7c7830f4605ba9dbc05904811e8640287a0a76b056419c53b382260b429d8c16109ed4ebe19093ad90021c929d5c6a706414e9e22493a6a5fb4e940bb41afa5fa06ba9d4c1570d4e49229d3c7270e5614e40f0848691a705fc36f88d303654e963d18782a66f4cdc0d853a3807e4e861f8939f817a4e763c7882ca737478441253978382470c0df939701f54b7624481eb082e4b729ccc1ff26a54e5e023808926dd4e568fd8144a6cb0f0c9b25393808e495c01753919fde13448b8538f808e4e3692b808ca717012c38c53898f4620641e953878c26121a38ac74d0c5a1c529c2c41709094e0e0238144a70306342aa81bea6ff4754113801724754df620b84888e2b1c543988670a6f7156c2ba537983fe15749a94519893614629bbc3d103664dd63d6881ca6e74d141f952f18e9e4bc29b8c6810d754d560bf9354a6df061c0c4802ea6ab0e9c9aa536d83d60cc414d536b8c3e4da63c788a2a6cf1ac439d53658dda0e5c9b1c6810e750a263238288a6c317ac9afd1e10f7d4d7601f80c0a6b71bc41cc532d875a4cb29acc73505354d5e3988398a6ab) (ReplayFast.packedGroup 6 0x144018801708f61df49d78e910142526474688830f2e1e24060549b8a1e4a2aa4cc05100961df40d38e8ca87b1b0c28253af898219e4082860708ba144c251885b0f3a3a34441c301034e48423bec031040e0c0c3be88830096013c96b4d978c1218e2441c2070062365c4414fa38c1218d2780c28d2779365e2dd8303098219e40828d96910b1ad42d347c98c0e116a23dc04b00a200c423d8e991d3616b4a58447b898219e408283030b7611ec781930d0f7a1f143e188510f36223c2519211119a1a74289819b0f923bfa23dc5bb0606130433c810508f622147808d791b2f1ef43e287c310a21e6c44784a324221f6434e4d79840e220a6a1c27d0b2e4532442c303040e20060d4877da4221e643e188828a3b184c22e447b8b760c0c2608679020a4c3490394af0f7a1f143e184a1094647dc3cd888f0ace054c28992112862233434e869b033606840ce86f70dfa1be436286bf02ee158c3cf8d4310e6221c3c0851d08f652d2392c5ab246a17f69af91c082ab012c028804f0062006400b80150b7e0ff41fd8cbb09820552200c0ef01850c7e23a94b4843f028405e41558b1a055480f8fa51d023c74a4d930d0f8a1df43c6821f04aa3ed48a68283051a48fc7e0421f9e3a03bc10f800b010105562c681551d0639a472794b3261a1f043df924523c217f412b8e6b229a0a0c146923f1cd905562c8858f0b5216344428155063e163c2d4858d096a12e42008f9d1f423e8c22e845b0a4a144c6bc84750cf2163440085fd11321c944504d799af2099412e8f951f1e093c8a68295065a2ebe2b5873a900311d444888970e4b47cc428878d295a3e6c21384d5293212922fec5a90cce187434785ec8803098c8e087c50f1a10042fcc00b043d100613191c10f8a1df4a1e431f9f4e403433c82630eda117422d87bd0f8a144c23a91f310a21df4a569007084e135425280ef001a02020aac3e1014210047d38679040e1db43de87ed297615fc2fc85fd0c023f0c0aa8fd505da0434161875f06fa0164140828d1f6d05567d3876d0f7e47843e1888f0f7a474413182070cf236646cb83e105620c7c02c94a50ebe0c640aa82d5062e0d0c2f586c10d7e4eba18fd4bd04c63edca5485eb1f6e0ac46cc8d970d8a1b0435f868f1fce1c941928801063e2ebaa54c6f70d2e1b14a548fe6a97b0bfc7fa54bb8eda1ef48fb82070cf202841f087b90b9a401c2128475088512769d683228803100424e91f71132497aa5bc28d04f912762fa80a107c252d42228475093612742128f9b0b9a016c20889511b6d100605084009e271e3410f48858b1e16a42c68f1f1e0a098c25a94b709723c643de87c50f821efc78d91f30efa49148f094bb110a3c4aa5dcd4b084a109c273925f1e2a1174a5cc52708fe15b40f554b7a4a63c3aa5ac0a10bea110aa59c2ff1ce552c6a558e8ca95f081c42d87c7110552b62e6805b081d52ae1809237034e22d43cd9210a9530c9412754a78dd21c42a52c5cf276d528e8eb8762a9430c9416a549f8f3a04d2a4ec679020a081c18188830f7a1f0c428888f09421a6c26a86bd0a21526e17f8ff2a933003c10f5207a40e4c32a4bc0b101660e629e5c6b927955256210842900ce10e2a49c0450445476e05085f523b6110a406c5bb05fe088c1da880d0f81524601e80371cb9523e28f92bca79f01149e74d6b858620841d3869c8f9708742bcc2571c3908f66b587bd044215f42bc82c10f9608f26b5d1d10fda35aaa46d32d0f022052a45c42f011d4dde0f99376a9131b2445e8806a90f36ec44554858bea187a11bc21d04120f0c1e38237046a1edc3af85ef01320a02a41c00f058552063038638a8ff0e845c4481f903e2312a3ec2c30fee1edaa3dc7ed10152b065608231150951e63a383d296eb2dd41188b04a8ef0eb45de5475822a05026b9c775105935ae11e85810581353e6b58d731a9d31c61d38c70a8e71d7c3c94d73a8e235cc6ad822d860a08b2a38c3c3078a0c249d94d7383ba078c6ae81bd06860f0c3968737078235cc36886c5177535ae10b945b1ad551be1f992470c3548de2608679246d35ae6b58d7284e308dc13887b8a8d316442cf86389ad750ac10e83c3078a095c6b1804528d251449d9867305b60c1c3bc87c3111e35ac6ad84bd28db1b1434d54699a96358c1819468a8d713441f95469808a087412b87790f8a20aca158d6b097e0fca442c5cd00b622123b0c7610c3547ae04091e7a53e17a26dcc0a70c0211dc221416d82da04d2004c477001247ac8f3421d843a4fd48a98db8a8cf17342f45465a3d6110a3efd4110fbe1e34a0a5441a8820882a31c09f01423754a058e0e8107099401c882d104a1dfc8f0808306aa4a42a30c35506ce2e7aa2fc5970c71517600a8228a8b7516c2d885af1b45516e70e85bd1b6151663fd8782a8af197c31b5455821a1d7aa29c58d0b2e18d2a28c3c3078a044c16c544f829205caa26c88f0d35501628f84aa963b501458e52f789a24bdaa25c015004205121bac3c507820dd2a23c3c3078a0f1c124802105b21664125543385a60b442cc802104a1504e04f80bc910b2214040848d0bd1502e1e183c726c3184c05982809ba300dc17687789b9b4d7c2f44dcb8bee1ee26e3c6010885371600a91f49b87366c97988ce9b3716b41778d9a9b7f47a441a4dbd8b62)))) (q (q (ReplayFast.packedGroup 6 0x4ee62b393b891bf16d446f546d8b5a51b292fc5b724bd540e01e8724897712eca8152338b5648ca91bc301246d52ae2d994aa880300cc20052218b56488246ed3f511b923661e388d8a6e716f49b955018b625402aa4c03d23811b661e186d8a46b16ac91a54a58b6a5212a48c5ab24bd36ee1df8dbaa5b7150496d48fb8b7a23ea1bac30b06e91db601b876ca7030974a52532d808a52421c3c3a7070d4c6e0ff931aa50707cc996526183fe4e024a7c3db2505231e1ed88c692970804930490181ae48e247dc04507e123e647d88f912960e7c48048f987420eb447c48fb928e253c1d388faaa8f006c00e92deaa8b16bc45344cd8b7a13349b95543813e17dc13955418a3e11729cbc1fb272d54fe033842f25394ec635c93b086431a8c190553d8aaa4e62a9dc1ff0ae154e639a87310d124b7aa9bc06f084554d6305845eaa67174c212553180d607aaa97c1fb01a607aaa96c4cb09a24072a95c5cf047d54a610e825704a637c2a93d36305ad549606b81eaaa4707dc0b9552184220f942ed86e4955f21ec42a4a4f955e54846128127149d5486096812914512abe4f88aaf02562b42a8fc6530b4d4e9e2a88449274e15d40eb81db0a721cc42434573840a1d742b9551d8162149c22e5373808a4dcaa8dc74b0d9d54660fd921aaa2f07f41ec52c18b864b02a8ac67b0581544e26b93fca41301049048220aa23217c45d4837906e1f12a81c3012a05543e012845eaa1b119c338550b809208a20b6c105096e05b2a84c4c10d3520363f6820d0f720b0c2f7880caa0f10c4a82c04b2989540e0d58705296154061318220a9ff010c1f988230fda040c16093cd259d508ea1188269ba3098c6e854fda3a21ddaa7dc77f107153e644885e6a9ef10ac3f754f5a3e61dc26e5c20b0b56372aa79c04d045153c60128017028153be0d680c0a9db4e6c1f854eb809a4752a74c82d0f1e504aa73c2db012d539617f94c0a9c7043416154e188ee52caa6fc3f329bb4e7406054bfa97e2092a6dc477113247dca5a54d9808e4adc0a254d78b9e016412e823ea9ab1c0c954476d8b621db2a69c5b123815346304827ea99f013495054cda73a0fc2a65d3a502e153262e0921ea98f011ca62c0650125530e3048632a98316c493254bfa3c2179aa49c5bd292552f6a0a939d07e952ee45e8888a967017c2e8840ea96319e49799210a95f218c3c154a986d2235aa4fc58f04fd48b69168828a8bf1634a2f549d88ce52662df930ea8df166416a5449a93e20b2066c0b30c26117a065c0cb019a1d7aa1ac04527de0fcaa18c11302894f7e09a92f3a5e61a72144c0cf051121a643488248ef71e243bd534d8f121d9a994c32506e548661f49218a64f0124950523180ce108a903c6f3032e0e62521c3ad074e290a77dc7430dba4d3277cc5b528dd39f603893288db31d3436c4d29a4620b0a454d39b0bd1220e9e292a490b7075c99348598eaa4c42406c37d04fd20063cd8859026a1404250477d80be08fa28ac0a10bea512223dc1370f321e2a18fc59f04fd081e18f847b07f2012c02880310cf213043be846308ce14541038303100216ec18184c10cf20414406885b116e128434d88a90d7a135428085111df120363ce88831dbd14560828e911d2e06a428a84a310aa21ec2a4477d863e11ec1fc804b00a21df474d8f030b760c0c2608679020a35e43de87c310a2223c250869b2862135435e85111df91df618f84c10cf2041423d83f9009600c42d9877d0606527498692070f7a1f0c3e08851111e491425088cd0d36140477d8ef908c2497c778477d8096014401885b329620c7e025804f063e3a02318d3df08bd0c7e025804f00a239a423d8031063e3a0c23184671cf2028473992d70ef90c7e025804f0cf2014473485bb08f60fe41f0831f1cee17343188e7f09722f4a318c0510096013c734820708c239e42fa880c863f0144025804f1cd219e42dd820707f200541f08631097239fc2308e790bea497c40688990b8e47dc18f84248c630144025804f1cd219e42dd820707f200c400a83e10cce18c440685f51cf2118473f87010c3a228c3e392531ce518c633c85bb0afe171c2e79221084e39ac44c88a309aa21443e384a1261a043417c8e6f23b239c223dc1550096013c1ff847b0c623a0c7408d291cee10ac73e86670d8612d467a8cf3275f1d4c367928d8e6a19c2694c0510096013c73486310062005c74085cd1d0619e42dd820707c21c9412b8e6b101a17bc2fb94b71cd9203642b92208c630144025804f1cd205541ff8031002e4a3425a8e7d085639dc74085cd0c6239b473985bb05fe088c3df91e10c1209fc9de86390c6a0df414686f70cbe203496182570bd118c6027804b096a39f42158e771d02173433c80511cd216ec103803107c218c43dc87bd10ee39ca318c04b009e00c40288e69096a39f4740842b1cee173425c8e7f1a52055400b80150bde180473c845b08ba149423a93c10c6239cc43b87bd23e6103c02f8e6b25624532318c70d0cde18c2946c67902aa50d4028804b009e39a473685bb006239cc17f88770f7a1f0c8f7888f0d3a1bdc31c85ef0c0e4a3473c83a7275d50d6304867900a2012c0278e690b7605540188e7305fe088c3e1888f0d3a1bdc31c53af81420144025804f1cd200c43bec5bb05fe50d4111447b8096) (q (ReplayFast.packedGroup 6 0x5a2e33c869cad135a247708e8d04ae3a8ab44d68920ce0974813568984aa098c85a56879f6209749748fa4ad0b41bc2608f98ad0700ac10a966382820c52b29c7392c020c5418b965306f20b141939662ad0332241b18a56a11f1cac9eb503da07a09741319020a07b40f412a908ea34316ac2da91a0acff0a64b1e4765806e1d94110565b842a596ab3ec04309a248aa08fc687023d508604f9420acf716dc11056798b7a562a9b5c5f7013e4dac05e567788ee41e2ab6cbbf15360e7c5d94b35966a55b45114c7b830205fc63d567583ee0d9cb365673873e2ed28f2c12923c9599e39c9647a78a12b2b22d667154d3366b22964719a613fc66c56718e72563a808d011097a3ffab37c5b12b1559b63a483d2a7df16f49f74a3d869e0d9c51e417183ee05c2b35c113028119ae3a4866aacd31cac39a86d0accf0e7c5dc566588ce10d2b31c19903d5585e970961725554c0e0ec81e501f50c86351930306415986b008316acbf285c0948bd28f5f1b7c0bf87af0e11321eb2982d893ef07dc0f989f695fb0b6418a4acb95fa0e841d68aca95fb2bf41cf8c86ac871ce430682812c8602ac0f5424180be090298fc545263d232e4659354acbb04440a047fd8fce1ff24c6c1f703de2632880cfd722020bac824565baca600ba08fc11f096158de1629637072d5656aca8576acb3075c2ba4073883e01ca561c3a51585538e33d94e2acaf14449f4565587320b5aab3c18b2ace0e5ab29c7392b3f045cacf5643815e590ab28c747079d166e1f2859aac9f16fc21a564d8ba610a22cdc3e70b36592e06b8484ac930dfc4214769806e1da240fc747103d591e28185011999591652c8a5b09fa297ab21c60d050132d62e9842098e71634b214ad3996a2b4c1d38c7298c7054c0a88c62ac87163c32e56158b6a48522cdc59b2c295906305845aac7f005400b80e2ac7b183413e563b815e07aa8f2c6a123c958e62d284b0ac6f077c19e56358abe4faab19c3672c651e063c0879e9197232c9f656338a0622cab18c60d04f558be432881cac5b1dd4a6b562b8d42054ca27d44f0d9158a60948b26aacb0b34ab25627875249aab12d4950865247e490891f0b4d4f5611893d4ac47129c344478183021e02b10c5990b3e1972ac3c1ef2b0e0f3ab0fc1d90ae922ce09481f7075a15144599587903220743d187ad2b0d56860a895a0ac3b0d645cc561b83b213d2a3dd47b07692a5e54b8a93073e2e1a54bc3a9073a2a5a0aec33d067605748a65619872a552eaa58396ac2f064c13e56158b421972b09c50f27ad58463018632ac1f062c1628396ac1b084410a833aab0f561c0b952db8ace4b6c36e960b90ea2232b04c6030c69581e01b87650ed9547e32b951eac0b2a9c1d68c08ac07157498856018e7257fe8fd8140abfb0ebc54c55fb8292548aafccbdb142e140c5e955f789ea13c40af8424abeb0fa41f284f0966b518459a48eb91d223ac2d355f38dc2060c28d55f1aad2283c50d812d13d557be07181eaabdb1a4c3488b68abd708c47d855bf89ee56fc27855e9815609f2672cce519aa1a4c61a55e79a121a4c61f55e582562a2aaf1c68f0d2228c23d7c7af036157863a18c1982a64d0a606cc0d1832577e34a8b98abbb1a443478b26981b1a443478c0cabb72e2c1b58ba0abb304a40da55d7840a5756284928aaba70b1491355d182c20d02ae7c20526f5312e0ab84da957b312cae78abc9897049c0948c4aab9f04ac5795569ab9e55a454955cf824e04a45c855cd8e561cd41b886d0966705440a98b32ab970dbc36854fb80b65004a7d8080ab930ef435393ad27a9571e0eb8536ab8b126c26d55c39bde05daae0c509276156fe0ad84b0a59b058c96655bd858a4aaaaddc2c5255656e60ef8340ab6f054419055b58102161c3b155b3a5c6548aad8c6a109b956be0a88172835f07bc0d78172ab5b154c29c55ab808a0fca94fc05b253e519aad4d1fb02c5569e39c8735068256961c581eaab471a8c1aa86c8ab4305fc9d2d3a502e5567e08d81eaa3ff1a8c0a891feab3b065c0c784b0ab37058419f55998a161b5aacbc021011d4fbe02293ee8efb17443be414382864f52acac1d909ed564e0f983ad1165564643a8816ab1f4f1425853efa7de23eaac5c03d2b16504aac6c03d017e562ea0691c0836f10c42e241b5836a07140db5589808247020bcc7310e561c420bac179038e05d2ac3c1cb0361560e1819582ab0b1234586558389a24dca9cdd29127360fb2ac0ca5719120d9c661557f8a7a11ca9a1c1f726851c3e2ab870eaafb065c1cd556f80e24532036c06d2add55ee02c9214903f07dc1e78767903e1b220c2c1850ecd55e603784e7084d1dde3bb8080aaef54b48004b8184622e02abac017003e024aab9c6a302a24922ab8c06500c60d02ab7c32b049d55b61a78a10a53f4a7c040556b97222fec3488bf8aad304ac55040c38d461b2205fc0c3000602faab3c3070379485601c92148f6b1ed4909521581024854453556583160e5aab1c82b2a892ef6ab183ab073a2ef2ab1cbb1074a2f32a39d473026d558634a8693181553f601c805929ae53f4040555f83f606f2aaec04309a219ec915555b8506535aaacc0670849555e94a846caaab19ec08182c2aaa722a41f8555182065452aa7d14d2a9b007c13e554b815e09f2a58c4c12961) (ReplayFast.packedGroup 6 0x5d7e18182ed1f915d76515807d137d5d6e2ed8424a47b48f4111575993aa01f453057578d6a13dabaad36305a5339667295df185a1a446695753951201f44f95751967201f452255df8d1e577aba7c6830cfe1ceaba6c6b10e761a0c27c574b897241baba4c4cb20fb12f483e574799ee30e43488cf4930707bc0f88982ae8b295c4e6807d16915d0e24b97419092209ab9fc13b027a037295ac0cf256937be09484ff02e637bc26d573d83625cee3d5881707955ce635586a90b4d5cde3ab83712a2d45668ac84bd22855cd632d929524cd5cce35085010d91485e20992172e630794244421f843e4814a5a572f82a61d1c1e988190f46218ca9184c127a556c60a985012b615cb62848413086d4b8e971966cae57104c9e057298686498ab93c647077e159440c881d102a218c6dd88870a2e136ab92c61d26d202fab91c3c506f222e4a948d9ea0c31d3433840878d5a13da042c087000202122a6c4cf242641842a657218b72208433d92f2ae3f1d54287856eabef04f40e055bf8b1a1644afb95bf09620084212571d8c0e117ab8dc421196a5c662eb873aae2f5c4c22f858f0c0e1fbc239570da4de1ceaaf6d5ed2e195c562c7845eae2711bc23597118b7e1fbab87c5c30fdd5c365cc8b670d2a2dbab85c211053530ae2468c2aa6b34d641a057098aba54eab83c5e522715c1603584228fd707e41e8428b8ad20efc32387eb05154c5e0fc931701e95c0e3478bccae0316342cb8632adff0244030806709115bf69ed82aeadf709fc14d56f98842109c0358486a8ff2e1ca3f8b9aadef019c04847678ece0f4a96ec489027a4b74017841f0a215bd60278718ade7181431947e38e621c9c33841c58fc61f8440288150712071498e41398eaa15da099c139000a04ca6a9cd5304352a161d08a84add30f94b744b37950e2d1c1d38b3695f70e8457d42998532580291bc5b3246d52ae01d94aaad4f16f4b53498d83ea2632ad6c6e72b5956de1aa95b6aa0300dca8056f18b6e5522b09c7552c2555963769564ab371ae4acd556f8bb655baa3ec20d28f920060828800a6db0f1c9b656efa68e4e2ab66c65b0c9e0a9a943ca5719125b346604c87990e4a1aa74d4e9092d5bb62f7827e94e70d8c1b28a72add3174c2d356abad565bb4b748c9aaddb0d941b48a4ca9eb208c86d94f52111321e6438178acc3491c1f654e9908e226a756d4e907e1321e3368ead264e022c64396b904064bc415380d52cc15bae01e825728415ba61b18a68adcf00640108092990f05e43368c86adcb2e9c1188b7cadc709ac3e98818adc3182c22b4c87990e05e2b39cbc12ce62a72b6fc01b0046024a847c0672a65321e643908eadbb4614858825720c55b6e94a846aadb32e841188b78adaf195ca1c964aadab012c8f14c87990e4a1ab4ec5bf0809599e0bb92e30795594e2e9847d2ab1580603296a2a0c321ec4134c879d5a418407b829d06d60804398872b0e26157c398872b0e263ab404592a10b3610bc04486032ca6121423286350b22321cb008314990f1cc4b2d9497190d594e639969ca8835b240d38f98a51316f40229440a15f13047ba50619d5a4c9c7568431011610bc10193470e56143c28492f10aea154c044969f0e6a0de4add90610e72582406b84852c02594c0588315064e5492830c6031d5a1bdc16d80d52cce580499382912ca618d404c85a916165b445db905b07b642bc83090371f2e409c82e968b020a082c021805f251142be02283f31052223cb45918104ae42bab68cfb12da25b4e25e84d11f3e095c80956d19f625a14b67cf9904ae4ba27cfc4bd09a23e7a82dd0ab20b6095c8ba56cd8e924d0a7cccf991f5e095c80056cb80be090ab64cf3b1e56095c7bd56bb8cf65aea756cead0cda05e2b63c78f11461872817d2d7205e06b413196b0ad7f0c141a050cb8406486a817d68925b25af40d38fa504aa3ed2754cea9205e098c12a90ca8bab1754125466b8cd659b2b5bcb3f16a60d9c5005587858a4b82943d347179d1d962d8805b0ec9394e732825b1ca543360949586a0672c1c4fc8367162d3ab6b5b81789d3749349439542915722ac866908704aa3c0a455c8ab1d36095c75648ab84c640ca335c8ab0cd558266399608ad6f5adc100829d0c06486c63996bead8b132c1f94dc7814e371ab61d64517915b06262922a976f2f0c550839f176d5a0e00d9682a07740e425e903a9d533aa474b82571dfd5afe9a38634ad7b3ccc12a8f3ead77132c91556b984024a9ab5bd6af054d5ad62df9608ad67394c12b8e64ad633ccc12e8f20a05f421412e902ead0f3ec412a9686ad5f0354b56c20301f55a6eb4d8378ad57280c5b08367168141e683c825d205940ce819825d210d3f7e7ec84bd1fbd4b3e08284bf259d59ae18b966b061d5aa618b969b864a0c522c4c03700fe16241114eabad523aac74c8e8504b63a2a755d69b04c2094c755569bad363b4ab54d6a904ca096412f9030ad535aa4812825d20ad5aa61318255214d5a9e2da85af210d5a962d885b70b7a46a2b51c5d522995a863988710ad3f175414a914cad3b4d1cb04569b84ae3a82b4cc5cf04ae36f2b4bc039245553f612e94fcad2b134426091409d8319e433d8ec0ad275a4c73a84bd1cf55a4e26884c11dcd5a4633d869cad1f41cc814825d1d1d5a3675c82571d39))) (q (ReplayFast.packedGroup 6 0x118471b8515261a35e416d80971b29127e6ba8e4d0ad21594724846f155e38fc24f8adb08922b7a24fc1a928ea365202ac49f00aa37ec6b28df70b82369470f8d230b2216342b4856529ca1ef43e291f323ee21344378dc92eda12447068e1101de119494d8d391c2e10bc65c8cbf2af252e2bbbc5690ace2f8c5e7979717bd37ee02a8e25093e16442b48d651bf611b470f85c50cce123c425886d2536385c70f85691c4a199c247884523e63724706884f0f1e47442c7976b1a7249346eb80b304fa0a0c14694d71b815dae0248067085e024aba4c0e501de34e40249457885e5bda6fdc0551c4a15a46fd8491108a47dcbc08e11109621b4427878f10a247cc24f85910b1e15942b38e1f0cce3724706929b1c2e515c69c924d0066375c05995411c2a19e4252800f0179515e2178cc12ca615ac338529b8ace1b0c28284c9096a3624a478e149bf70154712856901ca03bc69c8e1f0b8a199c024848f108a47cc6e4976b1c19376600b808c893f015470f80551c3215942b3849f1c2e1b0c261850510d621ec2a387051bed127e70c85690aca159c6ec8e150cf212e424f885310aa20c4423887b1b9212442a48e0d1aca03bc0d4978b1a7137662c88e1910d238946fd929b1bb2515a41bc8371b9137662c885690ace37646e48e0d09be36742554dd98b2221a47128d650aca20d443e854903523762a2bc5690aca5e9c26f8e0d1b9220d4419887d1092151c24786f728ad4a6e6fd8e111aca11acbb697a7107a137c4188dfd9b9238326fdc5911c3221a471284cf1bb336242c893ff1c1a17046d28dc910721f1c6b28d0fa9ca37da434c5690cce2abc2478e15108a212c8f9887d1b925e1470684cf098636249ff8e1680ab16442d480552ef6343c43480431bf6132cbd083ed1046376442897929bf716442d48e4b1b2635fcbd08845108e390c8f988251b920fb471584bd27fe38f2434cd0f0b2216a4bca886907e23766411882523e6211c6e48d7f1c96390471784cb1c8e137c25584698ad2159cbd384691b3b11246854d7f8ad25dda434c567098a1b0c43483f29a1f17042d485690aca37f4411882523e647dc4238dc9091e37ec21d976d088210fc0018099014e160c6878d670b525e54bd08d6f1ada16442c793ff09be12ac990827f1bb235fc2658303251217949154d0f8ad216a42e08dfd104647cc6e497a10b1e15942b38dad1b4e4a6c6ce84df04fe09f499090df1a1d37f647d83ed099636ba6fdc5c10aca37ec6d38e2b11f6132c414887d0a8e1c146fc4dfb8b525e842e08dfd1bf635bcbcf929b008a5e546b6529bae9236acbc9929b07d95e7e24c85a92f4217042c8979f114e20b43e38d512f3a5ea61819500af4f159c6774dfb8aca36a471a88fb099620a443e85470e0a37ea6fec5a92f4217042b48567007e5e541f8882d104a1f1c423849101de5e946fe979f09be38d423584cb19dd37f66d594e51bf95e966d694e51bfd5e7e26f85910b1a159c25592a5004210a42138449085e33bc2658d44aef701542c885a90ad25decbcf803f2f425e541f88823104a47cc8fb88471b925db424786672f4e17046d58da71b525e946d657a79c8238bc71c8e472f4b147c26f84aaaf3f5decbcf8054af43159c26286c307da21a64348504af3f16442d485691aa217046bb8667091e211442391f3104a372490983ed098a12f4bce577b80aa085c2e2979f0b520114bca858f07e2208c41691f323ee1f1c6e497a110ee5deabd1c50924395e866b485690aca110404c80a71abe355c17f827d051a4a2412b8d54af3f16a4022979507e2208c41691f323ee1f1c6e494e52eda37ecbbdc4650ad215942b38dfd1bf2147c65f8ce9082633e2bb6c5690aca5dea02ac0552ed95e766b68d4d1ace4ffc6b7576d8b52351cbb68e4909965e440778d74aedb16a401c97951c7e1644bb692bd1b2a1344bcc576d8ad2159428f8e37114e208c8fb8441014235d202ac5910b525db402a86151a4a1714024979d0996134425e8e491b2a38fc95e94750a4606ec9c6579d87da208c41491f710a221f4bc097932f0a38dc71f8e490a3e5e62bcdc06708655e662b485650ace333c6868d192f2f104c2848432af0b1594bc24055af2e23ec41191f3105a1f1c2b485671af23654bcc805500ce103471657998b520114bca8e3f008e23ec414887d104647dc2b297991c92132c2a4819b28e95e662ca85930b2215a42b28047022a4af4017851f0132110471b5795897a5e52bcbce4d0b8236cabc7d3ff1b595db607285a90ad25e3cbb683f0af2b0fcc94d97938aca159c33c849eaf2315a4248974107d95e3e01f8d74af1754fc6c44aaf8aca159c33c84b92f162abc24f578dadce0502bc5c5650e0212e42a35789a53a3622bc3c0e501295e163808546af07214443357818ad215942fa843eaeff10b40494dc98ad2159c6e4577d89be3332bbdc0a108815de60248092aeef199c24757758eb215babb9ccc119725dc63ac9224aedf23ecbb6d74109215dae033808caed319f416057678bea11129dbc0330101020e2e780591046020c8e893b6a4b3193c92c93bc8c331c0c2d98618aecb4c542c693328faf58c49b0848684d3154c9ed40c38462030c13487d711895d8e1e286af0e7552a60fa807d29511476059851caeb701c4bad57618eb2193c2ba81db0911) (q (ReplayFast.packedGroup 6 0x2154423883f10f638e4a5cc8712eda34f271cc5691c7134fe2b485671a7e35b4a728d671b9220d4419887d109220fc71cc48f0cbe52e269fd3f90ace34fcbb68e311a7a21c442291f3280253947134d3fa7f2210441e887d108e21c469f8d4527f215942a4819b035234ac027947490e315a44384d499aee38e44338e4700aa15a42b393f91a9203bc248884523e62144a0097931c5e3904a72c42b2ef938e66bb805510ce391c9fc8d49094a15a40778491108a47cc8fb8dc92eda38bc71c842b08c21fbc725804f099e3662433c4a500aa15a4a7288670986392c2308d771c725db441e8831108e372424894f91c5d219e25294e500aa15a41fd886710d647cc4248dc9092238bc6bb94f981de4fdc6a454e588ce118c02a856929ca130c6b88e352eda20f441888471b92124471580ef27ee3512a72c0550ad20fec433886b23e647dc424887b1b921244247865f29725db40778e2727ee34f2a5cc5690aca35c46b48547087e1bdc2f78632a87b1d542b744a5aeee129402a8721809647d2252d777094a5264390529b909221aa6c5ce431c7a0fec696d7832f251c86bbb84a51a5a362c94d93310e4215940e48567287633bc67c921d283a32542aa855315d233f41d6934ea87715a42b2841319ce33a4a0e855319da1a3c675875519b550766c984c91c854a6e2b4856726624994677972d19cd499626184cf1b21362e6968055086e0ffa696c05525824cc4a4c93f9085634b441bcd4d1a4e359c6a888372f5134b6998842b00aa4fe496085691b1634b46d380ef1b92494e2488db5909220ca6c5d2c1293201549fc91f500624cc42158d8b0ad20c0c9298dc91b6a5ea407787c5109a1242929c8390f8e5394a808d349b17159c6958d7b1b16098c07794fa9b6b0ffc2158d3a90e303bc24844a5aeee01542b3930f1b32129472386c309921414433887123e61f1c6e48e2f23ea4b041ff842d006236d46a4826306061de2252d2c107fe4fe46da84a51aee03bc6a451d3807e5db491183f0a39b5d041f84d23898a134425e8d229c9b19b439d4e37807e12f4702cd6d2f3a359c69385991ade37ee217943a9a47167c3038e311c4e38cc9ff8d8c92cb0c24a1844478ad215940538601088d1a4631b840b8e9e4f5a08cc64f24cd023e0338d232876137c2cc923109564a940c880190232023c1019524828f01244b2405580aa051c20545ed84c6199c2b4848f109e211c42687c71136225ca8085ed0bd21a446f1c57f0c2d36ce2b49781091e36ae423883c9af3193c3a986709ab31d4c66dc6ad0d9d21fe6e48e2890df019cbbf450780420502252c567086210ac6a48e2f006e098ca7d43fb8ace50f20a3c5bf0b8616440a383fb0cce36d42838565094a15742aa8cbe894b35dc0cd8e4b094a15943de87c523e621fc6e485491c5e133c26184b91b32391c9ff8e408a0f0fec33385bf1aee170c6da85071c5e372441c87c70949141e2df83fb0cce35dc2e18db5007a051c0cd842d1a92098c07785690922213c3bf878f276e002c05d43fb828e16fc2e185a90ad20fec2478845109a47cc44b8dc90a0e36d4717842d0856352472382630d8617b2283c569091e21148f98dc9109e1e3c0cd8507093e369c21684011a59141e6a88d5905fe357a1fdc3fb0b7e0ff21fdc147033616fc2e185a90ad21594247855d109e212c3e3887d0a0e0fec6bb8e4b0a96152434a926487f7159424f83fb1ae1141e2b28db51b5e0fee380854a828f16fc2e185910ad215940a38db51aa2199c2478845109647cc8fb886d10fa3724bb68da71b520fec28383fd08c236bc55787010a965e146d581a909865e3c6bd45078b86159c216842b1a5a36b436185070a0a05ac25a8d7b28ea36aa1fec5692ee50fee2df858d002a0fec1fe8425198211f46ba41478b7e16442d4858d10de35dc33381470032013c02581551a9a349c6b6830304c64a94a8087bd0f7e47cc8f08dc90bda359c36184df1add051e6bb86670ad215940a38d590e32123c422884f23e647dc3e38dc92f0254046b38d691a4e5564b29844919b635d63ac86709ab33564693803704c659ec3de87bf23e647846e485ed1ace1b0c2158d6e828f0c0c0a38d4c9ab310b42188d671ade22062e68dc90d8647cca7c414785b60bb40a381131ab121be2df85a9093e15a443787bd0f8a47cc4268dc9092238bc07280ef1a9221e6025842d2ded21be2df85a9093e1296a728e0a893f15a4333848f109e211c42687c71136225c986861b0c3a15fc34885e6881701546ba849f081639242df85c31b6621bc72684a5009e0fec6ca84cf197512965578e3f0e0215a42b28719094a1f14426887f0922151c07784c31a8e10c472244a5a61a35e416d91cd1b29102e2df85c31b6621bc726840b261a35e416d82ed1b2a378c02791d28817170c6d9803d0b7e39342d485690f7a1f143e0851523e6214442692451c6e12440778d4700961c642df8e4d0b5215a42b28567085a38b4205840d0afe1604006861f094a1bdca0e8e3e90df00f472685690ace066c43787bd0f8a47cc3c680c10802002c6a3840d009638b4216871890df00f49298e04893f170c6d98d75007a16fc72685a90ad215942b383f707fa127c0cd855d1c921c042a58879110247cc3c780c1080202fc0058d4701ca1034b7b8e2c893f35d401e8e4d093e) (ReplayFast.packedGroup 6 0x36522a4cdbf0ee1111e223844f08a212922a3c08f00aa14241ff8e1e894b15a42a9850b19ce127e676868f19d5111e24f860b0c1e0154223850907fd127e2b485650896142c2ad8d0d092b34543478d16888f023c2b2856b1a4a387c39d84e119e2110625e8e3e87fb183c3058bae87f7137c28f95410b3e12aa047c447011e11046b2844707fa0fec04784410cce15a424f8e112f0220f48fb88471132125492f97491b49127e22383fd07f6023c22086670b5a15a4247849f109e21346d2878f112e5dac69c924d1bae184c05984a50b9e52dc6e044a5a46609746e08469851a55ba223c44707fa0fec047805508564fdc1ff87ef08c2014423486670b5a36cc24f8da888d316b469385ed1aa1111e22384a507fa0fec215808f0b5a01549fb87ef1a8a014423444a587fa0fec215808f0cce16b402a8569094a17b4247884b10fa5e1426787ef009e01446bd44a587fa0fec2158055094a133c9fb87ef009e34aa252c08f0cce1c04bc2887d113e1872223c08f088238640478441155e38541fe83fb0cce01542b48869091e1664343884f109637ec6ef87c710fa34e46e897851b4a133ca798d8887fb023c33383fd0ad215942478845109647cc43e8dc91c561c042a58d67035a37e21fec3fb011e110433385ad00aa36cc2238e0d1c4e11841fe92c1093e369a223c08f0cce15a425243fda61e4fe4960883687f7023c220866700aa15a41fd8db3088e0ff42a384a59b92129441945479c1a389c230840707fe14160258436888f199c2b4848f108a212c8f9887d1b925e142618e2887fb16b472188811c550fee04784410cce15a42b383fd0a8e0fec2238aaf1c761b0c261848f253614122a3c5671c2e385436184b51a5a14121fdc3fd011e199c02a8db307f638ec7198461261e3644260979310a222b491b8dfe87f7023c3338db300aa0fec26484b51b1e38c4230930e87f7023c333856907f621ac252c849091d111e7218e3d096a362a1fec08f0882199c2d680550ad2111c361848f1096211c426886d1136225c1fd85e7098615fc30b87031bee4fdc93b83fd1a8a11a62f68dae87fb16b40478667088e15a4247884711361b0c42688970bce15fc2208db3109621b430b87031bee49dc1fd84c30c2a01541fe8da9093e35a21fec5650ace118428f83fd19f24c3ca1d4447811e110470b85ad00aa4fdc6a085ed24ee36b2220c5ad1afe5e84422884723e620946e4921307da493c4538e36811f16b42528447011e3894bd08e470882132c26884bd1c963664720846909be38bc6e491f310460fc401f8d7688d30454256851f08d911062d68e252f42391c1f6882323e621446e497931c5e390426f843f0aa211a221fc5650ace3462047c853088e12942d685690aca151c235843f011e155c2a48dc9106647cc41f882307e2000c01f84411ad1155e2d684bd106a134427d85690812137c2ab865f091e211c41283f1114e00fc70245578b5a12f441a84d100aa21048e98d4d2f3a04542cf84ad0aae18ca420c4d100aa348c6c68633022a155c25648359ada474c718408f9aca3844bb6883d1062211c4388d391b9238342178067011e38542609788887f111c2a38853087e3594708976d108220f48f48831108e5e4c4388e151a72023c6fe443f894a111c2a3846b10a616b402a85690aca0fb4411882523e647dc42888471b925e4c247865f0a9220d46b4843f0bde5e642a98632906b0fb44128847104647dc2b391d3297238c4217977c8a93359c8e98e268a8f214c22384a50b5a01542b485650c0e11944f0854907da208c414882523e621f44238dc9091e197c41a85471c5520d62d683ed10462144bc98825108e119441a8d3f1a1e38f241ac5690b5a0fb44128847091e197c414887d0c0e01542b2854790ce151a2a4c4a5088e214c4f084650c0e01542b485671aca386441a8e0d0a9234e4438884510a25e4c70a84df1b3a5e6241ac5690aca372441a883310fa212443f454988ca38642b28d0f1c2a5e4c42a887b0a9206a4bc54d0f885e15942b384df2462112468c49e188ca34ec70c84b91c2a133c6c481151aca15a42b38d0f092221148f98dc91c1a137c9ff84ad0b3211246fd89e1040603ec03584289a1f03bc69c93271b4a023c7068dc910721f1c687408f885e023a69dc5ad0ad2132c2688d711b2600fc1f88823104a47cc4238dc91a7e1244715804700ce0394a454853888e129442984651a7634f470b84cb1c8534f62d697a109863862429c5ad08d6214cbd08d651c225db4420883d10da211c1fd8871099212d469c8d891c2a011c2ae94749a77111c2d68d3b1c2e35bc1f69791105a03bc3e38d41264e5e9269dc4a508ca181c22385ad00aa15a42b297a107f63864435884910f621fe24785470cbe219e37b863290a7385c6b791d31c65111e252805510ce35242338463088e35bc719976d107a20c442388711a824fdc43f444780aa214c223884523e647dc69d976d1ae2133c6aa4d3ba7f2159c71a8d3d099e50046c68e27009e53da223c05510a64fe469f84cf088e20f44188d5510e234ac02787ef0856372469d4d55a7f2159c6938d4d2802013ca7b8d66888f4fe42b48565297235a46938d4d0882111c02780991aae1fbc2158d671b924ef47808839050658b46aa4d3f9ae221c46a2485380aa4fe469f979310a6))))) (q (q (q (ReplayFast.packedGroup 6 0x113c24084550aae13ca227c96f0b4e113c673453b83a6073c2b4855119ce074c2a881cf0e9e1d542b4849e8a0b00040e7808f0ad214142258cc68a0b00040e7808f00aa15a43f7804f09e6331a0e7c0010392073c254c72b0e52485a223c5990b3a107422341cf80aa074c9d3808f000207243958cbb0952120c20983ff089507260e985690ace14140e487551a224e9c67d41c983a600042b785510ace33bc00081d30ade154493d921d0a76073c0e48567192a2ba453383ad25064dd498f45eda61e13ca29dc00103a615bc2a985510ace33f2282c1d3000201542b485670a0a14ec34785ed0ade15dc2a981db1a2612a424345ed8a761a3c0e985690ace1d3c68993a719f912a625484808a7715a42b38d0b03a64e9cbd345058d7a074c00085670e5615bc2a885530ecd13ce72284c91b2912a622491f5009e4994a0e851f095213242608e3a8953364425a8d8e892b14148fa4191832200ba22ac4a9094e147c2d38455005e013c932941c8903120426284c3096a386428f8e148903385c25e84cb1c76147c721444b88963912223d51f0906122422881e52eae169a21fc1e108fe14ea0e9c0010aca159c0e9843f0e3a347a21fc1d30da600040478055088e20f42408495082610fa240c1390d5a586a223c1d300021b4c22384f509e2076409c8480879f4d2c1e744818aca1a1c2098480888f00042b485650e521cd42bb81db088e121c686444780021b4c394857703b213cc1f2856f24f61ad435686b103a601542b286870ac625cc22341d380024874369808f25e21d3c2b785770ab607642f6920d107a13d435681d3082620ca0e9c5690aca32846868aef14de31b468a8129069a140c0e946d3800215942b386d30f56347c3a7856f0ab633e23d5c0010ace1594369871d8e3a1d5468e868f1a311c7690e85670aca32ac93d8af9075a1c743d5881725051c762b2856714ee073c0e4931f1a311b4e000871d243a023c2b48565039e072441e841309d6328468688410d0e345c09c87550da607fc2b78a6f06862bbc29e8129075a5cf2420c5650ad21c740478001107a104c3a7856f0ab633a241ed21d0ad2159442081d903b607fc27b80870e6a12246868ca11a2a29bc57781290a0620f2420c1390aee1ca4395874f09ee5cc4343471d8aca1c7465f48338aca333c66e8adf14ba140c09488488e3b00042b288330ade1d5438e48339082000441985650ace336c66b48418ab6159424048338ab615943aa84808e3b1d3c24046878ad2159424a8d0c8897131470f44478896169a21fce3f097a1304343440d8a2a4c32000c5670e3a00042878ccd0002143c0478055081a15b4419440d80021d542ba80010a1e10342a8871d0ace32f2206c0010a1e1c7422340018e3a13ec04785650ace000468e843f14ee1a3c68f92f10e9e2be409481d306860d9c655820507b1000638e80010ace210420693a70ecd10362b48567081921063a788408ecf33ec67e868f19dd1c7602a808f0a12142c38e8767109615944198551090112562b485650929212e2ad88329083154cb2c95ac8ecf142438e80550ece023c2b288330aa632fa41fcd010d1e340a3b3c5090e3a142c66187238d1e331238ec5090aca1c74667855119751bbe37586ef0b4d1c7604784fb0a12142c9ed871c83d3193c2434001800207a441f850910811c76669872303921c7452c8767191521260e9836906ce2cfa420c055011e20cc65d483f8ace20fc666883f0002023c02a8832907f00049ed81e909f6023c2b3850f192a5e9c67d8a6706ce074c2678e48906f1b9c38941e98002023c02a85690ace07a42248837107e344428788331a1520fe000808f1c9207a42248567106e15a49ed8c9f09f6342c2b38569099e29b441ec36703a520de0f484490002023c02a85690a1220cc66341d38e4607240e9871d289d1d9e1b3876683d300040f48509011e01542b28833199d20d606b84889067392426584cf0d0f387c6ca854b809e1fba229d74f095507a62b3856527b632ac27d808f03d2347468c85650ace1c8c0e9871d0d1e347c9788a7715f204a41b395fb0d9107a62b2856708a500062b2856703d200042a8855b1a32347c3478d1d08a7143c66b4001811e015422986870a3e0002206cd0b1a221a3c6894001906615a42b38e2d1c7e152c2188e1f0b7212f4bca9793000210322a5ce3f106638b42b48567086a351c2a5805b2f2610366df840c906710ac2178d471c3e38fc01c85b92f291a1e0f485ed8aca159c67c4547885e432a229c1e90aca159c2298cd6894b495c94e445383d2147c02a83ff011e159c71f8e1f097a3332223c5650ace335a0f4c08f00aa111c22981e9094a117400b85090806387a252c1e9011e17b2220c7c72de107a622984470aca15b40f480b1094a11720f4c453088e15a42b2844109c607a422f84571a1a005c056855d09a251d469081ea83d3110426f854703d21ce4244454788a61104271844703d602b4aa08565094b1424285855b0903333c66f868f19b91106229808f088215942848cce88a7111c047851f0a4e151c2dc84a508a615b42b585551c7e1a1c0478e3f1a4a0f9c02a8557106618ec0f5847f090213e4ba68884906716e401897948d0f36540219794894b15442524547811e151c2f6c4611c3d155e00d802b0281152e9878e3f0982) (ReplayFast.packedGroup 6 0xaf61e080e50a1e10c41bc88b91be207146ad85af04e300fc1f8939d0175061e0ff872d030e09c400f802501a24b32138c1870eba08f42b587550e5a1cac97881ff0a2210bc2188379106a03dc8fd9383038e09c49cb820f057909c64b4895f0d1e25b20e3c46b2e3a11ca0c3c75d0eaa1cb4395823d03fe142413881df03c2061c0c4938306f2071c2458489083e4b74bbc82bd842a0c3a0e3c7550eba09c411e8189031614242b58759008e048c27d92f100ea5c5c22581c70579112e6628c89074231e215ec4fb00ea22e494342718e5a07fc92b8270838f295c0a881c718d628f462d41c7838e05d40a887a318d6316c40c965084e308f4284929c847b07fca9d857708961ca439682bd047a09c40dc878102c254ec13881ff089615dc394872d057a08f40dc878103ca1b4c0a5855d25e21cf490e813900ea0de44248229061222e48e2802917c21d9c4258c9a9093112ca9d827103fe4bc409c93e9243a15742bb873d057a1ca411e872d03721e040a581e50da621241bc815b24ae57d4393830f24060a9a425c50314992126ab28bc100ea1d9e3b3884197d620fe1d08bb489ef047c1874271889607fc2bb8729057a08f4396827109ed1d9e5e08be917c2286459a8503268513deafa84f509ee019c3b3811d2c724dba3c0c4f50f02169495e4781abea13d40f5811527b915e62de85b1228d08f6a9d855d27d24bc431b823c817300f4111940d01710dd6a6680be847b0dd4a9d855d089603940cd823d085a1e042bc91b7234616bc7c4803f07e220b4412878f108e02ec2488099014211d422c91ac8af30dd490e953b0aba07fc09c82bd047a1e04b55842d011203948d085792286458c7af883d8cce20ce01f91cd092d15e61f281ff0aee1ca490e813906f60de42bc81e501aa035cab7949506821674183822c8af348740ff813906f215dc393837b2c1e0b6c0ff844b2a7615dc396964723420f94395855d243a4fa409c92f1054e0c6c9b781eb06560a6c28e9735292a163411485788f0307fca9d855d02721f2a11ec375057a07fc2bb872d0e5654ec2ae921d27d2112c09c92f1106a022421981c907c649dc2d4858f0b2216549b7845709561f2c153828301aa07acb55802906f60de4195832705b60c642bc8f89235e46dc84190c9224e043401e8257047915e65f08781106610342bc8f80881b00f420648338af241ea3e5c7cb106633ec27f8a68906713f42818a668f972994677850119e91e062bc91aa8ecf03dc0f545798ece126c41f440385360a9a1bad53b069f15745e7431b84265c2a15ed53b0aba0aee0458bce84e3077c0de423fa41a442211bc3c70eb2194439d42358d5e0cf2116d36f0379086e02885c308050776a51823e838b07746d183c5045a07146b19463007a08dc6c3821b1bba0c0c18d8b84843708741e282eb043608d45c2423783ba368c6b1803d28c60714116821d07860f149d98ddd043608d41768b84846b082415d82b3046208d448b8d5284370f141e38b7105662dca0e2cd6305b607746d1803d038a516c11141c5a8c60f041e28237173e0f1c5b982db045a07746d183c30f7a1f048fb92450436375494a941904f6383c71185ef0b6e52d499297670c360a241d086dd0389086e10d8ddd045a0dfc6fa42378436377416d8df5045a0af415d81dd1b460f0c1e383c106fe375494a941904f6383c7118d630bde0f7c2db930d007a4c943de87c7074208dc5bb421b85b608b40ee8da3043a08241e183c5078e0f04a148d4f1c2600f41f083751b0e0c1ca288deb1bea19cc2cf825304f616ec10d8dd50f7a1f0c4478579069e09c45bb434f87420d3c34b457985b60f141e08b9f07421a5ca308a1086eb0f1416d831b160607743e58da2863707746d1821d0af20f141e194291c260f840ee8da3043a353c01e9463020a08241e3821b0f7a1d7c11a8afe845b08b410e83c3078e2dd2116c3c507862e720eec22d1bba08740ee8deb06360f144198b0283bb08b46ee83751b0e37d441e873307861cb40ee81e31ac606f40d3878106fe3754a0c92951c461c44236870317d51e0610e83c3078a2b02116c781045a37aa41ec7390e5a0f1c1e0883d1a6e4c9ca16483d843a0f1c70e825d15fd20ce10e825b1c391e0610e83c3078a50a46a794711c26518c6c383e1020a130401d82fb106634dc9938e230f0237d2419c20900b205a49f348178076069c06047ab8b6e1d84b78478187860f14a1494711c2652ac6c3471d8b9e17a2369d1fb27051a1e2fb861e8bdb0fb497c946c8a774c9c07d45058416027c3af44f380a25c3a278c01f1bb1129e077958a89474e7c453449f8cf2128a24ad56f01c25d6a240c54124d64ce446444558d5a13c2228c87510c1113e3c0817288971554a9d4191832a0642223c0ad08b510fe10185708837120c21f848683a70dac93141cf832e1bcc1cb41c9892a10ca047c657083a122202ac1b90281000602a808f0002074c0e7856f0aa207242f6844a8393106c00081cf0aee07740ed81d903a615bc2a881c900aa257c4ae8447089e1cd4a8f84a709e9113e377873b090e1ac422885a68837074c00081cf0ade15442b48ce70002073c0e9856f0aa615440e4856919b6127a0e7c1c903a6000404780550ad21ca439395f5039e141429d953b0ae2075c0ec85390a6e4b2c27b84a70836)) (q (ReplayFast.packedGroup 6 0x1d4c367401d803a143c6b4495980fa5a4a016c6a7005924d63a586d0925307641ec492587720604a4647b58d5e0cfa227c5650252113a346c4db039649fa345c68d0d161ed247fc61508d90f8e8b984bd22fd00761f1801d126923d629985a183ae1c9c2ba45938ad2362a00ec9290d1e00721f4c6a12c1623221f3c1f72cd90f963a3836721990f8e49283e307ce156c235402d8936312a00ec9691a8e15444bc801d07ca25da00ec59312d24de44ba802d003a05046ae850912b10f962c9896926f223fc4ba85a112e2126c6bd83e5025223d21f2c3e507ce0fa48048477200935ee2c9896926f235ea2c9c9691b26156c2c94d958c2a4d3a6c9c3e307ce11ac4b44d9186ba0da45cc4d8f8bca5cca6c6c3a725d5362e32394869b0f0eb449b44b5898a12d23f5d4370fd535fe0f98181036135ee016801d028135de357833a9ae347441204d6f88ee337491194b49adb062c1c94d6987c60f942194d67806e16dc3b091c092730b1419d83390e5e24e26b1c5b50c36491c45342418ba209026aec3e307d2403a6abc72f0e2116861f283e71a7d164e2d085930c660f8c1f3846c9aab0cb412748f191e25ac26a9c1d707b135461b892629a9f1d146a6c5e52951352603e92d69a8f0f8c1f3846a9a8b143c5ba4d4183b60a6a69fc64f090534f634184aa9a7714346ac4d3986da574a69bcff5060641a2696c2ff06020ba47c94d278e7614ac5344d258e1a1c2c39d4d2388ca121a690c3a71195347e2a884b09a3b0b141bd4d198bae1ae4a1c4d178162117a68ac5210de93436327908e9657080c09c434986b20d245954c858c06181439d4afb86c22c82569c5bd28692b265698afb15920eb46424afb873e2bea0adc15b278a34342bb4d138eaa49ea64fc15b193d344639a872b0dad343eb5296a720e921b63ab886c9a1b1ca427a4d0ba72213242628fe881b30f1c06c8d03816207aa67ec6ad0d720dda67dc751294d12d625a914099f3130c7ff4ced89a2131480d4ceb84fa09e4308839699d302cc2364cdf8bae1ab42144cdd807e0fc266bc4290b2e117a655d2fb0d393286b30861c993f1ab427a4c6b98d6325e26284d1203131ae1858c6a992b3e94173904498db010c1f84c6b898a458a62dc67b05852ebe01f8b9f8b5e173caa94b778d86415a5bac74f0ab615ba400c4b7100109d61bf948304e92cd601f809f017a1e143c791ef105a09cc2bd83f095f314040a995c32b612bbeb09808c95d3193cb2641558e3205541ff4adf8eaa142c9eb4ac1a60a04ca557cb09136601f450b4a778d725742537c51f023d08fe11f919694db183c292845c94d702cc309827c94d35d3c2584a678a3e12c252ec2ed05fe0c0c7e34a3d85b657b24f0c4fd0d9125ce0a894592b6d1f5e13c80db0fad25be05094ee84731fb4104867b02061ee43af82392a2925b61b5824e92bf4d8c16c49438cf20414a0b493b85264532277c4ef08511e9e1de81510f4d24e60ef8396926f1d0c0c0854326ed245e359833f06820b241bd490b8a1e4872484c25904ba1b22478c2632d7923be3ab889784020f620aec27904f600940ae4885a51a1b42440c24b0492165caa6487f84f202ae055963a90f70dacacd48718cf60dfc15f486d86de1abc36b486b8a4212aa206c5b708190aeeb4a8fde830f1d74a8b886b057608f43ae96030a760a741e0818703fe03dc1bb8bcf0a12022c044964710e208b4124886d126e257caf5894290e3083c10a831490db2424485822c90d71d74b019613179d21a6b6b848685771d7415d951682bb165c2cf82d702b9219eaee8b288e5b5d1caef95e68b37047c9e5453b88624e2a15dc23d06de14ec978836b0eba580c14e83c1030e07fc15182ba8a77022403385110a764f2c08f95708577557c0c581df278e0aec2cd853b01161cb442acbe90d262f82396c939127608b22cdc3412d3e5c3499942bb8312062c10a95270b360aec017418783fe061c1e2872d24c603dc1b586d28e5b061c1e281ff0e5a0194031925703724c4439487552ae20cfc429c30706f51e0647888ef005d1cb611e87810e5a4c44395929d085e10c441a846b038e0f9c013939690971794135472d8f024c443aa96ab0e592126424961d14d121261ad836714591cb63c093110eaa011c091823d09f64bc404985090e591e06091823d09f64bc42ae929d0a12143cb55872d80ea1e040ba879f10be1cb464a8c971936324c24d93d28e5b1cb439c478194ca29a43478a6a8e7305d40fb93888e5b1d0c3a38d088a771abc27bc6b90a21112e0869768883f1cd4b00833e857b12f479e4187847a07fc0c385750372112c2848089083e0af2252c60708b9107e1e080f70ecd0af611e844b085e02242878509083e07fc0c385750372580c0cd8379117203dc3b38739057a356c24480a108b237b2245c1f72e5d112e0ff81870aea580c9c5841f0372011c11e92f1033603dc245872d08960de425281c5078614441e3873703ce1e0427c803f2856045495e93830b3e13dc140853b117237cc6ed8dd30fbe379a225c1ff008e061c2ba81b9091603dcb01823d09f64bc403a850b0126018c9be90bb197a322452b8cc5089657823c0c44b1ab91d9ead481ea8e5b54fc11e448b87824b9220fc23d083e1424aba441f83fe061c2ba823d004a034400f80990372066c0b181eb2aea) (q (ReplayFast.packedGroup 6 0x41425f84a0995716f402284bd19550fd62dc84cb0e0248b41fa4de7a40e0b626efc3031f891c3e373870e9833140460c4ddd8eaa49d26bbc5431aed376609487389baf1d7493a4dd580de54c2434d0cb24ce21a4b25872b085e4f5a434c0d710d2432a0d8d60f058a24b40d84dd185ae46fa6e7c2ef208136c606f802e9aef060493f95912b2535beab790df2eb534c637387109a4704ac1ac84ff02a656cc1e546ef8ba65c62228c4510059007600e86ee832300740c8422d803a08b24b3c01d26dd258e00e973892c30074b9f495d803a4cfa4adc01d2cb5255e00e951e92970074a9c4949803a4e5a4a3c01d27b90b1e00e82c6928b00749474941803a4e4a46ac01d11a924de00e92a29267007496f4931803a480a497c01d245d1b9600e86e4925b00748e5463b803a18ea017c01d005d169e00e85a692571a0c29084b2924f1c0430e402b85f6223c3cc927c803700ac00d814492474d242f3491d8aa2252a48dc3db19ba00fc98949199fca095c7ca491392261fd248ac5b511b5244e42684929223040c33d947c921f40f4b468e86920f07dcb334197832e11b2481ca7706f123e629b81c691ef08746d8825b1b3d23ce79b82571ec123b60f1873a91d716d46b748e981ae348a438c2e910e1020e12c808289df175c277486b8d0621aa43bc03d10ed037600e8283004e0372471c3bd2ae51ebe1d387ae91c300f4a1048c983de4c7a40fc367103d1e4613196068ecb159cae445a5877a4ee22abc2630ec9146e0f9962683631cbc1a0419788e6156422f41838b6a185a011c02325e2060a011c8f70306008c9a389228047238c07289130046065c1cf891c832f0854109818325c2008c487894681eb15d40ec83408047060c10a821325c22384931834303e2009c06380e5042a084c0c192e1077e008c108801b03a6155c04681971282241c4a488ed0d4608c403e8151064634c43ff879103aa067c07a419781ca008c00d808d0aae074c0f88027042a08440bf8197128a2444479823100fa06c41bf8e9e832f074c48c80e50046006c046819706fe255c48181b1804e0844109823100fa3a720cbc5a50b2a168c2ce88eb004e031c1df800112e5060e4748923032e060c48a819b11f224cc464891d12364a0c0f986df02fe4fac40e853d0aa21eb44098927036224b4260851a922b248c0c1802705060a9c9bc88f691d3060c0138283054923260138283054d065e499821504260e4c0c588f70306065c1d6891c832f009c49781970462240a0cbc211041e409c10a90930426422c1c9818b032e0df40c1891d125a23dc2a181f3126e3bec01e82ed0b7648f4a074183804e085401582110426006c0c1892b120624cc1188741119235b41ca88f70db623a44ab8915075e049c09f8fac9193060c4998741004e24ac4818231042a084448d86df11d2232448a82b3212523a60138903046219141df82110aae24c447485e50d464f346e793ac925724ac497c95d123124ae48c8027030619141df8215042229dc481893311d2246c49587410dbe159c49789310d42222445e85e506d25cca497c2150422256a0c1c183054624ba4aec2150422084c1ca83930e5e56e24adc36f1aed255e2d285950b4616744754183830624ca4a6c55127b5060e0c18913929a244c4814183830623dc1d7895b1229060e4818027077e085401182110426006c6b688c924c2074c2ab808d1236238c496891911d224c40638565030608c403e81f512ae25ca4adc20f2d05255e1bf8e9c923f0a0c9214557ae6e155a489c20f04225a222abc215041e0dc42ab830c91c3245448d83a311ed232648a8933074a246a3c0cfa705c2411a18dd0a922d2095c82c4027922623242ca80270b461e0448f88e1268e080c06a863306361cac98885770aa2117c07d93f908d9243e47b839f123524360fc966c91c32384489875d121d23962ad96fc91c31e0448988e5129a255c28788c924ea247c107821112b6243475588e0921b155c107890d2d060dda4adc913121f1e0448f82ae921b23240e9890f11c32434470490f842a083c10896891a5a2452486c90f091a24324abc8c90b4a00ac011859d0ade15dc21b855103b2076c21484b106361cd427a4955a43a0aba4a9c55108bd2396464891f12aa23942468956923f23242d285950b4608442ce82130542194414d81db129a247c3ac857500461674aea84292a1a10d24a6c02300360232478c8f12d663942473c7550ae91e0648988e7053a035418d872b129a00ac011802700364f5c27d89532c2614244b396ab0f022574245896091cf254c47389130422084c4ad89630ca20a6c0ed8dd092b7244c464848d12b537464ae802b0046009c00d829f293657544a696ab0f02259c3e5896103f25cba464c0e10cb60c6a228c4511191372612b8f6c9b8301f40ba4d69ab6e4f441c34197832e35a26d9c655053536be4b486d50d5e0dca6a9c72f0e52354c1cb4dad89be39f26d4d7332a2256c26d3c28d054d36962bf94229b47119c8fa4d9da3da0fc22f5c5cf0b62095c2f54d998e6a1cac3674d938d561772048c04b0121362e1d58aec9af709747d84d69842a084c379839a9abb35741d583a915ed357662683ad156d351e15183789243216c0de401d803a24824bcc1f725c6548a4bbc0d501f525d69a382ae92e33f943338fe692d3) (ReplayFast.packedGroup 6 0x517630080a708ee5194a70545b80b20954b0a4dabad022d2202ec89300b9124e23b94b51b56124aa2ccb3f120e2802a28c0af005d513e13c929b10fd45fe6ea917f03d550de35c8161289d24e6a0d8225009a24e4114858d286d513e19f830514ed51368bb8ff51c56445aa24c58d28b950ee11391d50b1e005c22d54378b1e553aa1ac3c502c21ae40f583910e7550861e29420a85b27ec4ff835b141150860b095a5244d507e3a68710a83b4d8c18a54198c4618a43729388a3cf1ab40b14085a3ce02123d2c1510f4a4f32a0bc04f2e210336239855101994fde3598340a7cf134470253dd815e09fa982c7450d910e6e1cd86ed26094c961e1873b12d725ac99253d192c61b3a090c4e102414bbe642863284a34bbc36886af04a14ee6379957c8b47321437a45958b461654319529b803e4a6a9d9cdd508514eb6ba792a4a73b11342434e438eae390a9cbcdd5084d4e4e8dd8248a72351bc21253898d661cea9bbd03f05de3e52886d059221a3f9a9b7c74b2ec547ae8ea8227002a47aa9a5c32b040607aa9a4c6510506009c1e3875312c61cea9a2d2b1049d4d0639d92b10d66093a99fc32d0e754cf62688e4aa6731814992c6ed0b4d4c7e9b386b50b4d4c4e20c85dca35719441418027078e18a48d5530f8dea1cea982c6f10b4d4c062e6947c803b0074b1152fb8a3e033297bd74f11054bce78884bd1e2d4bae7af86c31ec14b969e080cca5c7133c2689144a5bf132c7f152dd89a2133c8cf52cd8dde1092359c6b70d66169a965c4e5232d28fe3518a3ea553183c39d510d85d64432951c4d1099e469a94dc02502c54a4ebaa8120a51f06042d252878d961b3439d527d990e584293dc6ef126d48f691e86c50d8e461293cd2f3026d49ae31d9536a4cb18e437185a6a487258c368523da2721b0c89b5237990a349431c522f886a139c21c52238d76349290bd1cf0e5e24d2858cea31f5a05ac85852038d5e1b42900c5c1298547ae2c6824e9aab17646aa51e9a35618ca199c22f043a4d8c19991d3990a169a8e7c74b0e21473639787270da1472eb4d837a9b6b36d424951c582c607aa8e0c3031fad244e4899514a35f173486651ada21210d28d5c963125d468682f847720b945fe2738422a19b16bcaa948a98b5e22a466e50c980b2173c8f54d9d9b3a538285bc96703d5420e089802e92f7420c85b8981025a25ea85bc1290256262a841c9851386049c4c8507ba526504a299c01d0a651cce08b81628a731ccc29c50758b765622823c5ef0f75050e3518142a07b504c282878488f700ec23d80be9afb4c346be951294f74d8c16a49ef93de29ea808c60f08bd14be29788eca0131c1c30e50058a62117a7fdd6e307a50a061c882809fbf0284719421f88ee087a7e2c1931f4f063c0174f89816211720acc1590241050e118835302853a764a380fa9b9f481c08f4a5d94ba373c7cb490d80fa07d41b19341121938fe41a96fe9c130ef40a894ca867b0b1419e48cb851a29aa452c5ad28d51c263848305222e19ec1858ff505b6012404680e524ee08a48c591770b5259f402184d10bca5d0c1f947b3908e125a384c07523163b8c384906904ae42dc03287b304923a741b98ff5053a4b4a3d9c0651c12008c19587b31fea011c96980f701f238fa3d9c325222e0c647b7906905d653043de87ed2aa11c269078ee280bb16e401f867b07ba040c26892131c560bbc70e8823105207bc915819d0fda223caa882c30d3a054436f873f0e12232c452850500ba1eca250c6790941385e01c8e169f0316b48e74e9fa7b205642594e9da0d24acc2cc806504923a7416d82eb06e6445ca508019053a023274ece9d230e01941248e9f22ee012c04694c5053a584c1bc4e9fa0d2131c9b94e9d8246462ca8391771d3a34dc83485af1ede33749a294c09d3b541c8bb92b30b1a01941249315258a0b6c182829d222e0de433d86bd2cf9393617795509c3b134470e88209c97404425c84cb1ff53926327848721be57a2723c0e124713916281933c9c871abcae54e4183fa4bfa22cc45b08b2183c29b4e3f83d6259c900451b83e60ea4b9d851a9c7b003c00280bc99b71d542858cda9c7700f401d8f949c73166433f93330681110e2bf84429c6f160c34e4e35a83e5302719d30d007a507a655c6791955236e07788da9c631efc8f094669b7b00dc6de4e2b8b7238aa717c05123c538b6012827e89af12dc26b4e2b85de4bda6dfd21310461fb4081867b2aa216e49098e0510520d54a2644d789ae38646df93fc86b30d641ae835714950d665008359167d38a6023813e9c4f0c6416a4ac180862b02711c043026e387693c83ee9c33135c3b84441888220e270bc0ef094538562dd82ed2d21384e33d83f49c231a742c1924a9c1f0bbcb904e0d8cf64aa2702d21300865122701c0832a8937fe2dc93012b55326e14d82a4949b005c01281449093212464d8a4d06c2308a6d0c59f0b2218d26cacd950ce1354e1e1874f0dd21bba625c71907fe00542c684249487154c98848f7aa5223da4f8c21d1c06095c6d049ef948627bc1d089f092531a9c625433d86d6354cb1b833d0e4e24a211ac757125208d26fec66f1c9937ee3128df98c56169a313c6270c5e258a6fac3c10eb65d3a6f5c67b0b661c0c2fb869d115a47bc3f6827492870bec0b489428943)))) (q (q (ReplayFast.packedGroup 6 0x285c5ea8bd12aba2f740fb815326360eac3a18bd717160f4cb93836d0d4e2e8289bc0cf02a6113a2d1ca25075a27aa0f1c1e311da062c2d14885910a426e28593e8910b584c44290cb0846034cb5648858ea6584caba94390b2e48c408c93eb2aa6553c521845c903f216c9f2455997ba0eb454d43cb87560ea4555425184a22c2412895ad04a2584c584425184a21564150865f01ca426c1e542518ab20a8c12895ab1eaa0a840729139103e44bc93b804b0bc65314218954d226d207e01f85af19ba20b43c780bd2826028486b8a6b22650946b09825107971564151865f01ca2efc4428a1706c60f2a128c7530ab20a8440f85e300ca094284dc8852ade10d493b9005a00a426c833825f1dc1426e13082651d19401689c904904c63b1a442ceab24ee22144f8c9f11dc2096485a49f184ca096c7514885a27244bc76385af290d0dd601f8374903f1d4c99388848bc7178c824902704b6419a2f1d09b04c2094c85a4559aaf20a8c1bd82db06f227c42ac834307965a2493b8225286e0c14aa68bd529822efc50b86a102a61d1c0fb83cd103e241cb9788192a62178c12e87fb1f5a424c33d94fe9e731344260916e9b931d1c1e64d1f9796288c55488b3181527c62ac95791a3e10d493b968913e2351e1518379065a10d442d82a127d6080c3ac91bb2d464534338950d0e761c2ca2f4d1f85421564abc956f2d121c26384930305460dec18282a12ade0de4a1b8d4727b24a34214801525411c26150956f082a4c0c08c82a306f20f141bd80231a8e245c397928d24f637ec30385c10c711566abc82a305421564480837906f61c246e48d1f264e0c14bbc928d2ae137261a1822f17b62efc5bc8bd10e8e4ad48b083cc9a3f4fa438496e72aea55e415183790ab2008c150865f01ca3724025871928c6245c9f58d1f0a211c26abc82a327d20dec150865f01ca02242188f39264e542c18287090fc616a42c7946f092e211c44d92551e8620cc8734f39a7d210c40458089054655e41bc83c50ab203dc07c80230542197c07293eb0eb23724b009333065a520c39d86710b2e07ac38581949b93416c80285bd1066372479c5005a04e419c794905d0b5e337401f8db5105a417c3c78a6b282640da2acc0f701f255e415182a12ade019c9f4842f2ef20de41bd95752dce5c8c6868d1927d61d6439d95a90ce2181438592312ab245fc9de945f14ee40142948559058a0662ad4c1192aa629b2abcc6bd06860a8c150957927d21b2cb0983cb2d12530499591d5044e4dfc1b9930310b61f8c00c85912caa0d021e5c2a3054208bcab7890117a2285c5df83cb16f1530616d968924ee089418294c092a711b44a98472aaf3584c9f495a906da0a8c2859578ab5301d4aa683430546584cad455c38a5a148cb8955b983be1ccc3b38314879707dc95a9161079556b69f482032baa56b2a86d3eb0eb25432ad6cb1705462c1c27d95ac9c6b00f471a55b78d661772ad9cb07162e56b64fc848b86ce122aad5d5ab17960d8c51155ab86ca0da450a448b960e2c5c4fc8b1109162c3aad4cbbf1742471450b55938e7e2faaac8c0472f1955f6117824b256308749585579942e2efc5c58bd51a462f4a93dc74d120249ec912557394ee55bc9e552afa55e2fe2ab2c6ef272d55765ee8a17177e2a6c4598bd2aaa7193c4749224aaa319c49129534aa9f019c686842728be19c2862c26304aa4312aa6c4fb27d1520623194809a4707dc691554b94322f8c0a98a19120e2f02a30ca1917822f8c5f481f715f1292ea308a4b06ca297aa9cc5ad219154c676b825d215554a684e825d1d91549635995ba859f0b341678372a137426c12b9138a4d7008c0df81c1008e259a2acd5590b32008c2ac86f503164df405a955f008e49aa29cc1e30a7141968328edf04c646220cac599032a14a4017818f24dd547e0ef80b51259545e0ef81950d0a0d02a89c0b116dd54464b38766aa0f0b141c95501862a12bc8075131871e046c16c4557a2623b1c8248557227153ee31486230cde490a0cac19503261bd2a76c3c5125a00bc0f5811b06810a2e067828a9e733ce441990aaa2cf0c5497f82d8a0ab3b448b3826320a9107620e8900a76716bca7685e6a38b0544483515390b6454c9d94b6fa4ae47125b6c2312569282e5b78a0b168e2da45b683670915496692c93bd003e10a29d9d0cb276553e62d794bf07d953de0218f04a99b3644a66835706be294aa66d4cd1731347e68f93ca90df012c43746b58d6a1772989c6b5262553be84e904b04ae451aa72c25b04c240a2a66c36906ca28a2479c8f31e4d51660a98906a84f16fca134b4f940251640a98b4ea9970f0c0f554c1a96e52e412e90ab1f5a557484954b9a2ea4454aae8ff2a96f3b5c739955d1d7902162d5825d0b9e0212a51c5b12191351eb5f8d46a90f426ca43912ea92b4b4462d4d7595d235d2946c729251948ee19f8341060a0dea68ec015003e48ec1144779867e34741a043f787ee24ca15ac241056a1de2a46c5af1065522e02285cf04ae433294fc5b1253d521e01c90c8a9070cac1bc5471a4ee3a3294fc037253d432612e90c8a0f341e4748546faa96506a94fc263253d117e22f852708e5250e01a8942a8db0b6c944546b8b7a0954abd5465865e058aa31c92d06f136d6a7084771b6951861b483631919) (q (ReplayFast.packedGroup 6 0x2fa28cfd19f05fa0b947e9519fa22a0bac7f94853a5aa214a8ccc5af297e0fca436c86d06da36ba8b0ca9317360e9c5c3513785fe510a898c1e5122e37ea429c4f1008e02344ae88532ae120ee2d5883a9b7b098c6de4dbf85de36fa4a1c4c1128530661b38c189bd70ba46f5492583e62492116c023045933e60fb8cf8982f07bc60b423f847e5d6a85bc4c925b9426e31191aaa06700b493e48a58086229270ec0431c39383e2688e0e9c8b00fca5e42cd8dda0b32521c74f148508d61b782349bf7008c6fd46858d0a44c2277c06f09dd38e628f84610b1e11740128591096137be31486230046169a6b1c22f2561351e01682a49a63159c9d447eb83e21faa227c1ef089d077610481dc8bdb16e42f644a38072128a061c3530185164e1df8592924b15944924d1f8bee358a4b9c3bd12e533e627e972e982f054c6f743e58a060f921bac5af06e912061d184809293008c4a442c7ac1a0b1a607d0df2add301649985dc955b305c55683a7181d2f161bc84f100460124962946324751c263848bc4980356ac8194bff97fe132467c4bffa33e133c7fe445f88be11b25ead57129d92f2e1b18a2a978f00ec81e4bbd8b2e2e1600f914c96872d9c5a18367140908fe217823e97070d64591495dac1a2572166c2cd07292cf60118946966f1d4c3684a85950a2cdc1d6839f16792a165478a85150d2dfe1658392942b0b3c1ca43cf83e61d0c1e749e1871a0c52299d74f0a652596698819892731a844f04937a67a46647254909956230841d68c3492034f1453447e58c521d3449b86e526cd1bc698f873a883b2e6c20e8b888b472ef4a3f455fa16e28521e5c3cb2bfa2f32245c04d12c90fde125944904910a8e0a096a88543168c50a41e3831a078a128c231174504661188b84805b00b415183f7160e09444fc811916321d341508a81073e0ea45828b012b0e1ba4ade8c8703ae07849b79435162e553424542a187ee0464b1a8b18823300b415183f7160e0a8457f825107560eb41d08b0115022c140fd818b2c1e0b1439387310de20e4c97a826f14d650d497f937d02322c4458781231272052c58684ff05121f943d1952306860c3a016c3f716060a8457f83bf05462c1c12889f903ee0d340a893eb27d21d6427d89091632290c2af8b1315022c3c1cf83a9089e04a45828b01019e548c6438b0d0f3e1b64480885f09ca00b45884909a7d213ec101815105460fdc583834d03ee09441d6874307422a041e98b0510321e8ca91812325fd1adeab7843486cb0d5c1b28b988a8f0e7ca3b441d875a2a4a1fbc2a30a8e2efc2a382a327d64fa448495ab07ee157c288841d142e07dc9f5855f0eb2290c9f484fb0772094401182a116f22a6c5e88bd317ae0ea4067844f1716054435b8ba087ef151c12885591212426c15195ab0a8e0fdc12882a12cae2dfc50b81f707a620543f08b7917ba2f441d583a1256a2e2c5d982312ba62e825bfc75926364de408c9225219655d425249098eb20fdc48483630696480c5084909a7d2008c1fb888509f6151c151955d0a8e1ac69bc8bce883b1d3412880230546193c20e9225126e18a435893252ad9151e15193eb27d21d64b0985092b56151c5e58a1517862f140a986a10d1e2f34521855f178e2a6424d81ef1bdd151e15196132b564fa428484fb0eb2094401182a107722f544848a43180207dc2a38b830e8e2dfc6a383d3102a1f8495a823117fe2a8c5d483a90d6e2e4a5ffc1f70e8e0f4c0a9972f0d425c9c5fa4b8397062ffc5f88aa917f244dc6024547a7d2151c4804c018eb2290c9f484fb04a2008c51189eb143a286c50f8747075207cc24d8a0f07a61adc40c8a1110c624a2484cbd50546584cad593e90a1213ec12882a122c2168c84d917f0e1207dc1e98819102a22f43f090cb1802351c5bf86a112124ad2600cd1f17f12f5615196132b564fa428484fb2c6a4de45ea81f717d238e45fd972f18012dfe0fb8b7f2e5e2df271cc68f17c1351e0fb8bef2e5e2fb254ad3d515292216a7d921687ef0a8c1fb888517960dec1bc80230d6e2f343478bc29a1b07bc72243f7854622141bd83790686008c1fb8d472a9a1adcaae802305460de41bd86b70eb2080c0b086b9078a0a8498d941f01ee5b9c0f58d0d2796047c71c84b09a1b55bc686891703c619c285bca250742284a6a3c3f704065752420c1fb01ee022404590b687ef22141fb96568e132a8c1d68c0087ef008c151888506f20dec35b82032a9a0f141a1825122c2507c8bf87091a8e10d43ac8023054622141bc837b0d6e4fac1289303122e21041fb950c90830de493b837b28de4a343bc8840a8df0f14336949d0b7e48dc19483148e130a8c4428379078a008c128837b27d6080ca0f875927d20a84ab7870908560de41e2837b2606454c2eb86ef27b21de443583072d0e2edaa0fd30310b603ec0de952f01a249ee09d813d005d4586aa6825100ea45848bf46b78eb24fac1e28c870ce2506435b8d24a2ff168c0fb909b07a620643d1817702a62ffc5518c012c662fca8b0c08b011201d4101954d004658d4116812317aa1ce484dc7470e86302a5eaca23144a1a3c50d4885ac260a8c5df909b110a2404aa696130ea6094415182a127d21b2c8b087e3283e2f528b0d3eb12021d4c12882a3054219b45ea855f0db255b25eac34316f2) (ReplayFast.packedGroup 6 0x281a0dbd3e9036e008c045808901f203dc016834300ea34b401780af03d6100c4a4961306f205841538277047a157497884fb08ab2fac5e0883f2a95100e07c80f7036e022c0448191005a364c0118d2d005e02bc0f5836d2b72143422a82a704ee50a4b3141b78116022407c80f720da08b48fd8145080603dc0118089011641b44b380f9045a47ec01780b51082252401682a7060e115c1bc832f02c20cac256829b0e621a244a281b70479115e0118089011641b44b380f9045a03dc8fd802f016a25240c8802d054e4f041b692c7247640ec22a851f08ae1184219506da0da4fa6b09837aa0db584c1bc808b004603dc07c8d2d005a100c153906d086217140a096a9062a0a6c1648944a0db0de40458089004600bc01682a701f203dc2bb872b053653c4b54503b8b2e4acc6d94c81a0763e7c835945d20d9100e201808b011203e407b802d0322008c11689491082259c9f48da70c120a9c1488c8106f20dec197855d299532068fd8023190214349c1836d0ecd4fa60458089004603e407b8403045a47ec0178949293a259c4208191016a1194219938324760de419794caa477143496344038116022407c80f70806584c6c9c02306f20deca288d2d2cc532062198d930b7e47a2201c0230116022407c80f70322584c1bc837b1a5a00bc20181612a1a520c973866b823e0c52201c08b01ee03e4b09837b1a5a0de401681412d5219ac201802d0c6d19ae0458089004603dc07c961306f634b4017837902820c5419381eb016212bc16296a905b618540c8834329da4fa4218846b0ad6545c31e905f005a01d45428ac90cd648ec7cc96c9034e0a8c2f292e88cd732041d08a1b0e8a179433554ed805a100e6438402a7d3022c07b80f92c260dec696837902825aa401685770e56100a82fd05f288645ac8b690ab28ba439a335c1ef0cd6235c651505fa0ba40dc813945d20bd24be51c892ea58f008c1b690699a5a544c01749f5825a04ac4fa4d8b854a4c641574c9d993a308c55983ad187d356601682a690db022c07b9394832310bc0c8886d275e0abcb0981909a5b47ecacf831490db0644b09886c9263567c4984a5d9a5a297264ecd59193a0ebc5674d598752362a436c06725a6064421782af10da0dcc6ac906883c7078c0de506990de10bc15787530cda50744b495010d5637ec5f04fff97f63ca65e183ad15412b568cf9066909f171418a82c9258d112e887844b22dd157e11f8f7903563c42151cacb15a908fe0d681a71ffd0646aa78379085e21bc03382a7055e0a0c07b80f9011608f49eb80270e520a8c687819108da08fc14680b329d908fe43782af08da019c1bc82a701ee03e411e93d70e4e1cac3a78283004e03941bd82db068601d414d822f06560c94aff80d9072a00bc9e2815b27d208fc23a849100ea211442791ef0f8e5184794855f17753ca681b8f292a8641a2a30c0410445064603383792a9e0a9c15780f701f2022c21793d70e560a0c0138409068601d40c8829b28a229dca30419180ce0de4aa782a7055e03dc045842f047a10fc9eb874f0506009c9a581910ac50a8e9eb874f0e561ca421f837b06f2532c47497010aa258940ad8161241a12c41518916aa2f0c9cacf832903d600bc64295170e7556a632d964cab1b147486f5579ad9a5932a28c3272b3e51440f5554f805a553cabbd28d0fc608dc152554f885e4a2c0ed81d700ce00b496984f106f60de4336802d054a553c397832d06520e5caa9d4d10535553e336823713c25aa414d554d83ea2be2aa0d0df232d4d66a6893588ca7121441a86532a3954d63338db4a9531d14a54552f8ac64f6a983c043260d548eacf802e89db13b427184328abf157c3848a850e8a099c3ea88c11b1d5436906842f2795532e016947f0c6d392e98986e493ff37ec4fec64d0bb924de49b84cf1c950d164fe834513fd0d865918361140130ce5848bdb0bca2f62533cfe520ae0bac885434986ba0d2251cc2471b2514beaa0859f14cd0b4e2978900822f046c08b94cb05a50d5e5cc8b230bca30ca1a3c35d06ae0d1c51c54f78aa2216296ed5772a5a4b72a66ca59185a049c56e52a98c164aa2a60d0112a6a5d8aa16d601106948c6305860f250d12b628f84ac979717dc83d4b838aa212b22fecb5716be12344d045eb8bd616c42fe435997060d645e58c20999b33546458ccd185a29641d59458968b48c4a1c865724cd2beea66942d15f60d9cb0e4afb95f62d12a5fd763268952f6585835d1431521ebb18372a8df51bc5354041808a01022acc559177d4e261e29388a90751d49e5547f990e34929f4d6c327d151de536873a9b7f13446df47078e0e06b4b92546fa7821882a24c0492f3602324f0c61113c209faa1ac03f29ed010601e80411e21507e85e91ce8d9f1cbc39386ce9933326457553eb8a3a073c9b053e99792301c5108c1917f94bee23692fb08e52b462d8958c958f1d2c9e843a1958e2bdc1d08ad0a7ab164431953a9961e4df658c868f162d35a65988b69151635a459d43b18f86203c1d853679692330c2f28cc0a67b1cbc39885dc9d5b00fc756531f94965ada96ec4cf23494ade16283970e5e1de2958d26f1ac549f667a8b590bca33ca91dd4431f3d485e6498cf514ca33bc60cc747183133fe00c92b69933341c64c8d7719fd46ae5f38b0b0bca))) (q (ReplayFast.packedGroup 6 0x1d42368473087614f44f793470aa215acb0189531a2e009406c83930a5a052c22b8001036e1154652851b1965115e03a8bbb176e45fcb814455854e199c8ba90ed166a3db2153d1171fea45dc70382a71edd0f36152808f264e0abc9468bc4854b023c0c884fb078e483c993834300ea1b341b68d8b263203dc07c82a50a1e142cb738b6f148e4bc40c58454854b023c993976b03224f04a85858f24ee143caba89528547117c92b426780ea2b24542845704ce1f5440d82a505461a241e642a595922524b368f87224a406487f91b703e60a92344c6a10d111c3e0f7859285470a8c63a83a7196d146e3478c7714aa2b5c65791e5196106de483944d0a36372440e88130e1e1a3c0db470f94924cd453e451ba972199c53f4405985e323c1d78acc854f01748bd42a580761f7a047c08f03630f1c0c8cd59054903762628bfe811f037404a80f92dce55d4b6f8343011e21bc0258719005e531492b819106f206c49d8934719b2557411e80948363144453b93cb2b86047a0c8c0dd012a03e4aba96df2dce023c025802f24ae10142c7802d054e21bc9e097110e3206443a5870f1a2e11bc2b094a70331064606e809501f255d4b6f96e7011e012c017925700c610142c8858f298a00b4153886f27825c4407b80e506860644357836d06824e0c16b838b071e481c664829b1a2e366427d8c71036234dc4278a4f2ad227ac50d851b143d213e7f68ff31fd63c3c1fec009043d06c65cd8b9117122a4c507419181ba025407c95752dbe5b9c047804b005e495c202858f298a00b415380f706e606446cc86cf053609fc1c595672b220c520c8c6cd09f60374047804b0e320d0c93a955c811f06441bd837901ba025407c80f72dce55d40478c87081614443a78a4325e21ae40b0873b03d61ba40cc408f8322037404a8343011e08f4afc955c811f03740d880670126011c538819106f20dec04a802d054e03dc28884e707fa24bc86f808f2d52213c14d492f94e2346404a802d054e03dcaba95592eb6165c3bc96fa87fb019c049804714e2346404a802d054e03dcaba96a90ef2554a0d8c19106f2037404a834303624ec411e8cd92ab906c60c8837b06f2037404a80f901ee55d4b6f85110d7206c40238307298e2f520d8c0dd012a00b415393c1032206c41bc85110d7203dc07c816103d60ff49e584fb06f60d0c03a8a4703d6063433543fd88e611b429383fc83630254016837901f203dcb738637140e14b428881b117a514b60b093cb03d612c4291c5230a5a11aa0d8c37b06f2025401682a701ee5b9caba96df140e4a948078047060e531cac8946303624d62167c47308da1494808419181ba025401682a72aea5b7c16783730d5e2cac3aa850b262206442e28acb268e5a849b7892f14da2d12565c0dd012a1d549888b2b09f6142c16783732dce4e0c01682a701ee55d41a18075169e29c4a1c8e7d168a5d8c14d852524de29b41c6927515952d3e06e809503220b3c1b9802d054e55d49e08bcf0eaa53dc61a419181ba02543aa8b2b09f60b3caba8343169e06449a392f1012a00b403a8a46832302543aa9311165613ec28596e727060dcc01682a72aea0d0c03a8637140e53dc93a846509620644a6882912ec60e34565ca5d15950646b73938303220dca638c3cb17360a845c88b89152722cc5494c35a98211b2538d6cd211d0b3e1b680dd012a03e407b96e7186a2cac3aa850b26222dbc53880dd012a03e407b836d2dce2cac2858b6f0b8a13ec01682a72aea5b7c1a18075283e1a1494386552d9a25144a982cf08a930d606e8095005a0a9c1a18c350c6e2164595855d09f6557261ac36d012a03e407b96e72aea5b7c6438c35062a2504a6395910536062ca684c358e9642f44af88dd0e760a6c356838b16dd281e2cf93d48743281c1d08c71195130be1d583a915c92b2e5658ccc969f019c988850b168a109c2328a6d0ddd06461a18075199a2b2c52e83251f6206445aa8b3f07562d3a565cc31186a30846178ab1093635da538c31503725642529c02d2aed294632880230c4a37ec35982470bb9291e5f38bc114322a745f087491bb127be066846c88af115c5658a0709fa140c4f74949950a2b242f28aca87fb11b423983fd1a2d23068be8f6d1fbe419a420d44328c25034b648f99102e02848c98257217106466408fb12da6252206ec0dd06f621042878dae81bb064406e88c12b820de2503cc83074106de523933514e103760db80dd0549278633892252c81037642080dd10a74a343f1823681bb06dc0c888c110820a94336837919fe13c4011885313c2012c2df808d01ba019414d860904fe549431c49e1836e21044f092b9107e4e624f0c1910866210427d81b71182214c01189e093ef3e7cb4249e18cde19b41bc834300ea5aa418a8329058a1774a0c845490a719bc336837909e2008c31586251a8e1acc9c4885313c25aa414d85dd22612526b678fb0918306dc0c8836d0a1e04e43aa81db055e008c4b493af1b321b3c21986a90d5616fc46e85a70c12326a425c62d055d21060db82ae907f011c0dd81b927191f4e6778a6528b2324a344c84b0bca1f544609304879b32bc651868f195909ae1e688190fa6212c13589f71a0234243338efa88af115c34484fd0a02286a344ca5309fe329a22bccad14a2140c65144038a06) (q (ReplayFast.packedGroup 6 0x34667d78fbf1ff251747fb4841a886416c2dd8840811f0dc404747378e5e1cd439b86f09a13181c7c44117822e0b52680d3c1221229c2674c36b01b133366e79428996f44242194cb3a8863baa658ce5104ca3cca657cc350c3532b612f8265210932a69749013097a4002653c611071a38b44af4ca580320094a4f822890cf28f44338b9899472e8c5f18bb508a22f9264dd2f3193313448574c9381de4322640c5f70bea43aa617c043007239ca52ad3c114d51cf69b28a5484b3498c3ac873d148e096436886af2175303e356959896a7323431580230eb218949214a478a1e10e24f2cbc114322a745f58be12c662fa24abc01927591cf612c92630e7a5aaa499c4e514511cf66468259004618ac93188b915f6255c4998c8084b31cf46178c8d0cda1cf45e78c8d1d5617041148019299e1b5c0d8873d0eb214249d6825917c11cf6646802d0cbe18b439e8b530dae267c4d5850f13521a3c4d1473d991a19b432f862d26f21d6475581b10dae4a8499594cf09f6006416d873d24c6557239eca470faa1cf42848435275a102415d85b907de20cc4118c0f01e203bc4288ea11d9a39c42e792cf09422be48cc49e39322278c2a189e4991f2d045a48b61140614245ad8cf916b132364298c83a4c6064238ac55b0e29320645c83c515f61d64011862d0c4a255c9c486b326c60b1437a833f0aa2587a63bc9bd0d1e26da63ac4e11a4d096615d969304b23ec2061c73f01852ef61c68bbc82bf2a6c1d38bb280e7057c03949098bee1d82039c0df00e51016202890898e34b8c96f8fd898cb17dc77c4c35a48e0fc2617c02d0cbe2d4c4d0433986760ce435981e50c0e547a4abc0232d5622e43128956975f0794a8f4b53981e2d4c0778ec9175e3a825a9ce591eae00e45a98f36981f3b4c0778f6096a7173c5a94bc5a6c60c425a9cf61219a3d5a5a1c5dd264924ce1648932967f11b4a4b845f07311cce39995a4963b0fc46d290cc960f05442274ac995922c2a56bd04d206a4094a2e904e94e716d4a11924e896b12d48ac47618b6e1d841114a49860639c2502cb65140a14045b3435f968629cc50d8369194d0b8e17c82e31d110d6e00a8426868f0d7c59f8b2306b62d4a1a2c347068a2c723f2c0e323f51b5e3f286d71656255236bc7e50dae2b5a3f2c6d5005a303c36bc7e52c26255461a84390b7e1f9401187550dae258c304928b040a2f140c847e5a43a06446008439086e49dc2048a491d562c1c58b89f90e8e07dc1e9881910c656c45888c2f186a487421b8419087216fc0c8802303622f1432897750fca18249844a49986a48740c881b1052a292414996ad055d30d660d921d032230beb5782ae944f00845134c1b805a1d6494582051b152b5e90e95f918022b5a607d21d155e3004afc8ece97ab26d45f3848d17bd1fa63f48288978b06c4336928b149235025dec6110de92eee5a68a010a062d4a5dbc68f16a525de4bb819088435d6c2104ad3990a1ae4214444b95a644ba135c44b04d50d96122819086bf0d94646835f184129263378a48968b2d1472c4b4f99d200ba5a2cf6104c63c9a56bcc3322c52b2e829944322852b265f4836914312a4e16981ea94ff1acc19f4421ab361084a9b85d7067d1f36a6b95630f9929c632d8a7094bf297c5004a7d86a20da46324a49804610e421b85bf0bb64424ab78a492832465ca4090de94e3038414d4a5f965a0d545a94a55a6b6169a39ec73d1ca6099412c8f3e949f0a344408191067a09ec5de8278949310dc20c91090666489a523d529228d2206146888086a728ec1a98a5e94531cec37786ba944f007c0cc91ba8a0f005428349578d660cea4a4c00d1c0924be0c882af01aa0a6a427d3c10551206e01c807e8fbf16bc2da91688fab00e40218e708e7b3d8472c825d1e6d1a7e0f0829a8d33567c16c457d8d3e15f434c4689981e465a296c29f2add0d2691e8b98868b0d241a2434b852258f21a3c3470a5a28a41a58a268a5b0d8c1a88c1a8a37283c03e89ac8933255c933436186c2364452f835f145506c61e081b086c30d845a944558eae115222bc0d52bd111563a982ae88970be417a9062879b4704824426ba452414a133d59f05ad06dea20905a82c3056c0b081a71f3a3e6ca2e8f9082c33cbc791945d1e59056e79081a71f1d0366047920f060a06dc1e6837901b20254bbc80f92ae21ca42bb40d9879a0de40db8191078e023c90783052a16163c2c6804924ee0894107834308aa00b407b80f9011210cc116840b27ae10fc39e87270e5614f415280d904ce499c214815b286e0584a86802f045e12649738c992ce601d4585826b1781099e39583c72a3a4a549a5829a81b3023c10780490322483c1828455011206dc9eb8727054a1cac20580f9044a08b407b802d01ca0f341bc8319078e0b6ca85858f0b5249dc9938217068611b494a829b045e0cac9a580d908be00bc23a972b278a099c807849107db211442387ed104a0fb422542a5854a0e5222ac1b7011e49dca2443cd836e023c1e68b2b01290f3693b961328910a961cb82771f4d06de047920f009208941a182a506f20f340db8455298a50dc288445581f200b427d804900ea02241168a46836f0f3407c80f7005a03941528379011e5dac0c893c109f60f1c141920f060a0b6ca8585910b1e49dc11293270686) (ReplayFast.packedGroup 6 0x402e423985de08e2345c3db0d1528563768a14832b165c0ca4bc38e9a5062199c21506652446177891095e70ef46984641869a471231fd19b154113a631f86410f710886110895481b7196c06d908e84430e3c110855b27b6212a110c509071e2bcc16d82af2e02281c0d882a903a61d7493193db0d760a0c93a84650aa2119c97790df095616a42e08bc317ea10bc95c831509d22fb4b6889f71f62010411092890f7a34648e884c10efa46325f6cbed136e12345fb4bf58a120aa415781d324c62f0c2558343086a10a42838f2f2da213f685984fc97874acc808454397f62a845fa8bc31e52150c1e740db882e036a4b6c4352d124014038896ca36f176c21a4dc186d2370231dc1df03ca18ea8d8c4b921d525665fc8b17144625644dd51a58ee247b466e4af3871e4cac15783c122fe0ddc284875d27b6081493a855108ce156c04b82a9140e269457985fd8bfa2e62579ca5d064a28f4b688a1b15e6049c8cd8fad1f2e095c7f9519b875e2fea8ccc3af163145fe93182aea167326c077969292cf259c0df47cd9dbe45cc85987cd23113e8639583d8935315740e0438f93523e844d4838f1b4218dca4c82af07821d44978850927b6074c28392b90e160aa421a95a91451456641f922f238d394e5e08a9d2ce62fa450c83e517c138b66d28e2d1ca636ba89bc6092c2e4d424d4c38f28a6368431b874f106e0abc1e081d3243a4f6c28482a909561aec6428d250c6a0a542df85c1135244c6b688b0a9e5f286c5878aa117ee26dc5fc807d0bca4b62274c2a907aa0a4414790c51e5e1aec27495a4a24b4f1c8b350c5994e1cea678d58d14e12e26386870b126634921c7c38f218a025a46bcca913ee098cb49438f871e2e6415792630686487428488d71381269608f84ab096229dc14993c48bfb2c045c88cf1172d0e3e31b88372656297417a811f06ee0e3c4d2920d0f950e3e99582f514ba18dc3a783771df218d42df8da106f60ca4193838f106e0c9408f85090bfa5b444d4438f87820aa41ea865b01c20e3a54bca97171120de3a78553106d43169788636879b22e415d42f5879a0be417a82fb1f2d0f361e6907985fe0c047ca47378e521cda7f7c03f29b93e86a4c8eef886610e403392d299eb41249b9912e8897112c8244c17a6720e625b5c0c712e52c966c9927294133b2425e8ecc935333d450d48d7945a2c9403e88d6934f567c16849a59fde0bfc1808fa09337012c83c8eef218a081a27ec987134e266c4d4897d134a126c3518c168807100c5b584ff1411100e27e84029ad335a4b444d138a1e344a87fca3709fe3142875cedd01de3da269bcd3720b93dae7b580ef1dbd43368ee919705352bf600c804f15f914e620a8657090514ce2cc85390a653be61e283291909079e37881e728563be27f7cfef0606418a048c06501213e2e86f956f1f150a5e14b8248a1930064acb50c38b7616e42d690729527138c2708a9287870f0c99c9286a15f16bc9cd40db81b61222856c3c305a1423e01780db273942162eb9370a0fb33442f28cd2963f076c2bb49998e9e4c420f8cb2915062c9c2a289fb2c5207c23d7c73f0f5d07c65cc899915062ca458f873f03e21eba678c5e519512be603e8af898df31bc6785071827a5442378ce4b0de141b634a8b54a08b0c1c0e7503b8eaa4f4280cc56b28ed4046aa084349d3f166490c8e9e9f4f1b0c34b4f9f895e373c18a4f9da38e141a7ccc32528653e4613193ee9f17121424180df2d453e268dd832b2bdd31f60f081db037924b65268145125a044c1a04c1d864e0ca41c7c38f11da07aa561cc1d18fa2b0c5724c7d875e0e8c63e4d6985fe0ba46b4902304ba41127c3ce811b63095c7354cf195da0e945624c7f813e246a420d1b92d1223c44209079014231fc40b81a70f161e3c3cc882d24220fbc8374c7f9f323a946788e8104ae39a2637c3af074631fa06dc0db1b612b3e6118acf074631ba797d59f12bd3c8e0d38fa49df31cdc27a4ea58b72385a748c3c505260cac8e34e878a160dea68ac70b0d063452742cea504ae3baa0a1c745028533c675291371d0932ce6598e9899df3c8c0778e8698d33a440778f2e982b2b9c60a89d719e231a46778983018e4a3a31dc0b50c753bbe7778255218514a629481ea92071b0cb4c4713860e240a126d109049a4e22372c6e50e250e3e0f5838f04cd3b3e26f84529a7b1b9c69e4ce3834e3e2a665c9d519c612346654e4b8e62392a750d2b1229936966d284cb2e95394e1318d929c5b49cc6d282631b3138164eb807d14c93766287850b0845333e66a8add0a86333a6e7d74f25593726b1795b09b5f132c6d74bb7976e2d526d7c4b9233516861ca85a10725369683e90709b33469425e91b09b27132c25c8ee69b2329645a6807d139d35de903811f072a0e4c341959c928b0c1c994469f80460b341c989450d3d1a16a2386848e7301f439c4ccd860e333449b42d3aade092c9c985d50bb2077c0f082d309f11a1612593930d0a358a6b4c2e91d112bce5798a1a9abb309455b8c4d189207cc6ae8efa987b0c047d243b1a6e65b240db905b076221da46bca2d138230ec5928c3d03ea17943a288d699eb33d493e8cf313ae2d64a548cee95e72bd45788af313222bdc39f8d4c9ab35884a0e4d419ad22d9a69bd17904ae42b2696c80f076d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d621a866d0362007431686290c461d34011816f06f21acc9c481111a4a1b9ca908e4b1d3e05cc18380f482e724dc0e08ae714ca275c6a48b5882df008c00e874d0cda06c43118629086a0a7cab786f106d60f5427d862d02de0c1c0f1416f804610d4ab786f106d6102427d834303e250740b78315224a2e242eb82b1218a33340b9832083e30dac27d830503c7585c41b93db0a7a05866518be0803b00740b0837a803b0074674837902c3487400e8cff02c24e0c00e816106ee0364336866f07aa06c467f842f264e008c0f8850927b64eb40f182cb94ba09420f1c66d0cde0ca477c9527113a078c9b185dd1bf1078e336866f28d2078c2b1425197225b4458041f1803a05841bb9327064a29745c895df1735058600e80d907aa06c40b08047271e06ee02a93da82c3007406c829f19d213c49de866d0cde0f540d88cff264e507418a8de702c237ec892952e82c319b467f81b10cde4c9c18a895f06fa507414f93f305b613c49de83c9085e165c35a85dd09661cbc9dd8399199248e468b93a92da20ec4550816120bd05bea0e86bb23a5007600e816f26f21cb20b7c01d012e00741bd816f27b505ce7549689205e2a720b7c01d06f610e421a816f08ca1424344855126561d6c1e0866d1d9e219cb4488412da218fa0b7c01d087210d4284837b053e55bc2b1945f0eb60ddc99586150cda49644ce817302de2e320b9ca3d03e105be6379688803b05cc9cc817302de0de41e2831905b610e421a865f0686008c00e8225060e53c428390c30eb214245748f9f0376189431586b301ea176c8cb932508ea09447168a8512fa46c41f1425187420fb424741bb8eb215d40ed84fb28be10a40f484a5039e323c71683a11c0a1f4a00ec17302de0de41e28439086a008c0dd86250c561acc00e87590a1215d407a81d703b60b2416284af1bf65ba43778d470dea0a6c94a8534803b008c0b78379037618ac31286b302e60f1421a83430c2a4764ab785db2d5219446fd92a1002e11ac00e91970eb208dc224974f0db624dc2a1401d882600740e341bb82e605bc1bc8439086a06ec3ac85090aea075c0ec81db256e094418a84af126e0e84b448b5884a317044d586390c0e07a20ddc3c5065a5aa42e086390c0a37f20b9c1bb26f2008c0b78379037618ac31286b3078a10d40b982c9058a5ba43ac8551261d05ce0b7837903760944011862b0c4a1acc232843909f610d42048343062a048c28485510d120d040a595b32d120a84384898d02e61e7c42f95b1255e1362128c02302de0de40dd862b0c4a1acc23283c5087213ec21a83430c2a4a84182921f002a006416587590a12154439d93ad0d121b6c2a189592b6506ee0b78379078a10d4a2f8251083606ec18a8329058a54f4337866d1bfa49b491b41bb86f20f1409d813d03761c4c46a915883770de41e281bb03723754214953d03223a44678441b8b82487c31c8c7d0c0e07a433789aa84a3517c0b78379078a10e421a825108360ca419385630a1215b40c88dfd23ba14a220dd45f078a0c54284856329e2141c5748429039e53440c890df14e20cb480c4251a8d20f1421c84352542170400c95470c72181c30285630eb214244d593ad083505be9ed825126f20944292816f060e10d41b591090eb60f042048439068614242ce82b109f612bc190855109f91676183846505b610e433685091f3e21020b7c2510a4a0dac16d8343062a0a7c9bc843502461194884843909f61024a7893bd0a1215449d488f12d1200044a580f101de03a43d78cb3033e25b42ce816f1446289450e8a0d1422287c39f86a3077e191c96d416fa79238240b783bf16e516762ce8257178525b650d8e09174d252e4db89bd0d1e26ea292c2510c560dac1a192a1060a487c9bc8023086a10e4315801505960a7c00c91090eb6102428483c1275a252c4b6852515162a3c3478a8c8a4b256450d8af10a4a2bd24b6c98712b226424a5c94b2752256450d807d2dca4b0a4acd6931af632a24a5cc7712b11ebe5548aa315f227aa292c07d2a990b2e4a584df15d109469ed843508720f043ad836b28d219b449986390b820a7c1ea945f04a21424a9e8a2924b21bd46b682cb060e459a190ca1b16ce2cc45b28b330641094629e843508720f043ad836b28d219b449986390b820a7ca2f86150ac6149409183070a12073ca7885070d76496480c842908ea09449be8a1b13462d9c59d8a8b16d207d43d74251886a442416d896d155a09445e14525886a10e41e0875b28d219b449986390b8216a4a2f910905b6197c18a91b90562142425786bb145222742928841140a5a4c64d8ca919263ec2502cd4114352106b688840926718144998c8493570f14a2f92a10b8200545698638933b4ee4194889c8807100c502497d89f625f44d18987135622cc4ce49938a7e264a6ccc963166d34c67398ff304c63e5a07ac0f506f134667f78cdc9a2b36bc6cc4cad995a3bfc1308e9699df10d4ab7825898d33fcc7cb8fbd1ce63c3c2d884a68fcb53c43f2814097872f0ca2190b9212a59248464bc3a05a4084b2490228b3b31a4677884306fe3c940778e88832b16740ca4111878a2f0a06ec4fb01b901560888054947300b431a46598cb228e267cc36719f1037e06f9384852f01a414b4c0f8c0a34525fdc755181d2fd610a908297db) (ReplayFast.packedGroup 6 0xaf621d8449154a1b7428c413b827a08041e0860d272902e605c81b927b502e614e82d30c220dac9f9830705b604f4011813b128e1354112819b08a208041e080e5128207ac04c9575243a138c218953f21860af405c96c90dbe3cb47988f250a923c8236fd3cf104647cc42886df1e7a4ff479a46df84ae1dc47bf40b985b6039413880b9208641ac83790290a9315249fe42bda1860af4138905b0172410c835906f20e640a4106867b021a0f742e6805f0ee220e441887f700261eeca7191df0bde0df413d9038857b5b2415e84bd1f06095c7984611827604f40a242d3827a008c09d82011d3904ee11283d7053a114410083c123f604ec08a811301ee55cc16983770c2214346b48b8a8c1b470c04b4451a7b604f4306802308a204ec4a382010aaa061c07d4451827a5974306829d060e0dac09e812304020f041a194f1028233ac8fd8393018a035c90e84fb08a2280458d8b4b15122cb459c81ef077e15a4ad044518c1a08041e0813d028247ec90e84fb01ae0a741b8836b0a7a142436f8b0f160a2c0c588883708a22c4a308c13d27f648341bb8c9f0289183604b875d2c062c2a1c8c87f07220a043069618884b5b9caba81bb128104f6308813d084a0f5c04b9603169104f63088425008e0a741a1836b06e204f45dd90cb14022c6c5968b4d15122d2c1df8151176e033c41b844f16a11846598842507ae011c0278017002a10e410083c12436291c2c685970dde2bfc1678b0a884b011c14e899d07ae005c1e0842504fa58f430885970e764f5c10084e522a5109690e88ed0a124874023899d07ae013c00b801507822a1496684250b1a165c57f82cf179d2bfe0168a8b0c692a160238201243523b690e84fb008e0a744ce956f07ae013402780310032005c00a8201078200b490d885b2606454c478890f2c9a16342cc85d70dde027c57f88ed06d64f6c542947f2de52a1601680e511560b3c2fb8a3f028523b648788f1005a03941bb88ed05ae0df494c8a85179622aa57fc047053a2674ab7804d11e20f5c027801901ca0dc41b78aff03e2430c0cd8d690172346408c9028933b011c100921b243a2cc41eb899d06e2025cb018bce933b26745988510933b2cc41eb829d00320f04016850b160e0dac9e5809724c22672583c4fb008e0a74026801504020d0c12483772d1204f459980fb018a2f4c50b8b7915362f5c5d083bf160d2cce1bb813d208a20dc0af4b31808e013c21a4aff86e2025a57cc36f01b104665b8811916012bd6acd82d895e334942354041808250d23f9c1c51ab6367cb3c8dd28fe334944cc458b8b661fc43f987ed248a162c45686170bbe1a5a574c0950dad2b5639d83292ea92ab6177955492c70a34527937e8db30f1c14180230b821824a64932b24ee4a849938305002e0064a6881cf155a00b4328801d15aa1d4c1b8836d27a2258c1e1934911021b645a1859907224bd431c806f03d615b44d484b1126e1f367ff8ccf0f9901be273806e95ab49dc556802d003a2b54573c62d179d2b565569277005a00744b243cf8ab22a6c5ee83cf177d2b4e011938906f12ab6950801726560c142e094d129864aac0eb937b1f452a3666089cd091a32e2387c06101c51b961de83b918b1081e77982071cc5092e196824a8c5f1d3c2ad862f0dc91b7e01689f9162e2c145818b1915022bfc58a8b0d0e8a1a8c36f817f02a21c3a545c02d268e432cb808a469323163452341bf83f606fc09d813d13212a16b8094c310cd29eeb3b907694b71c0466a492183f62482523c4250a1210a22cad7010b7e1654a61839a947f488433394e880df01bc0b1431f864e0c7c0f54a3dac0a2f2251dc4e31105268e08189a2941b4d8c5de873a940b50bc5e649ab834e3df24d1c3dd00b656d233fcc6314b6055c51d44eb89d6175c33f86ba933b4af4b108a6893232cf48e3498d9b42514c9114987a7ba0a6a388c74f0e2123b653b93d9085112962db84a48a6302c429888ec850302bc4768611050126167da90c7097e42fa4bed07d1699166e2cd922692db577cab08b9a92cb2f4c4afcbdb0d1e2f7246ad135097a44ba433c023182d116e058845a908332b482a45318a62117240dd0571ec245a47ef91548fa733ec4b247af852a4cfa18fc0af07160c7c13347138e6e13e2384c5b90de316b42d991a8859b47f4166441d8b66187c923921287970f2c20e46b5aada4aac2ac463f80724f8440d415f82be2f722cec5970b3e1aec954414397d22f8c5f38b7b02862e8a294c253217d14968cf8c9515a913f673e829b14e232d226cc5b9245912ce7a38deb1ea112962d685b3210d0b3616685a688b33a041818e988837175c21443ed8d4228fa1f1d0fb013e3df21e2c03f1c9d0ec63269312874318a431195b702210c860fb81f9130907c68568a7a83cf3eb4177909283c70ba41808fa882e7116429a416f83624bba00ec01d02de242c06c416f948e007600e822081eb487406c401d8cda008c00e80f5036218a4311874d06f60ddc1ea86b31a4a15d207ac0f5087233a465b93271dde007431486230e9a008c18a816f0cda079a0b7c0f51dde10e4993831519d210cc033801d0e9a2ba484286d9036233fc4af40f5803a18b431486230e9a0d0c01181b10cda03d49938ce906f233fc14f93f30de220dc9788a6925720c5415891311829)) (q (ReplayFast.packedGroup 6 0x1e148f9877109aa05147f38105095e457a0a2c3090289259e01f803b2292259c7f349718bee28fa4b3c30904551fce47b87f290eb022c07b80f910ea06c4acf82db028a0bd2498c7270e620f644974875952a08540ae80f901ee022404580e51262567c017809911ba21d4aff821501ca24c4acf802f01322374441855d12cd220e01680e516162f9c4798667110524c610e8d9f1be2356cb758dd291bb45a47b18e3520b121d643a8f61110738cc82b48758cce21d41508f5890eb38ec71a80bd206a1e3c451883a854323cc79388751e1906562fb848882bb4fd407c8089005a06546d3828d149e350c055888107b24ccc19883370e4e165cb0c815c832b022407c969f27ea2a5407b808b05424c9c3ed819525e21d3c52193472bfe240418b82f5057630e20cac2a10fb64c9c30a92630322065454893f5152a03e407b8089011600b4503863711ba49ac2b895ff2cd6142417a88830bf92376931853d0aa215744d295ff2cd60aec17a8d5c8fb700b4218840b0f971f6c21f42a195224fd454a80f901ee022c46e87cb086208f421f802d06d2498c07282a1126244e489d8461190228fa3e5c8dd152a498c0c88283152203e4044802d01ca27943e5926b08e624c41b447cba4c62a449fa8a9501f203dc044808b005a0a841168a990aba048c8e387cb178228645f3814b12f10a86931802d06d257fc51e8fff054204a44b849e59eaa435c59a912e92632fac5858bc117ce2fa41d6970691bb498c54882110112022c9788999268e14f472982a59f8a4a620caca91011203e4b4f93f501ee022c124824f1a020a742ec82a5196e1424498819525e21d3c4cc934711ba14f43748e52832b093c9fa8a9b0ad623740ca81eb16de1d9c94d93c7059e279254dd26b08e62792498c02d0fe25c02152c089049e092497693f504222a5407c80f7011610c42cc829d050600b411e857708161c9cb808931054a2a6c01791fb061a168c7aa90d7209244ec880923e953700b4b8080e5013253c418685a31eaa412489d91011c652a66284823c87fb4164793904d07fa413a3ebc7d72bca2a0a3ebc1272c51061e0c3844d8aaa4f6a20fc7d7005e423c2268baf083d2a56b948c011523022c0448aee950f1c0c1da43d38e6a1cbc394801500320f4a370d29b0155092e39787291ac6092a2b2c729065207c21f4c6792a110e7e370856507d10e76567839f158a0e74559439f873e0ea460f4a858ad205443518593019e0e0c4b94a81a50a3444a5f495792ae47d2500c60524c927ae182832523d5275e8f18570933b069c1b4498985f64f9a4c3cce925651ff63fe93cc92d316fc2318634929316fc9fc48ed81de51aa461c05b276d21feaa191ef113220ea43ac5b11c625622432c6af12691dee077924d0ef64eda430d27704b11f7626f86888c7f252431f47db88ce18da36cc0170db24ef2263c16b098e2b023c4c24919d25d92369c43101e90e9e16d86d314b9030604f87db0f124914a0780c1074e1a1a1d5c3ab075e0eb459043ab95060eac54343b5a8220dfc3ee880f07690f161f888a70789202e2da866719411fde8f7880a8e4b10bc392913c8e3707ec045808904591b7e3948d568da33e249c946c798965d6c12c435b87fe1c642c6835a8d531394ab2461199e6339c24689d68c1b114c9494567947607aa2a4c7130a211466a0a93690d0d031e3a980c68a2f0f540f545018d8e2dda271c1e10316261a254c3cb2479045e60e81168913199c65741c983920ffa224c449091112160c092be87cf1944b0843d3aec6479a1c2c02d01290da60c289ea857b19ec0819278830b2a0415e8aa3154206145548cf915321d741028385131207d427f807d06d24cbc3cf885f27a61a3c24d8aab154a154c2ba4385830a2aa455082bd154600b4553874519f22a6454085e506d224e4461886527a6126c552891d153906160c289892c262a6a0c2c18506860f4c54881f5057a2a8c55084ff150201f4997879f0ff206447218a94830b2a6c085c50f0da9031e36886710d521aac6fd407b86ce1d1435085010c8a031c0fa83bf02a6159cb3a925b1032207440a87a310c60754443817727a6029428b810b070a01dc03d818487a72a6c1f38989150201f42428a9906c607dc15e8aa302a612a44868177154e1e7c3d1885f10320f4c38d874709ba2aa4204850f086e10ccbba96d510a512a615e8aa309fe2a821f3c48515320af4551802d154e1d24540836307ce206445e8a9b2c26363c5544485890a0a7c55384a915520af428c8aa2895348742878a9a890b0a744c442bd89c62a9c2548aa91536584c4c482bd09121212271c4a9155234ec54d44a989c62a72244c509082612a458f848889c72a6c2848b7515561a3c55042bd857a2a6a0e6c6a10dba126c9e9886110c621d444481cd24fd0af65508a9d09c6156c15e868f1555138e15e89eb0e564f6c2b78a990a1233e455142bd8e6a2aa415e850f12d10af65538aa92c26262415e8485891a2a7a15ec44913d6193c5538aa309c62aa43a285191312035c54085e506d236a42048485057a2a7228cc7450a31138e327865b09c514666a68a808893104c2a442bd8a322aa42248aa508fa27ac55085491546126c67c93d3153221849ed88750a7a156c15e8aaa8a931cac39a85092b29146632d864f1536138eb09890b0555) (q (ReplayFast.packedGroup 6 0x173471a803d042a0ae45e542a1813e0f7402f897120ae00f4719903d056e2f2a13dd14f213e413433385ab0b9e095c6e696f084f3039413c821d214e409484490a50cce084c24990a1016600bc8fd93c51f56428c17584b71af909e607282791be2438c82b9163042609ec16d939514cd09ee6f88e33261a02643de802f23e64f1470c915c84f309dc6cf9053206a0ff410980b3005e47ec9e28f9509ae414213bc2572a0503360728f591ec216ac3338f371ab636d47ad94e924aa3d0410980b3005e47ec93b82a08023039454a815d002205147a58f571ec23d8c3338f3707b6173c10685af066a10bc33d8f591b6a3d6c10a8f4114d651bc9e080cc842b17dc42b925480232a540a280f901ee022404580e5042a09dc0018099014200443ef83f1105a1e3c05f827b0116022407b80f9152a0514109802f067e0c748fd819b061a09e47e292ab19d60a741e591bc84f34a5413c846d22660a741ce433f863a47ec188920e84f71f7c13d431da81637b213dc0e5106500460ae81450116022407b80f9152a08541098277013200bc9da809b013a00440078003000245248819147213a071420d91fb278a3f648a0867d04f6412ca7782eb2de217ac3928acb10021f1213dd10301f203dc0e293c5228219f48fd91470b9e16ac6f48213005a3294510920f17560df47e292ab25fe0b6c0a8831d28fa30241b485f30be21bf40f7924884ef00b4072833f083609dc05e87b30f0d09de0e2821300763f648fd8b4f17cd08560728215067e452488190d9228e20ec44c91ef282244ba10ac0e5013e438c86c90e50b5e20f20a2c15d152a03e407b80890116039410a8145085e21bc13d827711d6104c04c802f2b3e356c04f8dd28827104c20d833f1ec2199c7b1441ba292199c8a34413866a0cfc8a490d9228e42748a186f11076173c3618922867f1f7c9d143359ec23cdc7af8f5725d6173c26294f885a34e8ca77896684ef051454a827b085e057407c808901160b4413b90df24ce3e840c84277842a03dc07c81b12b3e00bc04c886f08da0cd421481df0b1a166405a950b04ee099c16d80e51106237213bc1b1071a09dc377875d03210b460458215011203dc07c8a950362567c017814510de09ec236842f02ba566c20983350c7613b416881b101f203dc01680e50d32269c2c882db2a161b5425a927d10350cd610a81eb1f8a0cd4acd841b067d0cd634c94290b321a0427a842884f70cd40a2821502ba03e407b8089011606c4acf802f04f63f1405a82d184ee320a13dc21501ee03e4acf802f10de00b413d82d1053a4a9c50386370a2a107c16c427b8c1202ac13d90df052213bc28a8d2508d6514c6d08440866b4c9c0a2886f042a057454a80f901ee022404580e511d61fccacf802f01620cd4991959f005a24c41cc82d1254e1456b808a0708832bd421442d1ab3e00b449795792b361a64168859120650cd60a2842f005a1a420a2c14502ba2a5407c80f70112022c072833510ea03dc07c88eb01ca1454853914f22d245542bc94e10ae2110482b451581ee03e447580e50a2a4544854915711ef538423b92528a2b03dc07c88eb01ca15e42b8851491d70854a0580b32a4514562d583fd007a5bc4a818515229521d610a8f611eb2356c7b18f370cce567c6da802f01663d6a2bcc21501f203dc07281b1045249dc245959f0b5200bc04c80b308da15e47b08f591ec63cdca9a8f5a8af300b407288750af2453c8a388eb22a921d68a4913b1fce069c13845798cce2f9a2b8c21511ee23ccacf802f013202cc18d857107fa415a2b8c03d017a1e143c791f3114615c4853914f29c245522b8c25724be428219ac145042a057454a80f901ee022404593270362567c0178099016615c4218833511e653bc01f85790e0f415c8269025209e16bc6ce457991e653bc01f80e510e90cd62b8843101f2051454a81b10116085404480f72b3e00bc055802d066a368431b8a03005a2d7c27d814b01f203dc5ac8a3b2d2a25e4b5c8b40866b15c40a2808b042a022407b80f90362567c01780b32c96022c10a808901ee03e4acf802f016610c423580ab0c1200b49a3856b0aa2142431986e1066a28341488c728ae31f6c21941458116022454a815d028a15e421880f90e0e119c2b84707828a022c0448a9502ba34bc2bcd327042a03e407b80e50fe6567c01787070af253bc07b80f9264e03943f9959f042a00bc3838099007e269482b85af2741269601f8875a73e23ea2bcc2152b3e00bc072896710ea0c642bc84d516de3f1405889a728da2b5a2bcc9670af2415c82690250b5e46922bcc57911f6562ca7a4967a28e412cb3790d890eb21d482b904d204a16bc1208d7319b921d62bc88fb2b16208c8448d7121b51c1e4798f271eb23d0479b8f5728ba23ec7ad8823016247cc8e887710482135418c8b6e8bd700f412b85ea86eb0bd45cc4309805a2c520a2c15d152a051487190a7229e45a489c820b07ba17442fb924b0e0616cc44c882f23e619e43b8915d09aa12ba0a2ca9501ca05147a089711ec5051654a887501ca03dc07c808b0612374c87290db21ae567c33384930e0e43748708375028a3eea1baca9521ae00b40728123034e1c6c1ba8aeb08c24362184ca9510ea039407b80f902ba022c04f897122a237cc85483dd00be567c4b380bd207a) (ReplayFast.packedGroup 6 0x1dda27ec2630eda1efc8f084d68947485400584a289eb4da492a44ef81de26ca10fc0ef043d13b63338bd8814f029c20744d78b62199c3e787aa896f11dc5e844b5a8ce197c4aa44b3805a13c413e829f01b1124e97d8620810f142c043449180b636dca00444381de55ea220d11d155a400220fc0ef2a71106e91383332b35104e0e08368881f47dc8f9805b08ee110c20743fd9cfa29c4b8284fc874f18ac6028dfa873b1d6c14f8ea086770834a2a4339a32e0cea168c2d122b612f48a242d1899612e48a042a7a22e1c0488942a5855e0644328829a84f700445e74279836220fa137c03f29bd065648084b101f243220aed19d0982400a08dc25b04c240aa05ad4e529dd022e1768eba811316fc21c40138b721a72008c011004603641e080f901ee02240458013016a33a4aff80b904f102d600880d9078203e44364013832a008c01680130b32281c3178da08027004c0ca93270022008c06c83c101f203dc044808b016a0a9408d8ce90d320c5208dc0b5002600b400880d9032a4c9c0ae83d7053a0f0407c80f70112022c08d83a704de514c999825104d2563a137d3470169046e011959f05ae045c7e29356816b065400880d9005a18dc05a829d2e024ccc009932702ba008c1e080f901ee02240459613243a4f6c2a883770a121194b238baf04a207ac1d38fc502360b5a05ac013002203640ca932700460f0407c80f70112022c67483152b3e1a640178fc5016a052e23293da802703e400880d90782065414e93bd01561c6c1b4815d01ee0224045814b064e004c00897a301b1052e07c80d907820a749de80ab029618249a88a6b04de4c9c07b802d062a44dc0e79619074e283c5b88637172a1cc40f7846b11d206045c78dbb0fd106560ae801101b20a741e080f901ee0224045807504f613ec21782d10f120894114920f060a1c6c2d482db19d20da40ca8509002506560728339054e06547f4916b221e42ac8738f6507ba017c0818bc6832b0e747878f6d1e86010c0ca439d805a039466e93a31046209404f87ed23c243a484590ed21a23ef472692350cce2e02153c001054d0ce60728339073a0ff47a98f491e3e3e34081837f292a22921fec1a71d5a3f0a1cec02d01ca0e7401f81a7034a067c1f88001104620b441387ed0f1e030405e8e3d1f823ee404d95150cce3824510439d87b60e747858f1d1e0e3c2433d85cf29a90e76021870309a20fbc2598829104e223c922869d0b060cfe333861886730bac19c8f4f1e223d147b88f7b020619ec2fb837f07ba4c0219cc1a720023ebc7df8ff71f921c0c2e783dd1c190bae4d5900285a302240458aef04f6057400880d907ae0f0407c80f70112022c016850927b60b441bb939505d60acc2a8964706720e9c2fe4339822e0c9c681895a866b2c5c18dcb010d262c3a175c46d05650b4600880d904f6142427d815d053a0f04044808b005a33a4168846d02862c2a168c0f701f2008c8344143a356050a15ac47509210ace42a8b8c84f703d40084279a0e257fa0adc15b204d08762368ba316f608c4585415d8da600420a2c4312439045e9b181168027008ca2786e11f8a1ccc675401181f2022c00880130862275a009c011264e051454a80132216415c8a3913905ca510a066c03d2825004e0089327028a057454a80f901ee022c0098f4b11e63c9c7ab827b2511004e0098011264e051454a80cd209a412c217803f20a64c9c825903f0a0219ec26291bf245503360668145152a00f412b821d27de440a10ec0cd04ae004c54a821d04f20bb49444279a28610bc89e421d819a0bb448140cd80260044993814502ba2a5485390252122427c217886f214a427433d82ed0d8613146ff401382ba2a5400893270026409410e8409028a03e407b80890116039401182790636428423b80cd2ede427213cd091204a429c79b8409005a0394844809f04f216fc15083392c96428423b8e35174a0acc4214279a04a422404f90a70b620b42009c40900224c9c0a2815d152a03e407b8089011600b40098d5b11e63c9c13c831b1eb6538441c91f30eea208c3be8283277a4d4405792ab0b2a23ec7ab4279952a051400893270026057447980f9005a09e213dcd5b05b60bac9ca8f0c84f33d047a58f5506fe09e2009c40900224c9c0a28a9501f203dc044808b0026442c81f825704f6376c072831b2cde433a13dc0e511ee441a009c40900224c9c0ae8a9501f203dc044808b04f606c418d87db08120c7401e805f04120f7419a88fb228e53bc89f80a129c220e43ba87c7056a004a19ac03d104620b48f987c729c2455412b94d2863b412c01f87068637182410980b314d64a54a37802f278211949e286308543181c4b4427b80224c9c54a80f901ee022404580e5004609ec81a8dd321c6435c17282571c6a2b4404c81a7005e47ec7dd427b80224c9c0ae8a9501ca09ec89c90490bc659ba13dc09f00224c9c0ae8a9501ca0dfc13d80cd29de00fc9d1857b20f509ee0a2815d01f200b413cc931072a2c12066c7db0023057454a8011086221bc066915124ee45948548f6322d20c6c82c85b10bd6552435e87bd23e61dc426a8402819b00444378431028a057454a80f901ee022404580cd04f2442c848910504ee49dc81f4279819a49dc10680e504f60f7413c809f0542429c81286670b56)))) (q (q (ReplayFast.packedGroup 6 0x50fa001c30b24ee039c38185b305b6000c34e88b5116220ac922861f0bea3c544a78ff880070c2c07387030b660fd40018f1519ba209c922861d0cce402a001c3f506161854073870324ee001c18580e70e0617d4000927705b6002446f8003007e3c721fac30b01ce1c0c93b85b3060a3c447e48ff923b608341ef85f5290a11dc41788a11fee171c3c694251cea5dac4c38fb30b9e4002003c53d099611c40e087170abe2bb2002cfc908323efa001c3db0cf6083438185b30bea52942c5882f1132227c2e485cb23ee223c34e8697097a1b042f085df0de2000c0028007088a316c1de83832c1657ca004c30b01ce1c0c2d983051f9a3f4c7e483f50bea1224262803900123f3c737976b1f95106638185b30bee1a1c44c8275a3de1fb433d827487eb202c7e440e786163fcc18585b324ee3fa4787803f07e2209c922882523c2039c03a8d811b060d0c2448667107615fc2f785f10be618742f38fbd0dfa1b0c35f88870f3e05d42598a2081cf0c2c7878e7301de0c2c78780e71f7a39cc1828fc71fe600cc33d83f51f5a10643c29412883347bcaa182832ade3fac1ee85cd1b950fd602c825d0ef5039e1858f0f1ce616cc07392771fd24a547f680a11c2d039e185837d01ce0b0e93b8fe8820f11849f540ed93c626542a089e681cf0c2c7878e7300660c147e3867b1b02360c16d83f501ce55147f940e7904620b43f6878f0586003c0838e3d02124d7407380ed266d050e34e92f9118d03ee7418ec51c3a3bb2068c0cf24ee0a741b58371040204ec06183d70782004421c84fb086a00b407d80d301a2291c3778419059e050a0c2cab1145604a461640cf979e0d0c14e8a1717a22de41df80cf243a4f6c9a3891d0aba061427d8bdd17a62f5c227869502a2576a1cfc01712a50b4e9788ad884d3495cbbc419586564e4a0c7c46d078248744a985090b3904ee0168b15161a190c2b489f9040248749ed8b0b161214f49bd891d0a12242c5878b1916262c4458b87410399030e06182691611030e169934705a6030c993818f01ee04ec13483d7053a080401683c1140e5c043019333022e2974b4e891d032a5b4461640c385a60f5c06184672621030e134820101f600b41cf970100d204ec49082d30186063cb448b8b17ba0ebc1b440c384d2080407d802d073e5c040348a0702760f5c14e83c1042e4cac2e0837106d64bbc35d921d09f613844ac8cd512fa318460980c319a50e7e9a382d384d22f3a09dc269179e08941eb818f0276157404b426987ae0804016801101f6034c1348225073e063c09d949d086a025c16985612e0210a21cfc2690402004407d80d3005a514c90e8a47293210d2134c2010022216c014802307ae0a7401683c10e36514c31b960908a24a6431a921d27b6142413487f10a7a263419481d314ba0e7c5cc46358782368493b932b0b8210d421c836b126618d238dc201002203ec069921d27b62a2cb324451802203ec069802d0c061144365850d190a454cb2791e888a3022421b91e919be32120c7c3d726220a7401683c107ae11446ac836b06e20804233871b031e5b9c9f9937b123a12c43bb8bb716991ddeb688bd2831f119c0148023053a08041e080fb10b6248402989472726063c3be8b088e37080438d445184021ddca4e84510e37004438d843501f6034c545445188a21ddc09e830706d6008c10083c10f0e5b9caba805512811e1e014829d04020f0442d9303272606fc1c9877dad124dec0af477787ae4c420e8c7e10ff20742322cb8d075e2faa09dc13b112d0e7e5c38b71172e2e545c88b93077619143a2839e8e7b0db43da450180b61402297ce3923ea005c00c852e8e67040c33d93de8e4b4a043fb83b286770f8419d44858a82121231dc7270c751c6e00884388acb1cd42b2406980d224ea020c3eb0081063e0c78b7e805300b4014470780a2266a201c40314151bc62d58b1c849b014457e42118422093200dc01b12591b6663a93ac8d2316d4657468180461cf233ec62b14a119761aa87a48ca716b47d3463b8e62329a318c1e10ca5115e01e8760878f02ac13e438b8ab64f6c014884a84d712e473d41fba52a18eca6840298c12080c014845701f500a600881fb07164d1c595921d2402530c9eb843f047a5b54394872b0aa223a4adf8cd901b21564014917120c609ac5259288871707ec34843458db24a82109c0d92d5d07ee0fd96af0cb907ee99380110cba55d4a68829d01b207ec1e380f92dce084c1a293470c61084e1098e29061e0e2c4a04345a98616fc503863724021974146829d052203541e381fb04060d1407d856b0aa2004406c81952b220bd418b8250868b18dca6185bf2402197414e80d503f65b6cb5788590406004406c85112b22508417a8317068a0d5c1e5913887570eac5a38b2907522a3a32ec6092bd209f4b5680112ae907ee97881fb0c1218dc2ae92968caf0044049463b802e5c4a318c31705ea30a224cc5bf05421262317c82319b9180e301865c854708041e080112a164c9cbbc957524ee163c15145fd886a10e4ab780710a1256a22f5c5bf290116560e08ffe8a2f06c497a828d1e0222040c880af0656145a2bdc34d12f114a629490728a73195c9338539012915e63ac8671246e15d22b8c32527d5128e2d784a28a2b371c90280cc8a03028401980ef081e) (q (ReplayFast.packedGroup 6 0xdc414e8c3317b62de413681d10fa1017e02f8003060a4c9c1a2927701ce007412383ef04e20b341b48d6d013e2ecc1bf8ec31d7e16b468c42cd9cba387472b42719d6a38747574247a4ee083c18583050006170402f9327068a4a8400a80e7003a00c4123837104e230cc96c4271841e0c2c18280030b82017c993834524ee4a8400a803101ce091c00e82db04e24b6496182090b9e0b340d38e5d1cae39541bf921325a22ab2166d2d71dae3af42688bcf0cf611942034247a5ae066c00e80010362185416d82af032219b433784111a4a0fdc166869f0bb6091c372855907e910460c881b10e5e35541528a7103c24b3435a8d331dae396c75e8bed1db10fde15792d90cde19b496b819b036218546fe8d25246e303c23296931d820fdc96182090b9e55b4203ced71d6652dc76d81090c021a2a1fbc0011ade057c69983f59dae396c75e805d1db10fbe76b8e1d1d790f16bac8b5484e30dac14f83f6821b24dc5e9410989b20fba02fc05f00ea039e15f823e80bf49dc0864005aea6263a001c30506160b6c02f837101b2000c2e0834501ce3fcc78e8fd31d023f040198005013e402c30082750f0a25bc80e8ea5200201446d140e780be000c1a285c106e203641b686bd06160c1416d820f0b5a039c7398d2b1cde393c736867b013e0dfc93b8e75007e042400e922b1a321314b4993a3034a067c6bb80e918ae3824522410985b60d0c0168411173a2ec45098bb902a25b044bc40e780be000c1a285c106160c140738f0f1e163c2433d837f24ee352c78786bd05b63c4406896971e36131464d8f191aee303c9439033003a0422073c05f00060d142e0837106da0014950801500a2039c086c01d155d039e0d8802d206624bc1278d5528a62bc4b8040058066000c00280030b82017c1b8836d0d7a0c2c182820f25420d140c880e71a02005c16d87c92e3a119490395f72ada3f1c7f496bb1fe1039e0d8860706e2036400e802d206647a48db892e800b118c9604003a4ee0c2c00183051faa19ec02f837101b23a0c1b686bd05b6400c00286cd1e3e064414190031d06407c7fa931901de0abca7e885b12423edc8d686b481a316b4073405fa4ee000c086830b1e3e407c2d6805f1d06400c0688271149e3edc2e7825d078a22a4411865f23a2556c15442718616043402f800320063a0c80f85ad1f86027c70b40d18616043402f800320063c7c80f85ad1d063fd41828fd519ba208c138831906f20f5490d80d084e31fb48e8938110e23edc4b18fc2821b017c9508051021a007413882bf87aa486c0614271a5420144086801d00be08feb578190821b017c185823f124208fc0cd830b00be4a840288345021a3a047278e751cda16b404f8d18821b0c2c9508051068a0c1411f819b04e235b4277810c84e33c3c7de8fe91fe6027c2d780ef04e108fe185805f0b824a840288345179e08fc15f836b07ea2abc2034411a5c25c04166440798663a021fad2a100a200c432f829f07ee2abc7408e6b1cea5b645cf43b39e1e3fcc20f8fac857f0abc425865f0ab239cc7878fe91fe609f6077948c847f00b481981cf125e064414996ac839f0f5490d80ce821b3c2c784837f02135d444e440e78e0a132c0a1405fa4ee001e18580030092001c950901f2ed6401c2e690030e123fd41828fd501b20f2467482db25da3edc02f80e71f863c7c1bf83db0cf6083466e809f104620b448d8d19274647cc3f687b9102204240d280e908220afc2ff85fb07661bfc57940e780060c2c0248007254233a49768fb720065dac8038709060a073c80694e123e618bc78f400780060c2c18282db264e406c7ea901f200619ec3618ced245600fc78f400599da5a5a001c5b3000a043401f80e70e06000c61a861c80070014086803f0b660fc416d830b01ce1c0c0038005021a070401f80030b660c141a18827018208fc33383eb0e0618546358e811952101ca9680ef092600242b6937b219626f211fc66705b60c2c0738703000e001408681c107d6000c30a8c972ed632a42038a55092507062d9869d25f2253a086c0050616039c381810d10163c72086c00306160b6c07383051e16001420c8f090166184c1f587030b66185464d84c509263c64086861d114220ac4538e4f2ed64f0413e410d8616199c78e40058616001493b8f10800b49dc22284fb000e000c18580e70e0616cc30a830505b63f248008667000a187405988991142228c44f87ed0f1a223c34b81c10a7a04347fb976b1cea00cc077840107ea54e471e81a50cba5452086c5b30cce187444f888f0d2e1afc360869d113208346c48d8507ba173441785f10be6222c42e84d3021a20320e0c47303821c5c11f8aec839f4a5453581cf25c91116185927720020c2c073870324ee3ff400382db0ca622c49229250880f199c7e043f581de00cc3bf878f0bf201fa004c51d039e4a52003c0030616039c38185b3060a0b6c2c1867b1e16187c450889f0f1a20ac44780070afa253c7e480510b8600247e786c31fa500269fc84071cde3f440d68400800f160c18585b301ce1c0c182867b1e16187c450878d0006001c7e480510b8613cc2038fd1098606b47e78401086239ba003c583061616cc0738703060a19ec78580070c3d000e18580e70e0616cc18292770006160c33d861f1e163f24003c8a1007e) (ReplayFast.packedGroup 6 0xc2c2af81c5020216b402e805f05b611b42598439086a3cec33384711932147c2b585fd1d9d02a603c810100ba036c001927707ea3b5c0548f648203017c080927722ed040602f830b24ee0baa03cd27700f103aea3d8aac80f301e40018f6522ea017c8bb80db1dae0fd402e80a9886a199c0779539215655bc1418e9b12c6439a03cc00301b60fd402f870900ba0c1416d820f01523d3c7bd8e5d1efa35947bc870329620af47ba84c91eee11b428f843509be199c03c84ad10d65014a9c8025004216642cf85911e76335c127847d0ad64e22054c00301b6017402f830506160b6c07580fb234e447c2368103087210d407780a908f503fe3f68aac815307140ae851f09be12ac256859f004a02a44a940eb8006036c1fa805f0e120c1418582db06861c0c0758e1f1dd6447415e84c9026503ce2fa80a124964da440b40eb80be1c2400180db07ea1c0c28c94ab038a01742368439086a11cc1f78ee71d6a4bec28f84df015311fc2b6964680bb13cc07f810107ee09c40c1866700ba0f14380855d22e5017607f805d15c23d9401680ef131d01e608186670e0600d42d680eb01e601e4097816500fa01dc05488911132378c91940a98cf6040c10687030b5a1fb45568e4d07760dfc1c081d50f621ffc0548617113e226c44791e10d2e1c749e640a98b0a17d43b9875e80f303ac33d8103041a199c38180350b5a1e4c3cb87950f361fb492291e1116a2ab430b869707760e0c1bf83810afe16142fa85f10d7e1b04919888d00f202a43af43f783061c0c1e2c27100ba036c02f830b08e6156c572892107890fbe38186672d8e1002138c183020203fc02e80db00be000c18284f31dae3afc38186670c3a22643f68aad06fa0dfcaab8270830713cc5e980ff00be060c8bb87050dee017434783ef15c60dc42ac43ef80be03fc16d800300ba0c1488f81030aba0fda0c1c1010b5a03fc02e80db00be000c18282db09e63bb488f8035057a4a8c2ad855d15c9040607f805f020213cc8d4410181fe036c08084f31dd5040600080ff00ba000c182830b05b60d0c08084c909e645d47bd8133a23a19ec3818e1b0b6610043c2878b0f1e1fb444788a30882393434b924b0c3a0e0c35187450d9217c4a5d4101800600d42d980ff00ba0c1416d8101057a1c0c2799174820313cc88e40ff80ba036c02f8003060a0b6c1a180430b721344909882d10521e744478821000203fc88a8ec3225a378426387030d3a15f40d986770cea1d143648663297503fe182800300ba484c416879d1042000426882db008604dc08080ff02664844414888f104647cc02f85b901b6060c7628de52246131c0b39127098a42646d69121280252b423c878310c64f4c26d86750d35060e1f780032426209c9228829111e13442dc82db0e061a742c1866703050fbe001805d242620b43ce882105b613440218829111e017c2dc8305222e199c0d982a70aba2b7202ec0db00be000c182830b05b60d0c279805d07dd1316aa2882d0efe208c8e885cf04ba0164a6b9381215e4f8c5b5808081bf09745cf405d8e1211b420c84c518da208c4168829104e1fb43ce888f248a136402e804309a2037c22284ef8cce1c0c0d9ce3714e501763848c6d1052223c41187ed07b601747b78f4d09a238ac556867b281207bc1be80130d7e1b0494a81b31b963d0a02ec0ef18da20a4447882310a2134431f816b09de111402e918728121af428884d509be4ff48c144ef81de20f226cc4d9296e396c7718ebd0d86068441d84d10cf638ac7268aad002605440bb87a126a913660d38e6709a2091a262d2d90e12229c411882d10521fb43ce878f111e13140d38f5109a7134406f44c5a22a462c7b694b909a219ec0818e4d155a49343518013119e4d5437e948888e31c0c33d869d08e222c2227c1031b850fbe22783051e9e113c7b2805f06160bac2278f65098a0b6c79d896307dd131606d8e5d00be0c2c1758f7b0967173c12e87030cce48cc44a8471a48a1872228c667041a1142227c05f0e12036c001830505b600ec0d38ed7221e45dc8ba80ef041a040c33d8667083e42ac227916b08a317344b190e707ba0852227d1092eb60c6423a8912888b445c0d38f52836705fc0d98d5f1eda1ea420ec5c927e110660d481ab07ea3d947b78e131e99104620881ab03523db2208cce32311101e33d930a87eb00ec1fa43f7a546388c8d343f5806a010c72e43ef88323d121e0cc9b034e3ce20fec1fd03790d163d388c52b4501768bb917b1ede381c88b8e0b00b90b362d985b922ed09b68c790ef150e3dc2134c1f328f1091e38185b31c2108a60e08583083907460d3803b020619ec1bf8d29026d037e2dc81030cf635aa06dc0db03a25dac06c83c107aa037c00880cf04d218c49ed40df81b6074406c83c107ae0f54bb584fb009208a42c78ce900ea017c1a18095011a13c49c6817b01be116c4f0884e81bf037c5d18bdf143226d41de8569019205440fa92fc83a303641eb81d127ae02520e8c14724ee10ca0a3c04900ce051c073c0110119036e02482290b1e49dc02f821701ce004406c83c1011a13c4030806307aa07ac06d8ce108bd036e06c83d50782085c02f804924ee08a42c780e700220234031806103d633fc278820f0552036c22f40e7812a33a45d08b0900ea0d0c0168bd901b2))) (q (ReplayFast.packedGroup 6 0x1eec04c96ec81b703cc85c40cb810a017c028870900f219ec0018013041a017418582db0686032c26784d119363de40518f7307be17d406d87b712221dd41be801312c6506caad8f3a81b717342e78f710fba3cea065c7030cf600d4081820d057a1ccc34e81430abe059445688b11aca35843f692451c9a2ab41c180cb1eea028c7b983df0bea18643dc866509d2172c2e7849c8197214433d820d07c2127c9fe85130a3a3dcc2fa86190f72199427485cf0ec9021616d800300f2004c0288109030645d404282db0006017403c801301f6014402f82cd0212060c33d8035089e45c4333841f215611440d5916b22e655bc0bf828309823a6c8b790e709be028c344408580a20b6c0018079002604240c19175010a017c02882cd00f219ec16d8003019604a434e88b5109a004c07d819d0211032e042805105b6000c06d805d00f2004c07d805f059a04240c181a922e600d418587331a160f048ba82cd01de199c9b58177083e439c21a90ab014655bc26f9010810b0b6c001807900260144084818322ea032c02882db000601e400980fb00be0b3408481830cf603bc3338085092e42ac42284510fda45ac0998e4c8197042402882db000601e400980fb0306032c4229175033b03bc33384968197014416d800300f2017c1668129060a0c2c0659409115e4784a5c800300f21fb4726831923e6042437c86fd05b6004c028805f059a060c33d820d06860674855910922d60f74a0085cd0f7217c43b2419d84ba3e02065c00300f21fb4556837d1c9a0c648fb91d100a20b6c06d801301f6017c16681090306059437c86fd033a06846fb867b006a040c10686a322ea032c8b591092a6242ac02c94d70506164ca5a916d26c21dec87340cba3e60f74a5685cd01961ee42f888e28307134402b410980a203ec009807900be000c16d9177112645dc26883db1c0e382c166867b006a040c90993e7260e208c0b381652cfa04243f6873f03062ab20d9c2831d3503ee02f80fb1edd06ae2d980350a7a133c38087170e662d8c683807d005a277a07dc05d2582000c0d584d101f506ae03c801300060b6c7b28057800216cc33d80350212484cb3e86fd0df2208c41688250f3a015a0bfc003002600d403c810301b60b6c985813706321e5488491e1215654c438e40fb80ba4b047b240a989a2010c1ed867b020607044a793e7260e1bf437c8823105207bc0ce87ed111e3934556940902a24d543518807101220143fd81d5111a0c8c04d85f10471004e02f80db00263b8c02e8003060a0c2c05492c101f502a60d38e668027017496080db015216cc03c8d3500060b6c1a18ed72426208c4168829104a1e744478012815301e402e80db00060b6c054867b0b661c0c08092c11cba069c01d83b5099e3ad477480a301e63b92080c04309a20422054c05d258202a201dc03b034e0af2054c05f0e121c0c06d830b2d260c14760800305b61a7445a882b24263b9ca558e5c8147147c28e4079860a017406d805f00060b6c03c87170152028c960911b221e133c3828cf6814716cc080912901464452080c4d1008616cc1f98829111e05fc153810082ff134402185b307e620a444784ee815344b488b8ec5225616b401a81ab0976448c96080a9223d01e6182805d00be01e40bf92c1223d05fe03c830500ba036c00192c1223a3afc887866702fe44640798f4e82ff4b04887800921a617dc30c88a10f1a49347a74177998a330407ec17920c10146028805d23e101e603c800309a2017465d4079800613442dc804300ba0b6c9098823105a20a4428879d111e03f403c41018cce06ca07ec1052d16127c3ec921080f3000c1829213104647cc1f580db086a10e4268805d00be01e48968ec52246040406f8689213209745ac40df895a00941fd407980060c141f580db087210d4268805f0086017403c91151d7a444433384df01be33cc84980711ae901e69098827248a20a444784d105b6091a02ec2db000601e42dc80fd00ba13446368829111e209c922824681471c0c2688c6d105221f40d5854e80bb0c141a182db0006036c02e80790b7203f40518ebd222a010c1f584350cce037c849956f12c60a0c8688e9b1e99028e6368829111e20b43ce8823104a0004009c4d10cf6004c37c94090e7e1fb472686a31c56054470e81ef155a05fc26983db00ae3b846cd81c502ee0e243cf841d1b95015e70e8e2b03de1fb4556817f1c9a19ec081820d09a2010c1ed88cf038a0e242fb87b900ae0d142e488e280af015c051875e838b1a8c1de81510206083402183db100e202440287fb117a075444694ff2b46032c2e486610be20a1432440fd80be01e42dc800318da20a444788230fda134402183eb07b6036c182830b05b603f470591171c0e3b8ca2681031c3a19ec556940903de0594009873f0832060e0bf93ed11a63484468850500ae075207ec05f00f216e40018c6d1052223c416879d10461fb406d830505b6134c8968ec5088a31b4414888f105a1e7441187ed09a647cc26880431c46131c90880fd224e448c054912b1706040626a84df28024482054c4d11c4603f438280d10152153203cd27700f2017cabf40a98a2619cc258407980f202a4080927722e9040600181a724ee3dea054c079015249dc080413386324422080c003034e036c72e83051e9e) (q (ReplayFast.packedGroup 6 0xda432581d1836e254c50c8b8d176a049c1d18006833306c467f809501b20f540e88376826f06c406c83d5010a13c404a8cff026e1b4414981eb065614245b7413783620254218801d01b20f5c1ea8085271a01240dd842f19fe04dc0cc85652a4e17742e286808333143c0d8837714ee4eb41654137836203641ea8085271a01241eb81bb09e202542188cff033207ac08b813715f207462868b6e826f06c400e83d70ce20ddc1978137059e1cea0ccc28f2c7d04de0d88a770c224eb4b68408583a2071406c83d503be078404a81bb12160ddc09b8735086200741eb84f127b633fc0cc8509068212bc0ee82d70b220214b688be083bb39049038cfb0ac504de14c8291026d07460d880d9012a06ec48583d507ae33fc2788431003a4f6c0cc867103c2045c9078b8d235614920ccc1b103c2154493a845f059e11b44f781990c16045c1ca41c5852a58020ddc1b1008e03641ea8023084a06c406c8047002206ec01d41c183624bda0d5c1b12681068e33f8cc11912317c2bd8a56834306c42b3419da9d6000c1ec418385be0bdc7e9417f86d2151c50241778362512c071939482bb1cbc4b541498d46055c0a4930482af07bcad74137ab4e590a099c127010504be15880f28203066c0808a6513ea28b2080c127025230e207dc3010e0608a2079c31500060c42042c0032629020e7f98083010a34c47cb80f31fea3c3c048c4d726be5bc2042c0fb000e3fa4048842d010a3faa07dc0071fd2012c0418f9701f6095c62e8fac81233c3c0418f97000e3fa407d80f31fea21e40488feb04ee3eb2042c0831f2e03cc7fa95031e1d020e161800781e63fd40038ff31e1e0214413924510763ef44b180f31fea3fcc7878085104e491441d8fbd105a1f1c0418e73000e3e5c9f7930d04c20a347eb93f3064a2972003cff31e1e03cc7fa86671f5a173c08080831ce60fac454825b1fae001c90741019f5a03cc7fa8f9702123fca041c1011f2e03cc7fa85b51e1e229c416878f249a3ef44b18fad1fe603cc7fa85b5114e20948f0882323a204047cb825d0b9e020c9c092911fae0c6435e800306ed0426333948a8203085c03a8d3127dd03ee07d8101002203cc7fa8ff31a62199c184410181f6004473980e501e63fd493b8fe90b6a229c416878f1e1e49347de89631f5a0164b0a825d1fe503fe2e1950a81f700b40798ff509da3fca079c0fb1ce64c9c7cb80f301fe4fbc7f440ff81f639cc080801101fe10c4233977512a903ce07d8e73020200449938f971fe6098412b8fd71f5a03cc032810380960232080c0fb1ce64c9c7cb8f0f007a3fcc2d8810104ae3eb40328093002e012c7808fe91f7a0fc4416878f2f0e0332080c1011e1e03ec73993271f2e3fcc07280292cde3ef2080c0fb012a39ca07fcff301f639cc9938f9701fe3f5c1308b0a81ff03ec7398bcf01e616fc39040fb9e1e01d47f9802301f63e5c2e080ff1fd216bc0778cdd104620b43f6877f2542034499580151fae1b5c16d82651c0648544618fad001a3fac88485db0632040430385a70ce60b241608fc68203176c7c58a4681ff03ec93b8f9681f73fcc131821700ea31a40778ff301f616fc13180ff1fda14047f581011f460e2ca6141018066197c23483b281ff00a423189a081f73fcc13185b1042e01d47f480ef11da48547d68c6900b611a47f540f381e603447cb40f39fd200740148fbd01ca23ec416878f019a3c3a075c1b1078d037e17882dd05e63e4a06dca37075a27b2068c0032655032e50d89e9025a27ea051c4610a5d026683d82b7207902162d78cdc810324647d54079aade50b202fc065298e0044969405d8ea64c62028c003045500ee06c83d52719004e907800380f219ec0428003002600d4081820d00ba017c16d80510e1200ec04c81a7019646a405181d1026e43ec3c991f30102463c1ee805b0b9a52b4a3987b908ea10f431091948103000c04281a7002600d416d8079020604dc3ca8587080e0c6402f9109218203bc02c825d0101028e02f803b05b6000c02e8079002602140288709019646a422791a30132069c01a8103041a0c2c951815d014603448c780db09be46541ef868901de430405d80592699034616d87090132032c951815d014613048d4844f1c4a38840d38035020608341ee805b09221dbc3b1876b0fea20c43cc8e4d155a52b4097892902ae0e0423c8167295d028e1f180a101464652065c099034e040c2689306813319ec01a81031f1a3df426880d1260e0fcc08081a310461bfc46980fe8077017c028870900f219ec042801300ba000c18582db0e06026401d81011eee113c7bd403b8e06069c01d83b501e6383c26490b7201e464405190f481330214381805f00a21c2403c805d00060c2c16d80990196069c01d83b501e6383c97492dd21f2028c8c940cb8e0619ec0808f7a81330214381805f00a21c2403c867b0026017400182db019602640808f450bee09d444c833e81331c0c01a8103034e52ac01d83b51c1e133c87990f7013203cc87840998cf6083428f80db04da026426a84ad095600942cf845c813317341ee849128020264418904708b9036e26f80de8197017c028870901960b6c00180850e0601e40d380eb06fa383c33d8013006a040c106805d060a00244b1941b0506036c02c85cf04ba54ac48291d703ba) (ReplayFast.packedGroup 6 0x258ca098fba885b3e5413e8fe7010239c47c88fe484fb09f43338fe484fb3c3413e8fe48617027c2de8e1684fb0fac13e808106163f9a13ec27d1ce10c2e7ec86670b5e3c3466e8827248a49047eb41ad8092347404641039fce040c73880cd1e19040e7f3804b002210b47ed8c5d1e1a03347388fab04ee03fe07f8f94819b13f493b8f9481034c9c04080cd264e3e5408180b5092d040e993848f1fc102060408490819b040c7dd80cd1e19040e01484f11e0103369938e3b00ca3e547f285b1093a3f8c0d687851046033418580e502063f620d6cfe3013e47dc24f8fd918e206b47eb449f88c621bc7ee8db91fb512769938f952daa125e7ec82f5288512462488fd9264e4fbc7ca4491ad3a4c9c7ca8fe50b621244aa48f0c892310b47ed843100224c9c7ca8fe50b621efc8f084b4891f0bd418b84fb1fca1b54a03447f807e00e40228e508883110417c8a4888833a2c17d8e68887b10f422089f288fb118c2df82a114020a1223dc0ef0b6e55243b487c500163c4a19cd2270852175c19c447980462212238c1532b890d9600a801f06ca25721edc45107b5117e21586d688a7004436b43db8ea635e467081911c8e437c20a8b3721361b5439786af0bd610bc1ed4451805a35e400e81911c8e437c20a909b0bd5113ea6d9490888b424412b910a888304a40968a2a887b04a40958ab0884b1744b65438180c2018c1c040cb8fae032a211c023211d0c2e2dc96c4815313941854001800202a20e6c0010399107e00093a4883b00044b9441980022222207c0010f05101e00087b083ab00040ea43fba82e5bd43f7971508dd0c861d1837881bb03745ff90b70996405a0c7c02d031e0aec6128c4d0642365216ed1cd05b9010605a804087ef064432c837287b70b2412c4383864a55f21aec11714b909e613c92b884df08341c192bd09c214840cc41ad835a09ba1a8c03f249d0cde19b832f04b10cf649b81b6863b1d54b0142a78c4e24d2135c1bf03f9094676493ef1d1508ce050840e80830104042421d856e108a0ddc2c3086d06de5be8bd301aa0044b5641b18a124f5a0adc71502b5065e7ed85011fb9063e9bb82ed1bbd056eae78974824b49c41358e7e823723bc1ac404184f600c404a842f0236010441191f3024a429c8a794b329c211d48aa84f10f910106018932700820fac8618cdc824b4c9c08d8095085e13c409294bd288504968189077296611d43e48a7a823702540ad82a90cbe4c9c0188041007e16bc1f88825108e478421783eb09e2046c0928475091d046e08d85cd0bce1af4564415b812a4c9c0188041007e16bc1f8882323ee10bc1f593c109e21f24092811b04c2096c81684771b8e298c810835106c60d74a688c6719220cf461b41258f920c7412b909f214211dc5ef40b58862509a020c04111e50216a7780b50a510106020825304c23cfa020cf3304b63c82018c041012a10c400e842f09e20364042836b06e2000c16d81bb07ae0f54018812505524f045ea4125a63219c44f0863d043a28645f48ba3136a2dec3fe88be8063343c2788cff024a489498c86710c961c3c9f9845f032e0a9c1678369006213540db83f12886208c0ad91f30ee234dc79681a71f35049604a84f105524f040c7404181b20044016808506e2000c0dd8c3304660da412880d903760214020823306d200b4008837118660a74067957501ae4e1c1b593f301ca000c16d81250a7606dca4987c50f1a06c2119c18701b1049606c808500820a741b593f300060b6c0dd853b036e2864094937280830364042829d0022033caba83d701ae4e1c1b593f3005a03941b8800305b606ec1fd8c33123a580c1b481b7008209449b985bd28c21f143c681b10cd604944c241b1836203347e0412587b604a425f812514223e0c87e8233207909467998f2320cd02161fb80d9010a0a7400880cf2aea0f5c06b938700f2483c0dd83fb123a580c9a395f106d2020c128811f1aee29748b04251ada2466c12843fb90de592c23093da87ef09ec04241b19e0e3c1412b8f1c810b03641eb8095085e10c400e80852782489415441958362065201dc1b100750fd60d8869887df06c4aff43e383621b821efc1b10af10f1e0d88956872306c41c840ab836202aa1e2c1b10c190f060d886a8877706c454041bf836206fa1dac1b115a90c7e0d8831e822f06c408b43b3836228321d1c1b10f5d0e560d887e4871706c4862438983622a4a1c1c1b11b9d0e060d88f9c86ff06c480c434583623b3a1a0c1b1238d0cfe0d886d8864706c42294315836218ea188c1b117890c2e0d88a28861306c49d642678362099a182c1b1144d0bce0d8923085d706c495442dd836252fa16bc1b112010b3e0d88b6e859b06c4a0e42cb83624e5a164c1b126890b0e0d89286858306c49c942bd836248da15bc1b11ba90a9e0d8938c853306c43774285836237f213ac1b1190909c60d88d2684db06c4534424f8362349211cc1b10ecd08a60d89394841f06c4b23420d83625d3a0f5c1b12e3507760d8936283a306c492b41bd836247ea0ccc1b10e7504de0d881ea810b06c404a8431003a13c40dd80d907aa02140de938d009204dc39881c503320a4432a839903a20da20ccc1b1026e071439880d907aa02149c6804924ae06ec0de84f1012a10c400e80e303d6066419383970552))))) (q (q (q (ReplayFast.packedGroup 6 0x182170c6510c9a193c5c2964085b30404041422d802e007c526822c859f004490d4279ad4619c20e7c6af12b90636028843880af0bbc02b41878e8e1d145e440cf80c6000c90781ce811f25b4ab54063819e035c10081cf2dce018c0c68af9011e48749ed818715be00c4179809706d257c41678b01010654749bd9198831b073c0168c3300ea00b41a1921d030e13ec018836913f22c5c58a81ef0e8a47fc581836b0635018e0e780cf2c9614e4a1c8adf00c60dac90e80310669018e0e780cf24ce0ddc6438063243902ae440828d0322017c802832b065a0c941eb83d501560e4467540f5824614f40d4841281274c9c2f182e101e90186030818d0b86024a0c6d50b0126018636980608127018421880110096024c18b966b04f254ea049c061002210c4a6c923d0daa0dd2030c095005a018402587ef0b225c44279809300961c6403089a881275b9c04195f1062e03cc0478ce901b20b64afc8c3319f64614031c03127510186ac8804b0e3221bc049801f00c601841a0809527ca06341fd8e3f0e5649d2170c0310bc50aae041910105ee0b8482040e781ce024a13ec049258a019432b4121812e04841e240c381865ae2076c347032e0aac13e937901da025a1a4c66f0cda3c045a1827e81db007402785eb1a7e0d240c882bf149e03b21a4c507053e0f541ca4347832e007421580888557065ca4c801c832f00440cb823e849f38d447090ec8153156c12781b101525ae485d424f868e093c0d8840b005a0aac27b4347836202a4b5c9669190e0d1a0d8c0110e1a06c410183490b1a16fc8a9843486931c340d896130ab6004405496b91472165c1888435293a4b0418b88488623080c8a94143812e0204081c43d299902a62ad8bcf02061b540548453071d040e5e785090206143c1a441038152040c1c78bce820702a4978945301ca00a4b5c8511002215b442d9153253210d4a4e92c105ea0c5c54b855681534bc40818ae70c4618a4011870b050a1cdc35994fb0c5a050c1ad80a9062e0c3ca4e908502264f0c21a40a98046188c314870b050a1acc33694fb0e1a4c9c36b94cf24ee0c44054843486b7025c0408369034e44d418ac4c117c1050e57386230c52008c38582850e6e1acc33694fb0c5a1c3410684eb078e37bc21a84330bb24c9c0208b0a8207188c31480230e160a1439b866d0e1a1bdc1ad8f61062a050c7ae826f0205050e16d85ad0cf20d747938e2f264e3d5c72c84bd02850d7616d821719560c5ca4e8f56862b4bc418a435b81122b9a1a4d40324c620dc5fd855b00461d2c36a966910ca53ec27d832319765a540d14315abe2025c04042ab90ca18da045c08b1d150a6655e80970105095e0898307277d086e47a853482b30c940ac418f99f230ea0aac2db06ba0bd2007c42b0532063c007853b02aa312ca018ef71f0a432c12b400f88564cc421596f50532063c1558315236a003c9c58ef6801f086c8408263043642042dd8f85007a405426781a9060641d490487c5001e1e3407780ba862b10ac0aa42ab8532063c215815523650a6621584df06b5095e07789cc831f10ac10d83ff0e320554b7a853b237216342d48015084e137c14c818f04ad0a667988e9320fe03bc3338cc1005a273212bc2570532024472f42998cce024478b97a90f821efc92291e10bd215fc30c8f6884af3e0c23d8ef4831f063c131866704ae39ec1818ea708d2242475b418f9f06404c77a80ef0606095471990c7013e11a487e411185b63742044c39b0046022499382ab25161d6433681ff040a036418a8433031e019c96a8cb70bb60eec0888298831f0aac9458205031e064218ac2ab01125b54bba429985ea0c5c2548b98831f0aacbba80892daa0aac94581d70cda1d641cd808909e2076c14d94d126ca081406c80230daa33fc0ff81d92eea4c9c2198eef07ce063c6fd831705ea32741a4418f8c1214f43ac858d07620a6453f86db12560c5445c83170796063a1f3cd531bdd0aae1cd895481130e6c044843708724874155977525161d64336846703b60af40c885d70cda022401186d707ce365c15280711aa90f9e088909b06f10aae90e839b05560fb41f3815b2d690fb61cd921d05560e6c15090df004608843aa903b19b61b3c14c860921990e6e016801108161f2c21c42bf803a0644233971f2eea4d4c1bc842b03b2245c33e40ed84fa4de400e846727b6008c2df82bf0b324d4c0eb866f0cda07741cd817f08c614cc10681db2eea1424b8f805101b218541a1829b06421b6c1f6906501da43ac25c854287db100c4cb8b0f06d215147b542bf803a119c13e866d2eea10ac312866f27b65c7c2df80230b4e0afc39783a706f2351c1929268857f5c7c9ed8ad281db278c0768545132509f600e827788ce5bf20cbc011057d040e25780f281ff0fb452086a714f1033692a891f2a850206786827d1fb2033473880ff1fca033473880811fce09f47ec804b10de3f6c13b8fab00ca040c04940cd9fca09f47ec8197019a3f9a0cbc42d04fa3f6407780330b7e49dc0cb8f951fba4a7ca51860700463f6c7d591090bb61acc23e442d84fa3f6432f86671fce065c1508fdc832f09f47ec92771f2a098c2d880ef00ea10ec25381971f7600a422f899e84fb3c347f285af04fa3f9c0408e71114e20b43c7842d0faa03bc251825d1f56) (ReplayFast.packedGroup 6 0x7428796fd08ce0a82190c1990586092c14f8320867f0cfc295950e870b481c68483928427064c0dbc0cf0426064206ec0dd036d0e068328b0882670ebc09943758d4a174426e436d8a1650f21b2d0df0321077652e866f0cda0774a50435f869619c208bc3d5022d0d6e4858b0b2b9e0c46591906d169905460a8841e85330604126426d83ee3724a3c4269a81a100200ec1930039094e2a8856e836305fca8383ca832f235422541938022064c21a802d032e5c04008835b0621064e0d88467032506c60168637032f065c0d8899883274f6c158418787324cf443341579962098412f8e648227044c9df412f97ce2f640978c09030e301c6ee890b2e3e0da451e8bc90aa2055c6014187825e061c604412f97b228840978bfd1a8a573c6038bc919f22fda0abc743144207bc1e8881d10262064431812f17fa094c5fb412f944204bc5f383652e1104be1b481571812064c5e48a3d250620743d6812f17560d345fb96331166301c27d854506d204a46bf8c0317ce1544a1e412f84d2301c0ab8c0906d2064c5e49283102a200c40e87ad147a2fdc0978d39053109a60ab8c0906d2064c5e4963317ed064e1b481571812064c5cb83af0531064e931815718120dc460381878d1e2fda0abc26d172e055c0c38d511791061e1e48adf055d055e5fb8c0706d204a4281818717560d540ab87a3103209a41ba41878e9e301c1b6826d172e0da40f7819303a62f240c396c307020f442a0881918061e8c1af4381ac8a0f920c9c6e92b7a56ecac38199032659fa1afcc070a060da4094874f06da09b45cb86e70332321c1af89b882af0d540ab436d86d21ae43568bab180e05441aa836d179209a440c87a31a1a2fda136c2db053209b41bacbc906db573c5f343658a122f62097c369181215145e481f31772363434a8387024604bc5cb435f9b822c521aec433008210d21abca07257618da1a4c9cf19a212346634305860a0e72167d6b90277080406782cf0275094e242871f04a50cf6149956e85eb0b1c04182e91fa50b1e177830122290aee1b282c684db0ea41b4425389fe11c210ac64f084508362db925482bb1c9c0ae419583be0652105c6090a2d0236397808c840f0bac29841f186da03620e6c20b042907063a887d2837f141c1ca41738a7e0732063c5af091102a60258206811b1ca41e04085837e557a032c38903810106054826d00820044023808d07024e6495c404186ea4c9c06c8041062e0bd4580404184da4c9c1ba80a90cde19b400880230862430c21780d909e233fc032804104a60214312862b018e010c26883f306be208c3f6817304fe0d241be83170d662ab40f8820c82e74c9c054837501b210c404284d104da19b402080c706be004467f84f1085e0644723866f00460a940f0958315ae119419f971d11f21bac0b940658152004467f826d06ea4c9c337866d0862036403a806505ba0aec1af835b067a485c83c831718710cf6337884b24ea3ffc17a8cf4857719bc33682bb06b60c22136c0a900220dd4157420d888a40fa0d0c66f0cda0834258835d061102a61c2837503220a0c15780f901ee55d41cd8065298a017cb4f804b0152266431b8a07067a36b441a81c70a460682054c375055e0e6ca62804b00ca5a7c02f96e703220a0c06c9327015215ac31b97010aa24acc0db826d062e480c1ab439b86ea0abc07b80f90052064414180d9125e1cacb3485752daa02a41c78637140e14442a8959b036e59c41e64375a4c60dd4218836c85770aec654826113ed05ce29b81730e5e0e9a1c8c6250c56154437a938884a70204129826104b63e3a129cfa504a63ed21abc2bb195227dc17c8356871f0e0494e437581b20db4008801c86db033c04a435d8a42138414242f187ea03ca16cc49b202a199c80942b1802208fa13ad75d1645093694183ad26ea23220e4c369012e0b620ddc50f0111044605a8c8c8217013c1f740c382162f3a05ad331016a042c0618023266202d408885bf23ea012c00c8015293234ec028866f0cda06ec72181f106e906ee33685bf07b6072431c945f0c0a10a40dd41c9832216fc311909b158e003c1fb41118b7e47d400c94991a760144337866d06e203cc166836d08a2064412681110b2e517c85e9348822316fc8fa8015078610a40e440b5818600b42df82750562072405a8111266209d493b835c822309d493b949902220c5c39641118b7e47d400c92770186008c17886e90dc6044418b8b8c8563003c43c86d684eb4cc413a800f011109d62df81c924ee030c337866d0b7e52648fa801504ea355415e93db239509d6a4c927701864cc433785bf0a120ac431c946928be09d435d8ef901e60dd652e8b8c8563030c01693310b7e47d400b83751a7e19bc00c866d0a120c2400a9499016a49dc01183a125e20de41bb816306d20f2414f83d505b60b344c193bd2c7e03cc126813705620df40bd838f13422d5c5b08a03165e032420e438f8dee23c4b44890f0e4a1c1a1bac6070bd61f2422e85532ec10d767558b6116b214245018b5b19f2498c5a0435b8a120222178c66f0cda16fc3118dc503550a861c793308187008c31b8da10542126406181912d5e0044a1342a185520a8486f8bd4800f0bdc1788006868f1aac4fe43358986296a196c47f265a3a3c0198f2a8637033c06c42f38796)) (q (ReplayFast.packedGroup 6 0x62e016862b027a062c00e825906ba10bca858eef062d062e09e835d0cde19b4315801d0bb64424199830f29e603ca09ec4670326068c9cc8193034604f40c981a3003a49dc05a83f92cd6062a0d1c1a302b602d20d1c2770c6d062e05a801d16a6023a029c053003a0c4c0c4c0b5003a498c3ac927507960bcc8028b0881ab00b400e8ae880a7007418980d51716064c029413d8c5a02d206fc2ab01be020417e82e7207d035e00e8d9881ab00748df40b9a176073c98f40a5817232e46448a1903ee00b4660931d102a1f8406b80d518224ad4117828903ca031440c88bd0ff6218c40e83b912a2039409e8cbd02a607540528189165613ec5f08d2318521cf462f81a3069a19049d5933b16da00d44d14189991200b466087491432330cac093672e6504f66448adf19862f8409e89990e4504f650c853d07ca0b4c39140d7805a3304b5680d901ae32f456f95812379035eb568075191228640fb802d19824c7440c87a31832330c59584fb1b564cba05cc2031912286406b8487219621a405c872b00ea0714acd857718be13ec32040b981b2432a046c103010501be1e5818b0b4501ae5f08a1902520da2031c351114e3962013c65108aa0b7200dd53f03fe009c3ae801b037a498c9ed8dd726365ab400e81b906820adc03784e7065635d41548cf117a9006e0f281e1004e07fc3ae819d2a7e498c035806301725464b09915304d604f48cb83770bae006a035c0271bae01ac15480e117a901ae931801d0eba01ac04697712a6619c2046c5091ae9009ea9f81910506009c046842b1a26062406a896105260abc1bd8258831307fc0c48137056e088411c808d085655e40c892f12a7e086c158855d0ad615541578d8b066e007415e819904b249b4234901106620e12046c1ff03120adc11095792a7e087404682cb0b1a432c157937907bd08860c481910506009c0ff953f0a12142c273813712c20dec124418983220a0c01381ff031206e40c5821b04de142c1108e8706f20c1c93d824514ed08860c4818b03fe06e410d822104dd086e158821a84df06441fe9295069609fc2cb96f8844307fca9f850909ce0884124c19101aa038415793790d8d088609b834110b6086e9a982ae842b11845f042138b6e088a105c3d707aa0e2c147836b063d07ee19283d507ae1a120efc75b06bd03ee26880fa80030bbc00041dd8f0241620ebc2f705be3f520abc15716890686023850701cd061e03e8b0a830b146c580416f82de0c0417f8e6882df020c1818e8c82b3058c09b41278c2636ca092c01f002e039a090ce691c9e39e42068e82823b000c1bd410d86d60bc2068c0d10eae49d45f040d19aa203444858adc81a3286c0688127121630b2068c09701a2286c041810d15ee466c626410d972204cc1b440d1ab9e2f82054c0d704060fbc02390ca810f597c1b440538112143c110401d803a014c10988e5010d00760298213055e4f6c029810d0eaa18dc08e86cb02de16fc66d8213003a0254068835708ca15741578371012e0aa486f80a8823b014c1098954821b014c10982af04260074029863727b6119415490df13a6332c3478bd2815302a41a44087803a2f3a029c01d179e0074316937901a2021c02980d90ab20472029c01d17a61d64029921d040a19b4020829f0aa2119c06893790c4a007408693bd25ea53c416b80a8821b1d643168053243a19b4020855108ce03449bc801d021a0d14054809706e2257a086d21d0082021c06893790c5618b400e810d03be061c0af811dad122c22086c7590c56014c90e866d010e03449bc8625003a008c086809704de0dc42a4410d8cda4874020855108ce4de43168759004602a46fa8d77023e06844ff839101e604740904087803a2f4c9bc8053010e0a7c08682050c4a0654075921d0082119c00e855101a218b41828d7701510436283809703a60922043c20b010d03b65df8bdd1df62f5a054c8d71611021e316937900a615443ac801d010e14f41a18615142a37ec6b186db079d021e00e8bd3142e0da45df8bdd18f60932029d35303b607649ed862b0c4a18b43ac801d0426008c3368053054a07ec05486b3113a021a054c0a900a619b49ed8191003a4d4c0ed8213054a07ec141875901b25dd406893790c561894316802306f20dcc35e934906da0f0c16d86f30646171c3e68b251b4a36f468a40a9803a4d4c0ed821327b6014c15281fb0cda07643ac97750c561894316802308c61fbc7249321002a021c1bc8dd9068e0f0a043c6b307664fda029d7750eb219b4190820b27b6036406893790c5a0074109808700a625142d0846b02fe2f4c05486830a564af2054c381155e364a029c0872eea1d64336832126a6075c312801d0152014c0769761067e0432076d1091b5a0562029c0d127b603640438053003a03b4bad8071042903b6109801d0eb2021c336977506421cbc0548271126e364431693db0b2a06449a981d909f603449bc862b0c4a008c1a180ed0e2619fc52c8907191502a62358087aeea1d64336832127b606449a981d901b203449bc862b0c5a007410984630a961fbc6b7801901da0de40438309043604946c88ccf01510496557812481db18b433e86ed02fe5aa40ee818501050076109801d0112143c02882a1070e056c23380ed27b6472c15f4387816a0072150c2130112) (q (ReplayFast.packedGroup 6 0x43b403a9067007202d48c585b700c23b840728e01200a5a2412a8469051a45e402d809301060264719930d0b12026c04e87c502ca059c203878d0fce02fc143812916f9026616d852503f64ca2049d0670072018402a403380ea419c01c80b5231616dc0308ee10066039404f958b0bee2f2c74d8e33200a5a241be828305b655bc7cc9179222a0f7402d809880eb49dc01cc09300723b84008831b2272498c6d54039812600e40c98bce807345d401c8075012603948c5924f105a1e3c05c906728b642d40a69005288a0294876814fa49a3db2052c469051a10d406783730ae202920a6d3ef20cd02e6049917514323db401c924f105a1e3c2da807501ca380492690ed12c642d4abd89f12272000c11291d5044e4dfc04180170b1e0a74148800102d609fc05c837a812745d4072814d216a053c0498ee100720164a35906702ee462c9279615122a208c41689f10fda1e3c89c80031eda493487680b3252a29ac1a5822506fa0a74041837b155a05ac05cd115230a0e341614093829a45d40728f6d017200a4993809321da59e483340b980220c6c0a680b90bc604f205cc011231645d47b6803f063644e40a690b50092051c0929179249e208c8f994b308ea0a8c05c414f829e419c0be8ee1264e11b20bec14d22ea11b40bbd0b500ea039400e913913e216e4abd414f829a42d48ba80e5029e51ac770414fa2ea16f410b814d01ca004418d8f6d08da178cac5802921d90536072814d22fa053c0bb817d1dc209f40928f6d08da419c780851521d905f60a6917d029e05dc8ba88ff231600a48768dc723ee208c2dc88a682ef11d423b975b22f1053e0a6819311fe462a0a6c14d0022053c770414da2ea00b40118f6d029a462c00e80290c0e119489c90ed231205dc770830b20ce170431996b9054e4c7a0bbc01d22724c9c02f90670106001c266414da2ea0534770805f04fa020c0aed58320cd053e8ba803900ea064c21a918b249e20b43c78f6d249a11a4876414d80ea05348ba8ee10072493c416878f104647448f980e522f2016cb0a814f1dc242d4b4489f129c244e48be8003019e0dcc7b68319249a1094876828314d5053e77091750072493c416878f0c2a3db4236924d119643b20a6d75b22ea3b8401c924f104a211c07282b482833db493b80b5803a018480290671dc244e400280b508c645f405081a301de00a417c824e827b3db4833918b027a018423d8ee0827b419c9f79174821f001401481a322ea4a2417c913880d30c9444040559dc25a248c580551dc200dc8c59175249e20b43c79445012e066c2008f6c80ab0154ab78469050643b474d8f6c80ab013c77080372d1240148bc810f027a1c648fa84370b1a015403680690ada04da09ed18b08c23db410f917c821f0184802801d231641940879185086e1c5c19a410f80c24194770917900b600dc802801d23160d0cb44804f024613ec12b8717222a1c04176813d0a0e51d40a08d552302043c25c84f915ee385453a8d1b115a22dc0a9833b0f8e05f498681ae827b00dc00e918b03363db4134821281fb1d4c04440f1800a4a32076c00514a5035e3ac9263011103563ac80c9800a4892044c02d000a362a038c00501f901be57d88b909e20aea032c00510a5006e0ca8281026d00160c5800501ae006c05a843480a729340bb400581aa01bc5e784fb003a0104358806524c618b45ee862d003606449e0935303da007412c846b11961564117802d00a62b6c47e8acd131e27cc544800501921d0c1b18ffb26863b2475893170b5e05340a78c7e80a72efc9a981ed003a014c58488410a8a2f4a029c01b03224f0400e825908d6232c337866d0c5a1564312862b0046197c30a94cf2542005400b81ab038e1b6c9a780830352014a032c01d00de010412c80ed03220a4c337866d179e18b435885590a7a00b430a856d0aa22f4c0328b09011201c40ab94cf259103b600e926280a7014c7b34089931e272c4ea89d103e63bea038c55901e203b2037cbcf0c56152c93b862d003a0c5c0c44053a40e55b47b68f551cb63d941328039235d009e2cd85108037006c01380d702ba517c044801d085e10ac0298258804f007400d975b031609642df854b004e218418b40278112006c00e80412656009c215825902ba035ca2f805380e2291a013c01b02ba0074bad842104b25c44a0b801500324e44029401b811201040bf864f02ba0224016801d0cde04f42ed80711b5a39f48a691091ade14b4234802709ca106c2f5862b0b82081c037801b0362401498f819680df39f42ed801d0cde442420d85c10c5635bc0ae8071229a11a429684952d5201bc585413d8cde007412c80b508c604f20bfc01d011210ac12c84150c9e14b41b2806901ae057430386390b82022400e842b04b211a48848cef0a5a2c2c802806f061e0b14b54801b02fd01be00e86070c72170480283cb0b4601bc1c281ff26d905760448023003a18a4316874d0c46003c0ae864f0316096403895210355062e020808882bb0224316800f003a0574020825882bb022431492cb2a420a12044c08901a904f60f481db07b20d9206bc66f0cda04f4312862d0c56008c00e835d0316035c11381b90a5a176c03882112212169c034833302ba1a0c19c81e90b462bec23291bf05a233d20dcc13d06ba007412c842f0111) (ReplayFast.packedGroup 6 0x2c02e8e5b008a0034014802b1dc50176b4488cb08d23e2c76d84b71db100ae0488006805300a401c400d842e3b5c0068ee3003a401476382f92511003676b800702123a8c3338615042e396c006802a808b001c759805d1dae011402f8ee30cce01862fb869080bf085c00e900527dd01767598007042e0174771801d00724014072966f1cb501767598007042e199c2fb806700ba4014003805f1db2018472d405f80be001a02ec0070b62199c30d88a30f8e017202fc05f1cb5019e00385b10bee186c44d91e1042e5a2438e8ea280c3027c1ee85cd00cd006e146824b055a0dac1ea83d7052e175400d400b807a16c410b80610016024427e86672d12017c76c85cd089e3b6c03482230f821efc92291e10c3a179c493868f042a3b7a034c2db00c20c0c176808302263af2033c66709fa00f42d885f7107624240e6889905b647bc139940f05060df415c8f991d79017eab78469050621fc759400b80be00f40308ee304c603bc02e87910f8a002c3c680bc80bf064c01c405d8b621db4aa48e5a80b700143f1405982b62f3a02bc00520c1015604b808c80971514aec40499daa011e3338ed2808700d401bc049077a0044981885b010a0da4023801d0686010c10196ad006e25dc06284fb0276033c6a897a3115623c4b44899d033e06940258a1b01fe2864016812f0cc619a49a3891d143e289496d8a1c80970ef40a8404980224c0c42d808506d200b40978047003a0d0c0218a11160607bc45588f12d12199c334899d047e00dc0678d512f4613ec5d6962b1751011e008836b047d010e01a801110b608fc100829d06d60b02020c343006900de0088203243a25da01ad263004f08fc008c0110636009a019c667173d009e13d8027063a080c4738011071e00cc081811b010100ce01382030272239c008838f008259a418b812524ee542c0a3858f106a254a013c037006a09ec013843f008211ca013c011004e15740d08032804f4c7c021921d123a1084013403784f600dc01a801108e615740548047263e010c1b0829d243a01e443d8510808f00440194037806a0104205921d006d010e52f8a7d06a500de0c893c100ce039c02382832d9a00b4020863711d2037201acc83053a00d407c804b01ce074407b80112a0a00dc11e8949179e49d42ae872b08de049c27140378ab2018201ac0112ddd00ce0438080805700ac5f3803f0d2217d42fb8edb1d665dc4310402b800e551468f8823105a47cc3e3876d206e11a482e94ad08ea18848d0400d800e0034aa28d1f105a1f1c3b6903708d20fac0039545105a1f1c3b6905d104647cca5684751a3e27bc81b400d807e0fac23686910bee232c75940078056419c01a806122ea4fbca21800d2272178c02f8006801b00d403091750056419c9f780330062003477781f0801b00d4030800d22e900d60198035006e462c0d19175005600748028ee120ce3db4185810f21d900de01580372d1200ac30a813c806f3b8401b802b20ce11ec7b64037806e00d40158ee10066401402180831eda03bc07a9189009243b40d982a8809300cc14682ad03f6149408388c08087185402140378056419c7709175006e43b41858f6c808700ac02a9066806f00ac8ba814d2d1200d401991f8806b00148c5802b008600d42fa917d11965a2409e4035800a462c021802b006a197c8338ee1006e359c3b0968901561492021c035000a462c32f802b20ce3b8401b90ed0bee24246b380550a4900d6002918b0cbe3b840159067006a45f47b6813d2d12232c876924d26d2083201ac02b20ce00148c585b70cbe3b842fa925d1ace2264802968900d2476487680a722f100ae93b802b231645d4a67800c805745d40159139006618542da803500923db4021865f251a3374413924524aa43b40d6805d053e01ba021c033055e00ac9314035a2ea00ac89c803521da258c77085b5216a27c42218f6c806b16d477088a7105a1e3c0a7402b844a00340289174801b020c021815d005646041f584d1001a0bec1639139003a00d2006cee10b72015c89c805b02d2003446d8f6c80af057477084d100663db400180ef1385010e04180432272004c0ae40438086020c030815d22e9010e0309175010600ac8c093271b7e445426883eb006b00d40918411082500d65f08a6f08d900ae02b80351dc200ac00991388057015c01a8ee100c245d49098829111e20b43ce882323a2010c02484c1020a19e401982fb131200ac0b683e9230a0d5413e90b50482515c8bc4057806616e42d99175231600e600281a2806b00e48ba8035098204141f092131046474402d9139003a000c8c5805902d6059c0b28f6d00ea01f403b80570a0a445487689eb26fe089c85a91d50506164400c8e27047501d689c801d2316000c909882310a21284416878f0f3a474426080331c0201d44108e4501764454876800b013a028404d89eb0b4a45f420790b514d6218c1418375048501d60cd897a80b304148ba805b2272484c411882d0efe1e7401a84c107c24f9c09882c713d642d410480590ebe01fc05b8f6c80b705a44c44039807205048c54039a582016c01c80350982041433c82fb02d204d43c9879b116a23348c4846109e645f42158f6d046645e202dc051227248f44a1403980a244e2019cf6d00720184770807520ce02d48c5847b0066)))) (q (q (ReplayFast.packedGroup 6 0x2f3a016c02506d207fc016949b169100b6012836914322c5c5a492f116c607fc3ac953d2baa2f840728b5d16b618f40694027a5e207fc3ac8a19013e526ca9e95d517c2039431e802700fa2c5c5b18b5d01a62d6a013c02d0086009c0698040802700049f9801300625b7201dc00f1939009601d80fd004900ee012819b01ae01c41b886450391009606b8049004a03b4038829f017e1cb41b58beb16f62fa45858ba30e7e00c4351823100021bec145402581ae48741bd82db023a036401280bf0075012606a8bde8077001432f8efd1cc23bc474a85f508ad009606a8bcf0eb2035c01d81050112007c01280ad01620f541b595d702b100ee06b8621009a00ec024865111b2183c11b8729290e0dea024c19100770134024862100e20f5414f8b8d0076192cb70964108b6481c00b8025024a014c09f808f018a019c0af403b8eb6012401d81e12392025c0aa403b80e201843978cfd0eb601243108399076a018c01d8099014e0244029920b14ba458405e8000807733f4038875b026e0cbc1bb86cb07a600ec039806900a7014c0fe4069a41601a2039c13702c608e49e3806982aa283c08c91612161018e00f8025015a519409b40618eb6016c0cc404d85c201343ad83d5053e092c07382eb040e01a2026c2e106f60dcc3a9805b2ec5012606b80032875011e166810c8037006c14d403f8bee1a44484968e807b00041318006807313d492640238002396476980231d9200e476a803d1da2199c80488a30f8e21dc93b8e8a807b00fc0118ec9009e011c01e82db2862022a01ec0471d16396401e80231d9200e476a85b3081a088c0248ecb0f821184922811101862f8430e868f1a0900fe72c803f008f008c93b8ec8807f02040118ec900723b547458441081a3b2c23080a3062a3b32011c023019a3b52011c00107d6011c1f5803f12c6018402685b507d618540318827248a00fc92585f51d9602cc0528a09099604547688023095a01cc24940a58b6a018c413924500c220a4447824705b653aa023c251008e3aaa030c3eb0002020476480fb1cb100fe72c8ec9007e3ac42fb80c71da5011e0238e5900c23a2c00092411d92228441588fa80c33b2401f896300c23ac2037c263217d01a6223813680cf143c07b405d812a30840028c2302b6309c61295df0a1e4eba02bc06700d2015c02f8503025201e4037836b014a0174038812f0bca038a037c05700be1a4c037405780d2066c1b8809700de04cc03a800f801e11e405c400f803a003c3a583710169003e00781bb0dbe143ca8d400f819e473c36780cf0e2e156c0bc8057012a142c06791cf1a7a002c00792f1012e034404f9692801f041c0ad85bf0e32003c8e7871702f2005c5368071090602a2083c15b07fd032e3a580ca820b00144f040ff800a554207cc36704d903de00293ae81eb185425240e783b20652072c0050ce1038e1aa814881170b8c04540dd86c61ce2069c73f02e5033693180cc819f001400e80b8819b001404a40cb81120252062c0832d12032a05fca19030e00ca022ca6116aa01f4022401b87460b22008c011003500e6008803880a7004402940bd8022061205dc01104e902e6008917e816f00445ea40b58022362a055c0111b2102a60088a8c8077004401d40a780221c3a052c0111295028600881be813f0044ba2409d80222aba04dc01113050266008963e812b0044157409380220aa2048c01101c5023600889c2810b00444e3407f802226fa017c0111301008e011802e80f300444cb4077802226da03ac011137901be00889ac80d300444bf4067802226c202fc0111375017600889ae808b00444ea404380222772020c01113b100de00889c0806b00444c54033802226d2016c01113bd00ae00889c4804f276c008c027002200dc019802d005500ceb098032805b00448658035019e2f84b09802727b61554bd18a1925e200b45f48bdf025e2fac5f28be30c861d040b94027804e4d1c02092c10022080c01a8977019e010cb0982b280830104013840b00225ab406990cb148e174c521874f068a5abcab7934717c2080c4bb82cf12b2067402180968083004421a8032804f00d40088027019e584c90e90cb2d5a034c020800300a2089c4c884348083010c047402b808200ac01a404186f600d201bc55d103d00ce0db80348057000c01b402986b2050a006d10d03ae0772005c011012900060058e8d24ee00a47718ed7000e16ac015800d1d7a002c7468d3300660d0c1128e5b010630bc2688c65000100ce76b800d1d7a002c7468ec7006653ac6df808280671b5c76380291dc63b5c003800d1d7a002c74682db006653cc2c8867b0bda132c25e8edf1dba523c9ff8e5b1db6113c76c403380523b8c76b80070b56020c6178c6d1046209c72d804123de49140668eb3149e3a8c4f88032805700340058e8d0056001c3338ee301e64caa015c00b1d1a001c33394cf1dc500360058e8d0916002c746800700523b8c333800d00563b5c617924f104e491441d8eb312c63a8c11391d526fe173c019858f0b22005c00c82912766096c13f82d50d7a3b1c193832904161de2015c00d001608ac746400d80163a340148ee305b6000c76380070d8a0034003866701063b5c617967d0b024eca014c01d1d8e010400e800522fd0036a38800b808a003400382171cb6) (q (ReplayFast.packedGroup 6 0x4874004809d004e021c74040438b7600fc10b91b9044600f4021802111e21f0c0d38d2c80ab00fc130825f1d7248fc7814053807e085c0ab826322d248fc871404d807a0bfc0074049801e011417f803d807e00f2021c03f042e010a020c03f0092098c020404b80960954037404b807e3a12021c04304c636c2024ce5d1dda550c75a4047842e060c5334041a35201047bd404580262c2400a80092439010e7d28fb504aa3a02010c0212d1100a6014802b80120052014c01327b60d3c04b401b85fe30f2004c02d0a1e1424021801b0012143c28484fb00520d0c0084029805a00cc00993db129a14f4014937d005612345f8402b805a1d142f280450d42353c49c8a25143e00ac45d4045805a12345f7401b80124f0486f842b0a1e14240188033002601146eb814b0036498a014c04700e9006e04782db06d20f24016805700060dac88493a9115623c433380ef196500262878033002608149ed802901c24f0420b865b21be105400d8137002201b45388009011d006e3ae82070a4e1cbc28e801b24c5002628785090166002494a837f058a4212023c68f00bd0116016804394362fe45f980771a9e2c3a020d23f21f100ee1eb811680730c3406f800e806f0554023800e806b0a3c00a402f8066023a003c3af000d003e007802c8057126c020400b8062002a007c00f00762e64012803900b9003e046803b173200ac0078084805700ec5cc807f005e00ac3aa850f04a600da017c07f00762e640128d1300ba00bc14c8034807700ec01980850d7a577c046404190be21cc346403b8076010450d8c471a9e2c9a020c0410066010c6288d4f1651010e35e95de808300cc35e95df146d00ee019848d0d7a00ec6158c45186e5e8c284805d2e122ad46209633145d00ee019844917ba577c616403980920f24246803300965c7c29e8039143230fc61b8369007611249418c3b103220740a987a30f5a01ac5f081b509fe010201cc049006600e40218a31156e31346248d8701d20112021c039009601240fc848d0066010c51b80db13da28bc51a931d08921b7440e8a3310261212021c03900965c7c29e80490e920f2424680330086311455f8c53089204a40c090ff01ba0eac3f5404380720124021404b809200cc5158c2915622f7401c8c2d053230c2024c0491a2637746144049891a2e64024804b143230dc5f08449031d012e5cc819b00665c24284804b2bc628da025cb990066012c67c80f9189a24fc49e8c41081201ec9e08c0c809700cc62895df188d01260198ce4808b12340218ab7185a312462089250892054c6234043891a010c14c8ab51562112455c815309fe24345414043957630c46219283075a04a41268449103220740e58c4f0f461eb427f804b008303bc0b84039a74e1544b8f8c2a804b498c9ed80d106e2007401980390aba025c48581030106009434a8bdc804b002c05d8e831d021c0c33380248073242c5e7403382b6007c0198205019600e401992f1012e0da4080820510920dec0404033807200cc28782b2806700e4978809706d2026c3a785750aa62f8406780330a1630a43498cc280672f841b48c29197e32f40198481041e047c63c81e1255500ce5f0802d006632fc16c8cbc807f00fc0054039819e1c440ad80390a7a20dc3748059002648740e997a309f6058201fc01f00630044018842f005a005403c93c12b0900e69ed801280670da45f0812d185100469318012800b0014008402d800a04ba014c005016d009e0028c32804b001462a401fa43a004a00ac0050125004e04a800580e20054076801f028a004c076801f000a04943ad80e50c9603544a9401f802603b406b875b01ca192c06a8005004a007c0288003073e4752012c01501da035c1ea875b01ca192c14f805b000a077cb1880eb015e0e5c19397a32535007e07680d7000a009c32f801f065a009416d8371275222ac01f890e804b03b40138025012e00a200fc0ed01ae0a7c009801507aa035401283f90142009c3ad805b00660dc407993a9003e23c44ce802c806703b406b829f002600541ea80d5004a0fe405080270053023caf8802d06b5009e07680d70eb60a7c02d81fb2afa08d41b5808e804b4de400940218e0622aa00fd00507065a2200ac7590192004c00a815b12c900560788b3701da0dc40098025000a009c00f875901ca192c4a980210a1600543f78591254a00a4279805b03d64de4283800b02b600e4019804101561a540224041800a11647418e771c9e113c73c403380160014019403980264de4081403381760482014c01300b61d6423080ff2b8e4d4a013c0250a16004c9bc815b0eb200140328279004e00a40198055080a0f541b783e303bd00a6009937924c600a2019c01326f2025c081875901ca192c078805b0016056c0028b37062200b40288055167e2b0a016c0050cbe23c4455890f01ea00e47c38e68804f1d6407295cd0111004e00984fb004b001460d401381ae0d0c50c802506d203540ff92f1004e0104076829f089a004c0ba87a317d22dec5f58bdf17ca00b41df86470dba10645e786a12baa2f8a009c041004a0da49788a1902462f840958b8d002600b6ac98be88027035c076802506d207f40bd829f1c820104016802701aa28641b5801317d200cc5bd8bdf17462ed40fa8a84808300941b481ff2936) (ReplayFast.packedGroup 4 0xea005c5730025000e007801f0016004c1b88003001a00ac00f400d800a009c04e8e98800b033c002803f0dae00b400a82db000a00dc10b8029008e199c0064015808a003c002803f042e3aac00a8a4f0506008a002c0450042001416d8029008100160078021002a0a0c01a803700720014007403981e60024b7a4021807a0bfc0248039002601241e480210085012601e82ff002a004c141800f06d64424002800f006a00dc01f805701e500e6a21804a806b00dc01f8217002a0a0c01a86d7007200a416d80451d560a340114047801e00a40234041806e0124131919e806b00541418045006a0134002c2db007e4cb410b8d0f0446510c3de804b23de0014020404d808a00d40098025001e00f41728219002a00fc02c8029009a10e4013404d807e4cb401b911d1d863d4489683f104aa209c84b80c1051a435201ac04500260f5c1ea8015009a0b6c02a8021052649d40854021802600f41ea83c9002a0a0c01f8217115623c4010923f261a243c3e18035101e014c0854055808a013401b80f280a7066c1db4023807e085c0ab805500a6008a02cc0372ebe467c7c8804880af10dcb7a4047806e011a024c037007e000417e82e51cdd00de02482db007e085c00a80130792004400e830706e20f541eb804500860a54149803725fe))) (q (ReplayFast.packedGroup 3 0x52007c18d0872004c005800305b60f54116800f000a512c0278bf51ad20112007c3d505b6003c52e804f04520cf421b400b802e0114028801300060b6c00d80290016006400f836f01a2070c4ac401f80060b6c017401b831a005a00cc2f500320ba418081e304ba39ba00cc00104ba079a00bc01729ce000a00bc00b0006001602280052d12006c0b7825d06023e3a005c00305b6002c00f80290ada004c0078a5d05ea01448f5832b06de1adc02282db052604dc8ea802d06d2005c00c85e50382288c0998c0a8013002435b401f80060b6c04b818d0006004c16d8015801e2972005c02b0015003e0fd8293052a) (q (ReplayFast.packedGroup 2 0x14004801300060b6c5ee94eb013a390400083a51765001e0198013004a00145ee800306d2009c003400980260094006800580120014018921c80130364002c0090016000c16d800f0052004c00283d518fa3904022801904ce16441134009801e00140288008800b000c16d800f0052004c00282db0052) (ReplayFast.packedGroup 0 0x11003a00140f88033000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37230 : (runProg 6 (evenMask 217) (s37230,get4 s37230 0) p37230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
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
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h38 h40 h58 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z7134 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1760 u106 106),(R (R Z5407 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z6521 u94 94) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3749,Z7281,(R Z164 u36 36)⟩,⟨Z1075,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1075,Z1075⟩,⟨Z2019,(R Z5691 u106 106),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z6745 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4186,(R Z7567 u94 94),(R u1 Z411 1)⟩,⟨(R u58 Z1307 58),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2252,(R Z5809 u38 38),Z2252,Z2252⟩,⟨(R u58 Z3194 58),Z6879,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4737 u76 76),(R (R Z7720 u94 94) u116 116),(R u15 Z622 15)⟩,⟨Z1453,(R (R Z5324 u22 22) u86 86),Z1453,Z1453⟩,⟨(R u49 Z2515 49),(R Z6125 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3363,(R Z7022 u70 70),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z7173,(R u65 Z25 65)⟩,⟨Z888,(R (R (R Z4949 u22 22) u76 76) u86 86),Z888,Z888⟩,⟨Z1812,(R Z5532 u36 36),Z1812,Z1812⟩,⟨(R (R Z2779 u22 22) u38 38),Z6561,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,Z7335,(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,Z5727,Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z6767,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R (R (R Z4276 u22 22) u36 36) u86 86),Z7603,Z455⟩,⟨Z1364,(R Z5224 u84 84),Z1364,Z1364⟩,⟨Z2327,Z5883,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z6901 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z682,(R (R Z4775 u38 38) u84 84),(R Z7760 u116 116),Z682⟩,⟨Z1504,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2535 113),(R Z6190 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z7048,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R Z7216 u94 94),(R u1 Z43 1)⟩,⟨Z941,(R Z4989 u76 76),Z941,Z941⟩,⟨(R Z1893 u38 38),(R Z5559 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2811 63),Z6667,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3862,Z7360,(R (R Z272 u22 22) u38 38)⟩,⟨Z1259,Z5115,Z1259,Z1259⟩,⟨(R u58 Z2146 58),(R (R Z5758 u36 36) u38 38),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z3082 58),Z6812,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4422,Z7646,(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R (R Z5259 u38 38) u84 84),Z1393,Z1393⟩,⟨Z2355,Z6011,Z2355,Z2355⟩,⟨(R u63 Z3266 63),(R Z6934 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4817 u38 38),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5364 u22 22) u38 38) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),Z6255,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3491,(R Z7079 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z7242 u94 94),(R u65 Z115 65)⟩,⟨Z985,(R (R Z5020 u36 36) u76 76),Z985,Z985⟩,⟨Z1955,(R (R Z5610 u36 36) u106 106),Z1955,Z1955⟩,⟨Z2860,(R Z6726 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),(R Z3982 u84 84),Z7430,(R u79 Z346 79)⟩,⟨Z1291,(R Z5154 u36 36),Z1291,Z1291⟩,⟨Z2218,(R Z5786 u36 36),Z2218,Z2218⟩,⟨(R u63 Z3140 63),(R (R Z6836 u94 94) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4598 u38 38),Z7678,(R u79 Z557 79)⟩,⟨Z1410,(R (R Z5283 u38 38) u84 84),Z1410,Z1410⟩,⟨Z2394,(R Z6061 u70 70),Z2394,Z2394⟩,⟨Z3318,(R (R Z6979 u70 70) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4877,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5383 u22 22) u38 38) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2656,(R Z6437 u116 116),Z2656,Z2656⟩,⟨Z3536,Z7113,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3595,Z7146,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4935 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R (R Z5416 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6526 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z174,Z3767,Z7295,Z174⟩,⟨(R Z1153 u24 24),(R (R Z5063 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5708 u36 36) u38 38),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2961 u122 122),Z6751,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4218 u38 38) u84 84),Z7573,(R u1 Z423 1)⟩,⟨Z1322,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z1322,Z1322⟩,⟨(R u112 Z2273 112),(R Z5816 u38 38),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3201,(R Z6886 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4752 u22 22) u86 86),(R (R Z7727 u94 94) u116 116),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5329 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6131,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3375,(R Z7029 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7178,(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4968 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1817,(R (R Z5542 u36 36) u38 38),Z1817,Z1817⟩,⟨Z2790,Z6583,Z2790,Z2790⟩⟩,⟨⟨Z218,Z3830,Z7341,Z218⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5086 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,(R Z5737 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6775,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7627 u116 116),Z472⟩,⟨Z1371,(R Z5234 u84 84),Z1371,Z1371⟩,⟨Z2331,Z5958,Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R (R Z6906 u70 70) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R Z4782 u84 84),(R Z7766 u116 116),Z689⟩,⟨Z1512,(R (R Z5346 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2541,Z6203,Z2541,Z2541⟩,⟨Z3451,Z7055,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7227 u94 94),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z5001 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,(R Z5567 u106 106),Z1899,Z1899⟩,⟨Z2829,(R Z6691 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z309 15),Z3868,Z7390,(R u15 Z309 15)⟩,⟨Z1265,Z5135,Z1265,Z1265⟩,⟨(R u58 Z2152 58),(R Z5766 u36 36),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3096,Z6819,Z3096,Z3096⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4506,Z7650,(R (R Z511 u76 76) u106 106)⟩,⟨Z1397,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1397,Z1397⟩,⟨(R (R Z2370 u38 38) u48 48),Z6023,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3273 63),(R Z6944 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4839 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,(R (R Z5370 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z6274,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R Z7246 u94 94),(R u65 Z126 65)⟩,⟨(R Z992 u24 24),(R (R Z5027 u38 38) u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1971 u104 104),(R (R Z5618 u38 38) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2873 40),Z6731,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7435 u94 94),(R u40 Z357 40)⟩,⟨(R u58 Z1295 58),(R Z5159 u38 38),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2225,(R Z5791 u38 38),Z2225,Z2225⟩,⟨(R u127 Z3154 127),Z6844,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,(R Z4616 u38 38),(R Z7685 u116 116),Z579⟩,⟨Z1414,(R (R Z5297 u84 84) u106 106),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6071 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R (R Z6986 u70 70) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4904 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5388 u22 22) u38 38) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),Z6453,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3542,(R Z7118 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3604,Z7159,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5464 u36 36) u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6539,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,Z7320,(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5717 u38 38),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u58 Z2978 58),Z6756,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4246 u84 84),(R Z7582 u94 94),(R u65 Z437 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z5202 u22 22) u84 84) u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5826,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6891 u70 70),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4761 u106 106),Z7743,(R u79 Z657 79)⟩,⟨Z1493,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6151,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7038,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7185 u116 116),Z35⟩,⟨Z922,(R (R Z4972 u76 76) u106 106),Z922,Z922⟩,⟨Z1859,(R Z5546 u36 36),Z1859,Z1859⟩,⟨Z2800,Z6607,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z238 65),Z3845,(R Z7348 u94 94),(R u65 Z238 65)⟩,⟨Z1235,(R Z5105 u36 36),Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z5746,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z6781,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z481,(R (R Z4306 u22 22) u86 86),(R Z7634 u94 94),Z481⟩,⟨Z1381,(R (R Z5240 u84 84) u106 106),Z1381,Z1381⟩,⟨Z2341,Z5967,Z2341,Z2341⟩,⟨(R u127 Z3254 127),(R Z6911 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R (R Z4788 u22 22) u86 86),(R Z7837 u116 116),Z694⟩,⟨(R Z1521 u22 22),(R (R Z5352 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2545 49),(R Z6222 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,Z7232,(R u65 Z71 65)⟩,⟨Z969,(R Z5006 u76 76),Z969,Z969⟩,⟨Z1911,Z5576,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R Z6714 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R Z7412 u94 94),(R u79 Z328 79)⟩,⟨Z1282,(R Z5141 u106 106),Z1282,Z1282⟩,⟨(R u58 Z2156 58),(R (R Z5771 u36 36) u106 106),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6825,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4553 u36 36) u38 38),Z7658,(R u15 Z518 15)⟩,⟨Z1402,(R (R Z5272 u36 36) u84 84),Z1402,Z1402⟩,⟨(R u112 Z2376 112),(R Z6035 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u127 Z3294 127),(R (R Z6968 u70 70) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4863 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5374 u22 22) u36 36) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6286,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,Z7103,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,Z7253,(R u65 Z130 65)⟩,⟨Z1038,(R (R Z5037 u76 76) u106 106),Z1038,Z1038⟩,⟨(R Z1975 u70 70),(R Z5656 u106 106),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6736,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4088 u38 38) u76 76),Z7445,(R u40 Z368 40)⟩,⟨Z1299,(R Z5172 u106 106),Z1299,Z1299⟩,⟨(R Z2236 u111 111),(R (R Z5797 u38 38) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3165 127),Z6858,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z587,Z4644,(R Z7692 u94 94),Z587⟩,⟨Z1433,(R (R Z5313 u22 22) u86 86),Z1433,Z1433⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6087 u70 70),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3326,(R Z6992 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z4910 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5395 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z6482 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3557,(R Z7124 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7164 u116 116),(R u65 Z21 65)⟩,⟨Z879,(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),Z879,Z879⟩,⟨Z1799,(R Z5492 u106 106),Z1799,Z1799⟩,⟨(R Z2775 u22 22),Z6555,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z194,Z3810,Z7330,Z194⟩,⟨Z1168,(R (R Z5077 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2083,(R Z5722 u38 38),Z2083,Z2083⟩,⟨(R u58 Z2988 58),(R Z6761 u116 116),(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4262 u22 22) u86 86),Z7589,(R u65 Z447 65)⟩,⟨Z1341,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1341,Z1341⟩,⟨Z2316,(R Z5838 u106 106),Z2316,Z2316⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6896 u70 70),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z669,(R Z4770 u84 84),Z7755,Z669⟩,⟨(R Z1497 u94 94),(R (R Z5338 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z6163,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7043,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7192,(R u1 Z39 1)⟩,⟨Z937,(R Z4980 u76 76),Z937,Z937⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5552 u38 38) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2804 u86 86),Z6623,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3854,Z7354,(R Z268 u22 22)⟩,⟨Z1242,Z5109,Z1242,Z1242⟩,⟨(R u58 Z2142 58),(R (R Z5753 u36 36) u38 38),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3063 127),(R Z6790 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z485,(R Z4386 u38 38),(R (R Z7640 u94 94) u116 116),Z485⟩,⟨Z1388,(R (R Z5248 u36 36) u84 84),Z1388,Z1388⟩,⟨(R Z2345 u111 111),Z5991,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R (R Z4796 u22 22) u86 86),Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5360 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6242,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3465,Z7069,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,Z7236,(R u1 Z91 1)⟩,⟨Z978,(R (R (R Z5014 u36 36) u76 76) u106 106),Z978,Z978⟩,⟨Z1919,(R Z5598 u36 36),Z1919,Z1919⟩,⟨(R u127 Z2850 127),(R Z6719 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7424,(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5148 u36 36) u38 38),Z1287,Z1287⟩,⟨Z2211,(R Z5777 u36 36),Z2211,Z2211⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6830 u94 94),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4584 u36 36),Z7673,(R u79 Z550 79)⟩,⟨Z1406,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1406,Z1406⟩,⟨Z2383,(R Z6051 u70 70),Z2383,Z2383⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6973 u70 70),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4870 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5379 u22 22) u36 36) u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2635 113),Z6335,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z7108,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z147,Z3742,(R Z7269 u116 116),Z147⟩,⟨(R Z1070 u86 86),(R Z5045 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1984 40),(R (R Z5663 u36 36) u38 38),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6740,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u88 Z396 88),Z4142,(R Z7450 u116 116),(R u88 Z396 88)⟩,⟨(R u58 Z1303 58),Z5178,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R Z2241 u111 111),(R Z5802 u38 38),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u58 Z3182 58),Z6874,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z591,Z4704,(R (R Z7702 u94 94) u116 116),Z591⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5317 u22 22) u36 36) u86 86),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2509 49),Z6102,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R Z6997 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1751,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2712 49),(R Z6499 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3572,Z7129,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7135,(R u1 Z4 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1761,(R (R Z5409 u22 22) u86 86),Z1761,Z1761⟩,⟨(R u113 Z2727 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3756,Z7285,(R Z165 u36 36)⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5692 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2955 113),Z6746,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7568,(R u1 Z414 1)⟩,⟨(R u58 Z1308 58),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2258,(R Z5810 u38 38),Z2258,Z2258⟩,⟨(R u58 Z3195 58),(R Z6881 u116 116),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4742 u38 38) u76 76),(R Z7721 u94 94),(R u15 Z634 15)⟩,⟨Z1454,(R (R Z5325 u22 22) u86 86),Z1454,Z1454⟩,⟨(R u49 Z2518 49),(R Z6127 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3366,(R (R Z7024 u70 70) u116 116),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z7175,(R u65 Z26 65)⟩,⟨(R Z889 u22 22),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1813,(R Z5533 u38 38),Z1813,Z1813⟩,⟨Z2781,Z6562,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z206 1),Z3817,Z7337,(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R (R Z5082 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,(R Z5732 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6768 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R (R Z4278 u22 22) u38 38) u86 86),Z7621,Z459⟩,⟨Z1366,(R (R Z5225 u36 36) u84 84),Z1366,Z1366⟩,⟨Z2328,Z5915,Z2328,Z2328⟩,⟨(R u63 Z3242 63),(R Z6902 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z683,(R (R Z4777 u84 84) u106 106),Z7761,Z683⟩,⟨Z1506,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6194,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z7049,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7217,(R u1 Z44 1)⟩,⟨Z943,(R Z4991 u76 76),Z943,Z943⟩,⟨(R Z1894 u38 38),Z5561,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6675,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3863,Z7371,(R (R Z273 u22 22) u38 38)⟩,⟨Z1260,(R Z5128 u36 36),Z1260,Z1260⟩,⟨(R u58 Z2148 58),(R (R Z5759 u36 36) u38 38),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u58 Z3085 58),(R Z6815 u116 116),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4436 u38 38),Z7647,(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,(R (R Z5261 u84 84) u106 106),Z1394,Z1394⟩,⟨Z2358,Z6013,Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R Z6935 u70 70) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4819 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),Z6258,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,Z7080,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7243 u94 94),(R u65 Z116 65)⟩,⟨Z986,(R (R Z5021 u38 38) u76 76),Z986,Z986⟩,⟨Z1956,(R Z5611 u36 36),Z1956,Z1956⟩,⟨(R u40 Z2862 40),(R Z6727 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z349,(R (R Z3986 u22 22) u86 86),(R Z7431 u116 116),Z349⟩,⟨(R u58 Z1292 58),(R Z5155 u36 36),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2219,(R Z5787 u36 36),Z2219,Z2219⟩,⟨(R u127 Z3151 127),(R Z6837 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4610 u38 38),(R Z7679 u116 116),(R Z562 u76 76)⟩,⟨Z1411,(R (R Z5284 u38 38) u84 84),Z1411,Z1411⟩,⟨(R Z2399 u106 106),(R Z6062 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3319,(R Z6980 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z749 79),(R Z4884 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5384 u22 22) u38 38) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2662,(R Z6439 u116 116),Z2662,Z2662⟩,⟨Z3538,Z7114,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3598,(R Z7149 u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4936 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5417 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6527 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z180,Z3771,(R Z7296 u94 94),Z180⟩,⟨(R Z1154 u24 24),(R (R Z5066 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2029 u111 111),(R (R Z5710 u36 36) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u58 Z2966 58),Z6752,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4220 u38 38) u84 84),(R Z7575 u116 116),(R u1 Z424 1)⟩,⟨Z1328,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z1328,Z1328⟩,⟨(R u112 Z2274 112),(R Z5817 u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R Z6888 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),Z4754,(R (R Z7730 u94 94) u116 116),(R u79 Z647 79)⟩,⟨Z1490,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6135,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3376,(R (R Z7031 u70 70) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7179,(R u65 Z31 65)⟩,⟨(R Z914 u84 84),(R (R Z4969 u36 36) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1846,(R Z5543 u36 36),Z1846,Z1846⟩,⟨Z2791,Z6587,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7343 u94 94),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5087 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2130 u106 106),Z5738,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6776 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z475,(R (R Z4290 u22 22) u86 86),Z7628,Z475⟩,⟨Z1375,(R Z5236 u84 84),Z1375,Z1375⟩,⟨Z2338,Z5959,Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z6907 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R Z4783 u84 84),Z7803,Z690⟩,⟨Z1513,(R (R Z5349 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z6211,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,Z7228,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),(R (R Z5002 u36 36) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1900,(R Z5569 u106 106),Z1900,Z1900⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3873,(R Z7392 u116 116),(R u15 Z315 15)⟩,⟨Z1267,Z5136,Z1267,Z1267⟩,⟨(R u58 Z2153 58),(R Z5767 u36 36),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3107,Z6821,Z3107,Z3107⟩⟩,⟨⟨Z512,Z4510,Z7652,Z512⟩,⟨Z1399,(R (R Z5269 u36 36) u84 84),Z1399,Z1399⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6030 u70 70),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3291 127),(R Z6959 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4849 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R (R Z5371 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),Z6278,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,Z7248,(R u65 Z127 65)⟩,⟨(R Z995 u24 24),(R (R Z5028 u38 38) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5623 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2881 u24 24),Z6732,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u40 Z360 40),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7436 u94 94),(R u40 Z360 40)⟩,⟨Z1296,(R Z5162 u38 38),Z1296,Z1296⟩,⟨Z2229,(R Z5794 u38 38),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z6845 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z580,(R Z4619 u38 38),(R Z7688 u94 94),Z580⟩,⟨Z1421,(R Z5301 u84 84),Z1421,Z1421⟩,⟨(R u112 Z2492 112),(R Z6078 u70 70),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3323,(R (R Z6988 u70 70) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4905 u22 22) u76 76) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1712,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1712,Z1712⟩,⟨(R Z2671 u36 36),Z6454,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3543,(R Z7119 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7160 u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,(R (R Z5466 u36 36) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6546,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3794,(R Z7321 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5718 u38 38) u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u58 Z2981 58),Z6758,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4254 u22 22) u86 86),(R Z7584 u94 94),(R u65 Z440 65)⟩,⟨(R Z1338 u122 122),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6892 u70 70),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4763,(R Z7745 u116 116),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R (R Z5334 u22 22) u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,Z7040,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7186,(R u1 Z36 1)⟩,⟨Z925,(R Z4973 u76 76),Z925,Z925⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5548 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2801 u86 86),Z6611,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7349 u94 94),(R u65 Z239 65)⟩,⟨Z1236,(R Z5106 u38 38),Z1236,Z1236⟩,⟨Z2135,Z5750,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6782 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z482,(R (R Z4310 u22 22) u86 86),(R Z7635 u94 94),Z482⟩,⟨Z1382,(R Z5241 u84 84),Z1382,Z1382⟩,⟨(R Z2342 u111 111),(R Z5985 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3256 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R (R (R Z4789 u22 22) u36 36) u86 86),Z7838,Z695⟩,⟨(R Z1522 u22 22),(R (R (R Z5353 u22 22) u36 36) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6223 u116 116),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3462,Z7063,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3699,Z7233,(R Z87 u70 70)⟩,⟨Z972,(R Z5010 u76 76),Z972,Z972⟩,⟨Z1912,Z5580,Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R Z6715 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,Z7413,(R u79 Z331 79)⟩,⟨Z1283,Z5145,Z1283,Z1283⟩,⟨Z2158,(R (R Z5772 u36 36) u106 106),Z2158,Z2158⟩,⟨(R Z3120 u122 122),(R Z6826 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4554 u36 36) u38 38),Z7662,(R u15 Z519 15)⟩,⟨Z1403,(R (R Z5275 u36 36) u84 84),Z1403,Z1403⟩,⟨(R u112 Z2377 112),(R Z6038 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3295 127),(R Z6969 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4866 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6302,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R Z7104 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R Z7254 u116 116),Z139⟩,⟨(R Z1046 u22 22),(R (R Z5040 u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5660,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2912,(R Z6737 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u40 Z371 40),(R Z4114 u76 76),Z7447,(R u40 Z371 40)⟩,⟨Z1300,(R Z5175 u106 106),Z1300,Z1300⟩,⟨(R Z2237 u111 111),(R (R Z5799 u38 38) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3166 127),Z6870,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z588,(R Z4654 u106 106),(R Z7693 u94 94),Z588⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5314 u22 22) u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z6090 u70 70) u116 116),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3327,(R Z6993 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4911 u36 36) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2705 49),Z6486,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3559,(R (R Z7125 u94 94) u116 116),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7165,(R u65 Z22 65)⟩,⟨(R Z885 u22 22),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1800,Z5510,Z1800,Z1800⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6557 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R Z7332 u94 94),(R u1 Z195 1)⟩,⟨Z1181,(R (R (R Z5078 u22 22) u36 36) u86 86),Z1181,Z1181⟩,⟨Z2084,(R Z5723 u38 38),Z2084,Z2084⟩,⟨(R u58 Z2989 58),Z6762,(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4266 u22 22) u86 86),Z7593,(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5212 u36 36) u84 84),Z1343,Z1343⟩,⟨Z2318,(R Z5842 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6897 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R Z4771 u84 84),(R Z7756 u116 116),Z671⟩,⟨Z1499,(R (R Z5339 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6170,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7044,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7196,(R u1 Z40 1)⟩,⟨Z938,(R (R Z4981 u36 36) u76 76),Z938,Z938⟩,⟨Z1871,(R Z5553 u38 38),Z1871,Z1871⟩,⟨(R Z2805 u86 86),Z6655,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3858,Z7356,(R Z269 u38 38)⟩,⟨Z1247,Z5110,Z1247,Z1247⟩,⟨Z2143,(R (R (R Z5754 u36 36) u38 38) u106 106),Z2143,Z2143⟩,⟨Z3068,Z6806,Z3068,Z3068⟩⟩,⟨⟨Z491,(R Z4388 u38 38),(R Z7641 u94 94),Z491⟩,⟨Z1389,(R (R Z5251 u84 84) u106 106),Z1389,Z1389⟩,⟨(R Z2347 u111 111),Z5995,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6922 u70 70),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z710,(R (R Z4797 u22 22) u86 86),Z710,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5361 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6246,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3467,Z7070,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7238 u94 94),(R u1 Z92 1)⟩,⟨Z979,(R (R Z5015 u36 36) u76 76),Z979,Z979⟩,⟨Z1920,(R Z5599 u38 38),Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R (R Z6720 u70 70) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3883,Z7425,(R u79 Z341 79)⟩,⟨Z1288,(R Z5149 u36 36),Z1288,Z1288⟩,⟨Z2212,(R Z5780 u36 36),Z2212,Z2212⟩,⟨Z3124,(R Z6831 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R Z4590 u38 38),Z7674,(R u79 Z551 79)⟩,⟨Z1407,(R (R Z5279 u38 38) u84 84),Z1407,Z1407⟩,⟨(R u112 Z2388 112),(R Z6054 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3299 127),(R Z6974 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4871 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6402,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7109,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3745,Z7278,Z152⟩,⟨(R Z1071 u86 86),(R Z5046 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1993,(R Z5667 u36 36),Z1993,Z1993⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6742,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4146,Z7451,(R (R Z401 u70 70) u104 104)⟩,⟨(R u58 Z1304 58),Z5191,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2242,(R Z5805 u38 38),Z2242,Z2242⟩,⟨(R u58 Z3184 58),(R Z6875 u116 116),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨Z618,(R Z4733 u76 76),(R Z7703 u94 94),Z618⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5318 u22 22) u38 38) u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6103,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,(R (R Z6998 u70 70) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4923 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1754,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1754,Z1754⟩,⟨(R u49 Z2713 49),(R Z6503 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3575,Z7131,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7139,(R u1 Z5 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1762 u106 106),(R (R Z5410 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2731 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3763,(R Z7287 u116 116),(R Z166 u36 36)⟩,⟨Z1148,(R Z5061 u84 84),Z1148,Z1148⟩,⟨(R (R Z2025 u104 104) u111 111),Z5706,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2956 113),Z6748,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4191 u22 22) u84 84) u86 86),Z7569,(R u1 Z415 1)⟩,⟨Z1316,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1316,Z1316⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5814 u38 38),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u58 Z3196 58),(R Z6884 u70 70),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z643,(R (R Z4744 u76 76) u106 106),(R (R Z7724 u94 94) u116 116),Z643⟩,⟨Z1467,(R (R Z5327 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u49 Z2519 49),Z6129,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3372,(R Z7025 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7176,(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4951 u22 22) u76 76) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1814,(R Z5535 u106 106),Z1814,Z1814⟩,⟨Z2782,Z6563,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z211 1),Z3820,Z7338,(R u1 Z211 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5083 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2109,(R Z5735 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3035 63),Z6769,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z466,(R (R (R Z4280 u22 22) u38 38) u86 86),(R Z7624 u116 116),Z466⟩,⟨Z1369,(R (R Z5226 u38 38) u84 84),Z1369,Z1369⟩,⟨Z2329,(R Z5943 u116 116),Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R Z6904 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z685,(R Z4778 u84 84),(R Z7763 u116 116),Z685⟩,⟨Z1507,(R (R Z5344 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6195,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z7050 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R Z7224 u116 116),(R u1 Z45 1)⟩,⟨Z960,(R (R Z4992 u36 36) u76 76),Z960,Z960⟩,⟨(R Z1896 u38 38),Z5565,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6679 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3864,(R Z7374 u116 116),Z300⟩,⟨Z1262,(R Z5129 u38 38),Z1262,Z1262⟩,⟨(R u58 Z2150 58),(R (R Z5760 u36 36) u38 38),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u58 Z3086 58),Z6816,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4462,Z7648,(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,(R Z5266 u84 84),Z1395,Z1395⟩,⟨Z2367,Z6015,Z2367,Z2367⟩,⟨(R u63 Z3269 63),(R Z6936 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4821,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5367 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6262,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3495,Z7095,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R Z7244 u94 94),(R u65 Z117 65)⟩,⟨Z990,(R (R (R Z5022 u38 38) u76 76) u106 106),Z990,Z990⟩,⟨Z1958,(R Z5615 u36 36),Z1958,Z1958⟩,⟨Z2870,(R (R Z6728 u70 70) u116 116),Z2870,Z2870⟩⟩,⟨⟨Z353,(R Z4010 u36 36),Z7432,Z353⟩,⟨Z1293,(R Z5156 u36 36),Z1293,Z1293⟩,⟨Z2223,(R Z5788 u36 36),Z2223,Z2223⟩,⟨(R u127 Z3152 127),Z6840,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R Z4611 u38 38),Z7680,Z567⟩,⟨Z1412,(R (R Z5292 u84 84) u106 106),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R Z6982 u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5385 u22 22) u38 38) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6441,Z2665,Z2665⟩,⟨Z3539,(R Z7115 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3601,Z7150,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5424 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3773,Z7297,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R Z5071 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2040 40),(R Z5715 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u58 Z2976 58),(R Z6753 u94 94),(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4222 u84 84),Z7576,(R u1 Z426 1)⟩,⟨(R Z1335 u94 94),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2276,(R Z5818 u106 106),Z2276,Z2276⟩,⟨Z3217,(R Z6889 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),Z4757,Z7735,(R u79 Z648 79)⟩,⟨Z1491,(R (R (R Z5331 u22 22) u38 38) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6139,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R (R Z7034 u70 70) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7180,(R u65 Z32 65)⟩,⟨(R Z915 u86 86),(R (R Z4970 u38 38) u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1848,(R (R Z5544 u36 36) u106 106),Z1848,Z1848⟩,⟨Z2793,(R Z6591 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R Z7344 u94 94),(R u65 Z233 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5093 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2131 u106 106),Z5741,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),Z6777,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,(R (R Z4294 u22 22) u86 86),(R Z7630 u116 116),Z478⟩,⟨Z1376,(R (R Z5237 u36 36) u84 84),Z1376,Z1376⟩,⟨Z2339,Z5963,Z2339,Z2339⟩,⟨(R u127 Z3252 127),(R Z6908 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R (R Z4785 u22 22) u86 86),Z7810,Z691⟩,⟨Z1516,(R (R Z5350 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6215,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3456,(R Z7057 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,Z7229,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z5003 u38 38) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1901,(R Z5571 u106 106),Z1901,Z1901⟩,⟨(R u127 Z2837 127),(R Z6703 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R Z7395 u116 116),(R u15 Z318 15)⟩,⟨Z1268,(R Z5138 u36 36),Z1268,Z1268⟩,⟨Z2154,(R (R Z5768 u36 36) u106 106),Z2154,Z2154⟩,⟨Z3116,Z6823,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z513 15),(R Z4518 u38 38),Z7655,(R u15 Z513 15)⟩,⟨Z1400,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1400,Z1400⟩,⟨(R Z2373 u38 38),(R Z6031 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3292 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4859 u36 36) u38 38),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1628 u24 24),(R (R Z5372 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6282 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7249,(R u65 Z128 65)⟩,⟨(R Z996 u24 24),(R Z5030 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5627,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u88 Z2889 88),Z6733,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z364,(R Z4074 u76 76),(R (R Z7441 u94 94) u116 116),Z364⟩,⟨(R u58 Z1297 58),(R Z5164 u38 38),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2230,(R Z5795 u38 38),Z2230,Z2230⟩,⟨(R u127 Z3163 127),Z6846,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z581,(R Z4620 u38 38),(R Z7689 u94 94),Z581⟩,⟨Z1424,(R Z5302 u84 84),Z1424,Z1424⟩,⟨(R u112 Z2493 112),(R Z6079 u70 70),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3324,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4907 u76 76),Z758,Z758⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5390 u22 22) u86 86) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2673 u36 36),Z6462,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3553,(R Z7120 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7161,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,(R (R Z5474 u38 38) u106 106),Z1797,Z1797⟩,⟨Z2753,Z6547,Z2753,Z2753⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3795,Z7322,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z5719 u38 38),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R u58 Z2984 58),Z6759,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4258 u22 22) u86 86),(R (R Z7585 u94 94) u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5205 u22 22) u84 84) u86 86),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2300,Z5830,Z2300,Z2300⟩,⟨(R Z3227 u94 94),(R Z6893 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4767,Z7746,(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),(R (R Z5335 u22 22) u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6159 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,Z7041,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7190,(R u1 Z37 1)⟩,⟨Z934,(R Z4974 u76 76),Z934,Z934⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5550 u36 36),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2802 u86 86),Z6615,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z244 u70 70),Z3848,(R (R Z7350 u94 94) u116 116),(R Z244 u70 70)⟩,⟨Z1238,Z5107,Z1238,Z1238⟩,⟨(R u58 Z2139 58),Z5751,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3061 127),Z6783,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z483,(R (R Z4312 u22 22) u86 86),(R Z7637 u94 94),Z483⟩,⟨Z1383,(R Z5245 u84 84),Z1383,Z1383⟩,⟨(R Z2343 u111 111),(R Z5987 u94 94),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3257 127),(R Z6919 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R (R (R Z4790 u22 22) u38 38) u86 86),(R Z7840 u116 116),Z696⟩,⟨(R Z1525 u22 22),(R (R (R Z5354 u22 22) u38 38) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2547 49),Z6227,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R Z7065 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7234,Z88⟩,⟨Z973,(R Z5011 u76 76),Z973,Z973⟩,⟨Z1917,Z5585,Z1917,Z1917⟩,⟨(R u127 Z2847 127),(R Z6716 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R Z7420 u116 116),(R u79 Z334 79)⟩,⟨Z1285,Z5146,Z1285,Z1285⟩,⟨Z2189,(R (R Z5773 u36 36) u106 106),Z2189,Z2189⟩,⟨(R (R Z3121 u116 116) u122 122),Z6827,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4558 u36 36),(R Z7664 u116 116),(R u15 Z524 15)⟩,⟨Z1404,(R (R Z5276 u36 36) u84 84),Z1404,Z1404⟩,⟨(R u112 Z2378 112),(R Z6039 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z6971 u70 70) u94 94),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4867 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,Z7105,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7255,Z141⟩,⟨(R Z1048 u22 22),(R (R Z5041 u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6738,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4116 u76 76),Z7448,(R Z374 u24 24)⟩,⟨(R u58 Z1301 58),(R Z5176 u106 106),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R Z2238 u111 111),(R (R Z5800 u38 38) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3175,(R Z6871 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z589,(R Z4668 u106 106),(R (R Z7694 u94 94) u116 116),Z589⟩,⟨(R Z1442 u84 84),(R (R Z5315 u22 22) u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z6091 u70 70) u116 116),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3328,(R Z6995 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4912 u38 38) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6494 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R Z7126 u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7167 u116 116),(R u65 Z23 65)⟩,⟨(R Z886 u22 22),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1808,(R Z5522 u36 36),Z1808,Z1808⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6558 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3813,Z7333,(R u1 Z199 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2090,(R Z5724 u38 38),Z2090,Z2090⟩,⟨(R u58 Z2990 58),Z6764,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4270 u22 22) u86 86),(R Z7594 u116 116),(R u65 Z450 65)⟩,⟨Z1356,(R Z5222 u84 84),Z1356,Z1356⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R (R Z6898 u70 70) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z676,(R Z4773 u84 84),Z7757,Z676⟩,⟨Z1501,(R (R Z5340 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6175,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7045,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R Z7199 u116 116),(R u1 Z41 1)⟩,⟨Z939,(R (R Z4982 u38 38) u76 76),Z939,Z939⟩,⟨Z1887,(R Z5556 u38 38),Z1887,Z1887⟩,⟨Z2806,Z6659,Z2806,Z2806⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3860,Z7357,(R (R Z270 u22 22) u38 38)⟩,⟨Z1248,Z5112,Z1248,Z1248⟩,⟨(R u58 Z2144 58),(R (R Z5755 u36 36) u38 38),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3071,(R Z6807 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z502,(R Z4393 u106 106),Z7643,Z502⟩,⟨Z1390,(R Z5257 u84 84),Z1390,Z1390⟩,⟨Z2348,Z5999,Z2348,Z2348⟩,⟨Z3264,(R Z6926 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4798 u22 22) u86 86),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5362 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6250 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z7071 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R Z7239 u94 94),(R u1 Z101 1)⟩,⟨Z980,(R (R Z5016 u36 36) u76 76),Z980,Z980⟩,⟨Z1922,Z5606,Z1922,Z1922⟩,⟨Z2855,(R Z6721 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7426,(R u79 Z343 79)⟩,⟨Z1289,(R (R Z5150 u36 36) u106 106),Z1289,Z1289⟩,⟨Z2214,(R Z5781 u36 36),Z2214,Z2214⟩,⟨(R u63 Z3127 63),(R Z6833 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4594 u38 38) u106 106),(R Z7675 u116 116),(R u79 Z555 79)⟩,⟨Z1408,(R (R Z5280 u38 38) u84 84),Z1408,Z1408⟩,⟨(R u112 Z2389 112),(R (R Z6058 u70 70) u94 94),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z6976 u70 70),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4874 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),Z6410,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3522,Z7110,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3746,Z7279,Z158⟩,⟨(R Z1072 u86 86),(R Z5050 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,(R Z5671 u36 36),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6743,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,(R Z4149 u36 36),(R Z7476 u116 116),Z406⟩,⟨Z1305,Z5192,Z1305,Z1305⟩,⟨Z2245,(R Z5806 u38 38),Z2245,Z2245⟩,⟨(R u58 Z3188 58),Z6876,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4734 u76 76) u84 84),(R (R Z7709 u94 94) u116 116),(R u15 Z620 15)⟩,⟨Z1447,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6106,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R Z6999 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4924 u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1757,(R (R Z5405 u22 22) u86 86),Z1757,Z1757⟩,⟨(R u49 Z2717 49),(R Z6511 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3577,Z7132,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7143,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4931 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z5415 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2732 113),(R Z6525 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3765,(R Z7290 u116 116),(R Z167 u36 36)⟩,⟨(R Z1150 u24 24),(R Z5062 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5707,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),Z6749,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4206 u84 84),Z7570,(R u1 Z420 1)⟩,⟨Z1317,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z5815 u38 38),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3197,(R Z6885 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4751 u84 84),(R Z7725 u94 94),(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5328 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2521 49),Z6130,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3373,(R (R Z7028 u70 70) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7177 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4966 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨Z2787,Z6571,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7340 u116 116),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2121,(R Z5736 u106 106),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6773,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,(R (R (R Z4286 u22 22) u86 86) u106 106),Z7625,Z471⟩,⟨Z1370,(R (R Z5228 u84 84) u106 106),Z1370,Z1370⟩,⟨Z2330,(R Z5955 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z6905 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R Z4779 u84 84),Z7764,Z688⟩,⟨Z1510,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6199,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3445,Z7051,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7225,(R u65 Z63 65)⟩,⟨Z961,(R (R Z4995 u76 76) u106 106),Z961,Z961⟩,⟨Z1897,(R Z5566 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6683,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R Z7385 u116 116),(R u15 Z308 15)⟩,⟨Z1264,(R Z5131 u106 106),Z1264,Z1264⟩,⟨Z2151,(R (R Z5761 u36 36) u106 106),Z2151,Z2151⟩,⟨(R u58 Z3087 58),(R Z6818 u94 94),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R Z510 u106 106),Z4470,(R Z7649 u116 116),(R Z510 u106 106)⟩,⟨Z1396,(R Z5267 u84 84),Z1396,Z1396⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6019 u116 116),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3271 63),(R (R Z6943 u70 70) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4825,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5368 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6270,Z2594,Z2594⟩,⟨Z3496,(R Z7096 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3725,(R (R Z7245 u94 94) u116 116),(R u65 Z118 65)⟩,⟨(R Z991 u24 24),(R (R Z5023 u38 38) u76 76),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1967,(R Z5617 u38 38),Z1967,Z1967⟩,⟨(R u40 Z2871 40),(R Z6729 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z354,(R Z4014 u38 38),(R Z7434 u94 94),Z354⟩,⟨Z1294,(R (R Z5158 u38 38) u106 106),Z1294,Z1294⟩,⟨Z2224,(R (R Z5789 u38 38) u106 106),Z2224,Z2224⟩,⟨(R u127 Z3153 127),Z6842,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z576,(R Z4614 u38 38),(R Z7682 u116 116),Z576⟩,⟨Z1413,(R (R Z5296 u84 84) u106 106),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R (R Z6983 u70 70) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),Z4897,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5387 u22 22) u38 38) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6450 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,Z7116,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,Z7158,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5445 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6538,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3774,(R Z7304 u116 116),(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),(R Z5072 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5716 u36 36),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u58 Z2977 58),Z6754,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4242 u84 84),(R Z7578 u94 94),(R u65 Z434 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u112 Z2285 112),Z5823,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3224 u122 122),(R (R Z6890 u70 70) u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4758 u36 36),Z7739,(R u79 Z656 79)⟩,⟨Z1492,(R (R Z5332 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6147,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7184,(R u65 Z34 65)⟩,⟨Z917,(R Z4971 u76 76),Z917,Z917⟩,⟨Z1853,(R Z5545 u36 36),Z1853,Z1853⟩,⟨Z2796,Z6595,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R Z7347 u94 94),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5104,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z5742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),Z6780,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z480,(R (R Z4302 u22 22) u86 86),(R Z7633 u94 94),Z480⟩,⟨Z1377,(R (R Z5238 u38 38) u84 84),Z1377,Z1377⟩,⟨Z2340,Z5966,Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R Z6909 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R (R Z4786 u22 22) u86 86),Z7835,Z692⟩,⟨Z1519,(R (R Z5351 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2544 49),Z6219,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7230,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5005 u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,Z5572,Z1905,Z1905⟩,⟨(R u127 Z2840 127),(R Z6713 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7411,(R u15 Z320 15)⟩,⟨Z1274,(R Z5139 u38 38),Z1274,Z1274⟩,⟨(R u58 Z2155 58),(R (R Z5769 u36 36) u106 106),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6824,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z517 15),Z4550,(R Z7657 u116 116),(R u15 Z517 15)⟩,⟨Z1401,(R (R Z5271 u36 36) u84 84),Z1401,Z1401⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6034 u70 70),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6961 u70 70),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4861 u36 36) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6283 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7102,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,Z7251,(R u65 Z129 65)⟩,⟨Z1023,(R Z5031 u76 76),Z1023,Z1023⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5654 u38 38),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u88 Z2900 88),Z6735,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4086 u38 38) u76 76),Z7444,(R u40 Z366 40)⟩,⟨(R u58 Z1298 58),Z5167,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2235,(R (R Z5796 u38 38) u106 106),Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z6857,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,(R Z4622 u106 106),(R Z7691 u94 94),Z586⟩,⟨Z1427,(R Z5312 u84 84),Z1427,Z1427⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6083 u70 70),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3325,(R (R Z6990 u70 70) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4909 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5391 u22 22) u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,Z6474,Z2700,Z2700⟩,⟨Z3555,(R Z7123 u94 94),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7163,(R u65 Z20 65)⟩,⟨Z864,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),Z864,Z864⟩,⟨Z1798,(R Z5480 u38 38),Z1798,Z1798⟩,⟨(R Z2774 u38 38),Z6551,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3799,(R Z7329 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,(R (R Z5076 u22 22) u86 86),Z1167,Z1167⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5720 u38 38),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u58 Z2987 58),Z6760,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4259 u22 22) u86 86),(R Z7586 u94 94),(R u65 Z446 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5206 u22 22) u84 84) u86 86),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2314,Z5831,Z2314,Z2314⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6895 u70 70),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4768 u22 22) u84 84) u86 86),Z7754,(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),(R (R Z5337 u22 22) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z6161,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3415,(R Z7042 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z7191 u94 94),(R u1 Z38 1)⟩,⟨Z935,(R Z4978 u76 76),Z935,Z935⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5551 u38 38),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2803 u86 86),(R Z6619 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z249,Z3849,(R Z7351 u94 94),Z249⟩,⟨Z1241,(R Z5108 u106 106),Z1241,Z1241⟩,⟨Z2140,Z5752,Z2140,Z2140⟩,⟨(R u127 Z3062 127),Z6787,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,(R Z4336 u38 38),(R Z7638 u94 94),Z484⟩,⟨Z1387,(R Z5247 u84 84),Z1387,Z1387⟩,⟨(R Z2344 u111 111),Z5990,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3259 127),(R Z6920 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z7846 u116 116),Z697⟩,⟨(R Z1526 u22 22),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2548 49),Z6234,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,Z7066,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R Z7235 u116 116),(R u1 Z89 1)⟩,⟨Z974,(R (R (R Z5012 u36 36) u38 38) u76 76),Z974,Z974⟩,⟨Z1918,(R Z5588 u36 36),Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R Z6718 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R Z7423 u94 94),(R u79 Z335 79)⟩,⟨Z1286,Z5147,Z1286,Z1286⟩,⟨Z2191,(R Z5774 u36 36),Z2191,Z2191⟩,⟨(R Z3122 u116 116),(R Z6829 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4578 u36 36),Z7665,(R u15 Z531 15)⟩,⟨Z1405,(R (R Z5277 u38 38) u84 84),Z1405,Z1405⟩,⟨Z2382,(R Z6043 u70 70),Z2382,Z2382⟩,⟨(R u127 Z3297 127),(R Z6972 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4869 u38 38) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),Z6311,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3515,(R Z7107 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z146,Z3739,(R Z7262 u116 116),Z146⟩,⟨Z1063,(R Z5042 u76 76),Z1063,Z1063⟩,⟨(R u40 Z1978 40),Z5662,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6739,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4126 u22 22) u86 86),Z7449,(R u88 Z385 88)⟩,⟨Z1302,(R Z5177 u106 106),Z1302,Z1302⟩,⟨(R Z2240 u111 111),(R (R Z5801 u38 38) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3177,Z6872,Z3177,Z3177⟩⟩,⟨⟨Z590,Z4688,(R Z7695 u94 94),Z590⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5316 u22 22) u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6095 u70 70),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3351,(R Z6996 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z764 15),(R Z4919 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1750,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1750,Z1750⟩,⟨(R u49 Z2707 49),(R Z6495 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,Z7128,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7170 u116 116),(R u65 Z24 65)⟩,⟨(R Z887 u22 22),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1809,(R Z5523 u38 38),Z1809,Z1809⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6559 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3814,Z7334,(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2104,Z5726,Z2104,Z2104⟩,⟨(R u58 Z2991 58),Z6766,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4274 u22 22) u36 36) u86 86),Z7595,(R u65 Z452 65)⟩,⟨Z1363,(R Z5223 u84 84),Z1363,Z1363⟩,⟨Z2326,Z5856,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6899 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z679,(R (R Z4774 u36 36) u84 84),Z7759,Z679⟩,⟨Z1503,(R (R Z5341 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6186,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z7047,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z7215,(R u1 Z42 1)⟩,⟨Z940,(R Z4985 u76 76),Z940,Z940⟩,⟨(R Z1892 u38 38),(R Z5558 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6663 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3861,(R Z7359 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1257,Z5114,Z1257,Z1257⟩,⟨Z2145,(R (R Z5756 u36 36) u38 38),Z2145,Z2145⟩,⟨(R u58 Z3073 58),Z6808,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4395 u106 106),Z7644,(R Z506 u76 76)⟩,⟨Z1392,(R (R Z5258 u36 36) u84 84),Z1392,Z1392⟩,⟨Z2354,Z6007,Z2354,Z2354⟩,⟨(R u63 Z3265 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4816 u36 36),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5363 u22 22) u36 36) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),Z6254,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7072,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7240 u94 94),(R u1 Z104 1)⟩,⟨Z984,(R (R Z5019 u36 36) u76 76),Z984,Z984⟩,⟨Z1923,(R (R Z5608 u36 36) u38 38),Z1923,Z1923⟩,⟨Z2859,(R Z6725 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7429,(R u79 Z344 79)⟩,⟨Z1290,(R Z5152 u36 36),Z1290,Z1290⟩,⟨Z2217,(R Z5782 u36 36),Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z6835 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4596 u38 38) u106 106),Z7676,(R u79 Z556 79)⟩,⟨Z1409,(R (R Z5282 u38 38) u84 84),Z1409,Z1409⟩,⟨(R u112 Z2390 112),(R (R Z6059 u70 70) u94 94),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,(R Z6977 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4875 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6411,Z2652,Z2652⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3747,(R Z7280 u116 116),(R Z163 u36 36)⟩,⟨(R Z1074 u86 86),(R Z5054 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,(R Z5679 u38 38),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6744,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4184,(R Z7480 u116 116),(R u1 Z408 1)⟩,⟨(R u58 Z1306 58),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2246,(R Z5808 u38 38),Z2246,Z2246⟩,⟨(R u58 Z3190 58),(R Z6878 u116 116),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7719 u94 94),(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5321 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6111,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R (R Z7006 u70 70) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4926 u76 76) u84 84),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1759 u106 106),(R (R Z5406 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2718 49),(R Z6515 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,Z7133,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37230 ok37230)
