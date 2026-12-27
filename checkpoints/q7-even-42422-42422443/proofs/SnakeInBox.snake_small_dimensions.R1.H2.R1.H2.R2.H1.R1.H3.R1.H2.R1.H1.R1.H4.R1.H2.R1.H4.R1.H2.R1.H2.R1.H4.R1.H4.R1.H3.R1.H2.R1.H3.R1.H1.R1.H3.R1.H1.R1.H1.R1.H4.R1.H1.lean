import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s28897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 3691372583) (lf 8855364976076177129488) (lf 3691372583) (lf 3691372583)) (node (lf 128106595131529) (lf 9298023806540972556346) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255283307) (lf 107762072190996) (lf 8255283307) (lf 8255283307))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 92484965266054652776169490) (lf 105558753935384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192721) (lf 113263388557390) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 14093533244) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 112162266964020) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 9297996768450533867548) (lf 66524279136281) (lf 66524279136281)) (node (lf 5704851481) (lf 1062924286098661384) (lf 5704851481) (lf 5704851481)) (node (lf 114852675792889672658419804) (lf 945857082321141816) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 1135039058432458864) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 7600923348458071916596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942183) (lf 666607515668217864) (lf 942183) (lf 942183)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 162734700544008) (lf 9298239956233342550032) (lf 162734700544008) (lf 162734700544008)) (node (lf 129207314784459) (lf 900825486644019264) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639371844329750628) (lf 9002839851673342902292) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 117661435084824) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 1135026966556016730) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 14093533264) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 102265520816186) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417590) (lf 981896879422521372) (lf 12886417590) (lf 12886417590)) (node (lf 138003542139091) (lf 12348547128) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204256988) (lf 1098999263142838332) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 720662262378037388) (lf 7379400270195359711248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342661) (lf 927840484922605620) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 134149546344456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (node (lf 1941675) (lf 864786790262095896) (lf 1941675) (lf 1941675)) (node (lf 121509793800333) (lf 1080969471202164800) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 107763280150566) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537246853) (lf 89619862323216) (lf 10537246853) (lf 10537246853)) (node (lf 134152768102578) (lf 1080981565829988376) (lf 134152768102578) (lf 134152768102578)) (node (lf 6241820693) (lf 117654187327572) (lf 6241820693) (lf 6241820693)) (node (lf 8121147479) (lf 909818389160493094) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 109962102308936) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 981870487116922908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51133398294557) (lf 1044928579018416170) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 8560235114981610897478) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 9297969740255699828752) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 7084387493895012302902) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 7748524298456525225992) (lf 7047274567) (lf 7047274567)) (lf 3522863))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 864791188308672536) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717199) (lf 981894675970031688) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 127555295051826) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 13087211544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 7379508363183486566428) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 119854821277786) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 891813885987225656) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378259) (lf 131952334995540) (lf 1946378259) (lf 1946378259)) (node (lf 11658900736126696767540) (lf 95663954755630) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1135028616763637916) (lf 1044943972181205062) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249050865)) (node (node (lf 6509830169) (lf 918844284810625040) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 927841585239539766) (lf 7047028807) (lf 7047028807)) (node (lf 7584161893) (lf 107761535320076) (lf 7584161893) (lf 7584161893)) (lf 3350935)))) (node (node (node (node (lf 90119) (lf 3195211) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 79171280338960) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 1135019268766662714) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 127553281785876) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 100617462112403) (lf 1135012667535654936) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396716473473078722576) (lf 113263388852302) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846332147) (lf 16375513148) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 864776896805077020) (lf 3825639449) (lf 3825639449)) (node (lf 8120967193) (lf 882782499154460684) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792886373586534460) (lf 9002956965054864048184) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 819734300642705424) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 864790092555223092) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349)) (lf 3457297))) (node (node (node (lf 1089541) (lf 3227987) (lf 1089541) (lf 1089541)) (node (lf 32438747488267) (lf 864776894657298456) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416439435) (lf 112163071721536) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057873101) (lf 7748515297854340235284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1206973497100812292) (lf 89619861536784) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325524299827) (lf 138552156323864) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820755) (lf 131955086524528) (lf 6241820755) (lf 6241820755)) (node (lf 112434528969722038816768052) (lf 16375513168) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371656237074) (lf 102265521111098) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 67624059232307) (lf 927827290783072284) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407855819) (lf 13288333382) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 1044942872669454404) (lf 1007711) (lf 1007711))) (node (node (lf 990879889489035404) (lf 702640713149677584) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 918844288368394372) (lf 981883680853753908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258181) (lf 8560054936911655288840) (lf 7047258181) (lf 7047258181)) (lf 3375401))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 95665565057048) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 9298239982621621616704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 120957419880486) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 98966985670680) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 119854821228568) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 131948912312404) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 7453313361573549899818) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 13691543648) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 85769960816668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 101161445752888) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 1099008059235991632) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 819734305072136208) (lf 1826971) (lf 1826971)) (node (lf 127008023044231) (lf 7600923349557583544374) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 1044909887320621064) (lf 16577798375) (lf 16577798375)) (lf 3309875))) (node (node (node (lf 1677860873) (lf 3285391) (lf 1677860873) (lf 1677860873)) (node (lf 131403384938639) (lf 100062001020952) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998050958) (lf 963880277863219272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242064) (lf 108863999754296) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035172900632860393480) (lf 864780749122306076) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 8855247889082935050268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 1135039055815114848) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 1062950674377441336) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 117658683703382) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 981880382721572910) (lf 516151) (lf 516151)) (node (lf 794719) (lf 1062960569982378058) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 10805813393) (lf 900799096754339856) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 100063611879478) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 747674507984289804) (lf 8121032777) (lf 8121032777)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 963849491537641488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694914) (lf 102262635233338) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 6789203541226405904404) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 963880277192015896) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 13690994772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 981884785264377910) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 918844285615931420) (lf 8120705081) (lf 8120705081)) (node (lf 12691900401952093700120) (lf 1044912086343999500) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 141304224719085) (lf 1098986069003108412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736230924) (lf 927820693310210064) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 900818887963639860) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 981870486713761816) (lf 12550791339) (lf 12550791339)) (node (lf 8634058123378647646346) (lf 927847084408291392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057823949) (lf 1098959680724140052) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731940491) (lf 837759150552727568) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864341) (lf 113257751363608) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995625029) (lf 1080977167783460942) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461493) (lf 134155183489116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626131) (lf 927847087293972544) (lf 99516339626131) (lf 99516339626131)) (node (lf 67623924949035) (lf 963856087936303132) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 14764728412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 9002956971651933814852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 783705508053106704) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 1135006070466052148) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 7231952413996934955016) (lf 15906709733) (lf 15906709733)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 112162266054680) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097415308) (lf 112163608592456) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 101166478721066) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 13691543576) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 138546787385368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 138546787582036) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 1044928579018293290) (lf 8121131113) (lf 8121131113))) (node (node (lf 963870385950048390) (lf 113260637093966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064504349) (lf 9297969756748374245422) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 909834883244310596) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067553)) (node (node (lf 8191210140627507527822) (lf 9297996761853464100880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 9298023804341949300790) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 9003056017858387312648) (lf 16040911015) (lf 16040911015)) (lf 3424567))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 1974447) (lf 864793387331960856) (lf 1974447) (lf 1974447)) (node (lf 62127843434569) (lf 8855419050058031251528) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194349) (lf 120958627840056) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 9297978754052024352796) (lf 3825655861) (lf 3825655861)) (node (lf 6510272537) (lf 120959097626716) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 119857706958938) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9297978767246163886132) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 1062970465587028060) (lf 1827035) (lf 1827035)) (lf 3285391)) (node (node (lf 1335331) (lf 112159850397712) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 100063611977782) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 76971183144972) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 7046897703) (lf 1080943082923098128) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 918844288031850560) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 828743700665794580) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 109959216431128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120410953375891) (lf 117661435166806) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 127556637229126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 1135007172595253302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 900805693824106524) (lf 105565532897460) (lf 105565532897460)) (node (lf 104575551798932480008470554) (lf 945837291984273428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975724) (lf 115454224498748) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521223348365) (lf 1080943082922508304) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 112162266316852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 115457848393736) (lf 1925315) (lf 1925315)) (lf 3391773))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 1134992876326060056) (lf 15772115115) (lf 15772115115)) (node (lf 112713566560397) (lf 1135012667535818816) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 93469628776486) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940485) (lf 963859940119330832) (lf 9731940485) (lf 9731940485)) (node (lf 134702591025331) (lf 131948912214040) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 113257751511118) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615604) (lf 6789167522324991524902) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 98966516703378) (lf 105564055797824) (lf 98966516703378) (lf 98966516703378)) (node (lf 102816351084699) (lf 85769960718364) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 801731999512805414) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 8560199086184591867974) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 7600869285471334072336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 1080962874132398132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 891787497708158984) (lf 15906676933) (lf 15906676933)) (lf 3359023))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 1080962874132037656) (lf 11745452199) (lf 11745452199)) (node (lf 100949364644900102929432590) (lf 8043708267617806041160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 127554758180906) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 10939531288) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 783712102706954268) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1135024762163822678) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 9002839868166017318962) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3825410069) (lf 117658683621460) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311925) (lf 864786794020339758) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053652125) (lf 1062957271447494724) (lf 139103053652125) (lf 139103053652125)) (lf 8658034753)) (node (node (lf 4362346525) (lf 864770298930003984) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 900819989085880374) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 93467883945996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803))) (node (node (node (lf 900799099506311300) (lf 3195253) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974417) (lf 1135009369000722456) (lf 1974417) (lf 1974417)) (node (lf 62127843434513) (lf 1135017065582428232) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248952553) (lf 13153894460) (lf 17248952553) (lf 17248952553))) (node (node (lf 720655664502898824) (lf 1134996726765027356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 837755298235498524) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256201) (lf 909801897895477256) (lf 6510256201) (lf 6510256201)) (node (lf 68727329366109) (lf 9002893914660080746552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 10939727968) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 8855274923874838855732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095471648) (lf 630578718649188360) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211529)) (node (node (lf 1368227) (lf 1135019265948090384) (lf 1368227) (lf 1368227)) (node (lf 7047028745) (lf 864793388674187322) (lf 7047028745) (lf 7047028745)) (node (lf 131957033582792) (lf 91269397528596) (lf 131957033582792) (lf 131957033582792)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 3154436103) (lf 927820696129224720) (lf 3154436103) (lf 3154436103)) (node (lf 127556839325892) (lf 9298059835337991585850) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742795) (lf 9932767252) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 105559559241752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078771784) (lf 963883583645859918) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8255332403) (lf 14764703804) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422740499) (lf 98966986031156) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 7379562406379015110684) (lf 4362543157) (lf 4362543157)) (node (lf 8120868889) (lf 9396019212) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419772) (lf 1044936275599687736) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 138549404860536) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 864790090139303988) (lf 565315) (lf 565315)) (node (lf 942187) (lf 666607517010395144) (lf 942187) (lf 942187)) (lf 3375377))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 1333122668064718856) (lf 783712100156669976) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 120410282221707) (lf 9298059838636526469184) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441600868458) (lf 882786895388966932) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 13690994712) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771729391762) (lf 131955086458976) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 14764703824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 981886984287633466) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417588) (lf 112160655802396) (lf 12886417588) (lf 12886417588)) (node (lf 121510733439131) (lf 12819300408) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 1099005860212703292) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 7600761199080276983824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 927840485727911988) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069)) (lf 3473695))) (node (node (node (lf 882786900221427845) (lf 3277149) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15906201741) (lf 95663149137944) (lf 15906201741) (lf 15906201741)) (node (lf 130305886822541) (lf 105561170116672) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 111061815083046) (lf 1957999) (lf 1957999))) (node (node (lf 13758472325) (lf 1134996725959720976) (lf 13758472325) (lf 13758472325)) (node (lf 1098979476296319124) (lf 117655797940248) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7852433477) (lf 117655797940308) (lf 7852433477) (lf 7852433477)) (node (lf 8121147447) (lf 990883183661121574) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 113263389204558) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 8855419025868775440412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605853) (lf 1062942977796333610) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 9003056051943247773766) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 7084369458605781860368) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 8855274924974350483510) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 9002902895471056437256) (lf 7047274535) (lf 7047274535)) (lf 3162419))) (node (node (node (lf 1140924423) (lf 3260781) (lf 1140924423) (lf 1140924423)) (node (lf 16040452239) (lf 112162400288792) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 109957605916744) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 134152364916786) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1187857) (lf 138549404860440) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 918833290499489820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 1135026961187078234) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 909828284765143096) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 10939727956) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 95665565368366) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1135028616763637916) (lf 1062958370959122502) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249050817)) (node (node (lf 4362346513) (lf 7600959357463881646096) (lf 4362346513) (lf 4362346513)) (node (lf 4899528713) (lf 8855364996966898057270) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642313) (lf 9395896332) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 127005338427527) (lf 1080943082922999824) (lf 127005338427527) (lf 127005338427527)) (node (lf 127556839325832) (lf 1135009369000935482) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846266603) (lf 129752305074196) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 133602945179827) (lf 112163608395800) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 1135020369486250062) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 108864805060676) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 8855301932278463594524) (lf 8120639541) (lf 8120639541)) (node (lf 8120770585) (lf 909804096918732812) (lf 8120770585) (lf 8120770585)) (node (lf 139105067245805) (lf 9003002001051137835064) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 864770297587499024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 97865662087176) (lf 1990885) (lf 1990885)) (lf 3490065))) (node (node (node (lf 872488965) (lf 3277139) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 900805692213133336) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8634058124478226456770) (lf 112163071918144) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175177963) (lf 8117450179329202356244) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930122) (lf 734172510832263184) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64324987412501) (lf 113255335444504) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933445) (lf 1135039061183922288) (lf 5704933445) (lf 5704933445)) (node (lf 112434676543674628493180980) (lf 127557442535506) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840614172431630340) (lf 1135009371618508858) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 927827291588378652) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 13556768842) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 1062957271447371844) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 8855139796094808195088) (lf 270363) (lf 270363)) (node (lf 8412634141899923931268) (lf 98962489638964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 801715505831755784) (lf 7852630117) (lf 7852630117)) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 819754091852234776) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 1135012667536113728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 127554489745446) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 100066497314840) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 1135026961187029016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995510293) (lf 8053850196) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 828755795293700138) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 131955086876784) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 1134992876326617116) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 107758515421244) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 9003002015344788996178) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 9297978747454954586128) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 864791189650931766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 1062924286098538504) (lf 15638257863) (lf 15638257863)) (lf 3326259))) (node (node (node (lf 4899086345) (lf 3375473) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 1080963973643681816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 8855401035659521736776) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 111063023042616) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728588) (lf 112161126055964) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653868811560468630) (lf 9297969746852769595420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167513) (lf 138546787582048) (lf 5839167513) (lf 5839167513)) (node (lf 16846315739) (lf 1098979471933276216) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 117660831187030) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 95665565466670) (lf 516143) (lf 516143)) (node (lf 778331) (lf 1044950569250971730) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 12953329821) (lf 8855337954478412857360) (lf 12953329821) (lf 12953329821)) (node (lf 44535120437257) (lf 8855401025763917086774) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 765688906493804556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 963849493148254224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 1135009369001033786) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 801722101559345172) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 981894675969933336) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 131955086458964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 129755526299716) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 100066497658934) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 7600959364060951412764) (lf 66524816023577) (lf 66524816023577)) (node (lf 12691900407449786056728) (lf 1062926485121916940) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 141304224719069) (lf 108857020432444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 79170474541072) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 8855337974269622157364) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 108860778528776) (lf 1892547) (lf 1892547)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 85768349646872) (lf 11745452171) (lf 11745452171)) (node (lf 8634058124478159274122) (lf 9298086860234290741312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 8117513229723985657876) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 864780748316999696) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299797) (lf 117653516222488) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045651) (lf 113257751412814) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754148) (lf 129757942218856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 99516339626117) (lf 105564055699520) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665770) (lf 981870486714220572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 15570108511) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8560280149878373056580) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 7084360451406527102992) (lf 778267) (lf 778267)) (node (lf 98531217821735768226848834) (lf 963869282746941492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 7305739390291907379208) (lf 16443580645) (lf 16443580645)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 98961684070424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 1080976074177642568) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 11408998442) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 13691805720) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957927) (lf 131949449314328) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151175) (lf 981902372954128470) (lf 5839151175) (lf 5839151175)) (node (lf 66528306077753) (lf 828760191998033970) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910037) (lf 113260637192270) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 6863008546213539004462) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 945863680263340100) (lf 139103053766861) (lf 139103053766861)) (lf 8658067521)) (node (node (lf 1318945) (lf 7379562399781945344016) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 7600959378354602573878) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 81373255860236) (lf 16577781959) (lf 16577781959)) (lf 3473719))) (node (node (node (lf 110510650499205) (lf 3506545) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174817455) (lf 112162668757016) (lf 16174817455) (lf 16174817455)) (node (lf 44535523123217) (lf 981894677983346760) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194345) (lf 127555697705016) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 89620667432988) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 7084387479601361141788) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120885321) (lf 9127583752) (lf 8120885321) (lf 8120885321)) (node (lf 16846119099) (lf 8117450199120411656248) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1080983768276009050) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 7084387492795500675124) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 1062977062656868447) (lf 1827031) (lf 1827031)) (lf 3293443)) (node (node (lf 319523) (lf 112159850496016) (lf 319523) (lf 319523)) (node (lf 7047094345) (lf 1080963974181027894) (lf 7047094345) (lf 7047094345)) (node (lf 131957033582820) (lf 891789697402585100) (lf 131957033582820) (lf 131957033582820)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 7046750217) (lf 79172891050000) (lf 7046750217) (lf 7046750217)) (node (lf 120410416455883) (lf 7600959383852160712768) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 7748461254658811691028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 1135017065582231576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605092909203) (lf 1080981572004216918) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 134153707094086) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 864793393975787578) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 8855337961075482624028) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608357357961242) (lf 990873288258060308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 120952453726268) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 79172890460176) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 112162266415156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 120955406614536) (lf 1925283) (lf 1925283)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 810743593928343576) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629963) (lf 963875879816708160) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484325) (lf 97867675353126) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 981874338628845584) (lf 10537279629) (lf 10537279629)) (node (lf 134702322573461) (lf 8053751832) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 1135020364117311566) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 7453250308979743342630) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 1080969474624847936) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109995) (lf 1134992876326518812) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 1044926379995160614) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 945864778902536262) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 810727103401459728) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 98964100350004) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 74772159889416) (lf 16443547845) (lf 16443547845)) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 98964099989528) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644899552838074382) (lf 927851480844189768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 101167015591986) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 13087014936) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 6715425576528734748700) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1080981566367072342) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 97861904072754) (lf 2056315) (lf 2056315))) (node (node (lf 3825410057) (lf 119857706909780) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311901) (lf 900815589428756526) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944780) (lf 909835982755938374) (lf 138553297944780) (lf 138553297944780)) (lf 8657969249)) (node (node (lf 6509830173) (lf 864770299735310352) (lf 6509830173) (lf 6509830173)) (node (lf 5436416071) (lf 112162400534582) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 97865930522636) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 109960357789828) (lf 3277173) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281660560) (lf 900825483422728216) (lf 131954281660560) (lf 131954281660560)) (node (lf 62128917192777) (lf 1080973869785677896) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837160) (lf 13288128572) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 95668451049518) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 837755299040804892) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967253) (lf 945830694914506760) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366077) (lf 891813886658396216) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 13087211616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 9297996781644673400884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 630578719991365640) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 1400995) (lf 927820693713305616) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 864793389479493690) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033566408) (lf 97866467393556) (lf 131957033566408) (lf 131957033566408)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 9298086833846011674640) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 112162668970042) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742763) (lf 115458653700116) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 1080969471201902616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396644407632502259728) (lf 113263388655694) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7718199347) (lf 15570108476) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 1080962877555081268) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 7600923335263932383260) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967241) (lf 765688908842614796) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672658288700) (lf 1098979471933440056) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 864790090944610356) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145))) (node (node (node (lf 1335443) (lf 3162451) (lf 1335443) (lf 1335443)) (node (lf 162734700691464) (lf 810733698323546136) (lf 162734700691464) (lf 162734700691464)) (node (lf 129206375243915) (lf 927853686309896256) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441399517284) (lf 81369229656084) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 15944059559947) (lf 105564055560256) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864371) (lf 131955086458904) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 13691191392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 15570108496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83417800140907063963435012) (lf 102265520914490) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 112160655999004) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 778300) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 891820483728162884) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489084556) (lf 702640712344371216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 8855364995867386429492) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 8560036922513145774088) (lf 7315726437) (lf 7315726437)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 1941645) (lf 963865983540641816) (lf 1941645) (lf 1941645)) (node (lf 130306960629901) (lf 1135012667535917120) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 11140726822) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758603405) (lf 89620666875928) (lf 13758603405) (lf 13758603405)) (node (lf 134152566751380) (lf 1135024762163740696) (lf 134152566751380) (lf 134152566751380)) (node (lf 5704818709) (lf 119853210615892) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 828755793951522858) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 13691543636) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 9298140883638609985564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 1044932977064927282) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 1044950569250865232) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 819734302656217104) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 837769594302578742) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 909801896888844296) (lf 6912794663) (lf 6912794663)) (lf 3227955))) (node (node (node (lf 1677795335) (lf 3309933) (lf 1677795335) (lf 1677795335)) (node (lf 96218744414351) (lf 927841584031383576) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998051014) (lf 109959216529480) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 12348522552) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 810733700471226396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 9298239996915272777818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 101160438956088) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 13087211604) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 963865984212058158) (lf 532543) (lf 532543)) (node (lf 138553297830044) (lf 990902975072010314) (lf 138553297830044) (lf 138553297830044)) (lf 17248952513)) (node (node (lf 6509830161) (lf 900799095949033488) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 927841586850152502) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 127552744914956) (lf 8121098345) (lf 8121098345)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3260747) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 79172890951696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127556839309448) (lf 963872581281824826) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726091) (lf 134150351650836) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 133603213615283) (lf 927851479636181016) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618231379) (lf 117661435084884) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 13153992772) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 112162401181750) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 864776898415689756) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900407449786155080) (lf 945832893937762316) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139105067245789) (lf 8707908139066776682552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 900799095143333904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 918844287226544180) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131)) (lf 3522833))) (node (node (node (lf 1409359877) (lf 3293523) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 112160655245336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043708269824413548682) (lf 927847082797678656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484331) (lf 9002893894868871446548) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094170578948) (lf 810737552788455440) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538930286613) (lf 113256140750872) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852433491) (lf 138552156323960) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187076642734132) (lf 134154512400466) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371454885892) (lf 900825489529700416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67624059232299) (lf 8855364982673246896156) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 778320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 1098986069003206724) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 702640714760290320) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 1080962874132299828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 8560090965708674318344) (lf 7315693637) (lf 7315693637)) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 864790088797028376) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 927853686846767176) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 129753513033766) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 102265520603160) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 131948912312344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045589) (lf 138546787385428) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 8560118005998136262698) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 13691543672) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 9298239962830412316700) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861204) (lf 127550328922172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067577) (lf 9003056064037875679324) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 7084387473004291375120) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 864791190456238134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1098953083654373384) (lf 15638257831) (lf 15638257831)) (lf 3375413))) (node (node (node (lf 4899151881) (lf 3408241) (lf 4899151881) (lf 4899151881)) (node (lf 1581231) (lf 100063611633688) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 963880279473832008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188991568) (lf 12348686392) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389081661512728584) (lf 927831143905607708) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1515577) (lf 7084369465202851627036) (lf 1515577) (lf 1515577)) (node (lf 6510272585) (lf 1135039055815180400) (lf 6510272585) (lf 6510272585)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 1080981569252753494) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 7084369478396991160372) (lf 1581247) (lf 1581247)) (node (lf 778327) (lf 1062964968028889170) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 12953329809) (lf 900799098364952592) (lf 12953329809) (lf 12953329809)) (node (lf 7047028805) (lf 981884780768084022) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 801717703512834060) (lf 132506789404873) (lf 132506789404873)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 981863890047156240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 9298239979323086733370) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 828743699323617300) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 109957605818392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438020456222074355730) (lf 13691191380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 134153572876356) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 900805693018800156) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 9932890132) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1044943972181000252) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230805) (lf 963849490866044944) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910847266882) (lf 9298059832039456702516) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892515) (lf 111059801817096) (lf 1892515) (lf 1892515)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3227993) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1080949679992307736) (lf 15772016811) (lf 15772016811)) (node (lf 121509793849541) (lf 105559559405632) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 9002956945263654748180) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479093899) (lf 112161125957648) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950966136882) (lf 119852807913496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995624981) (lf 981897974907617358) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980596) (lf 134155988795496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 963875884313002048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 85768350105628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 15838576735) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 9003002007648207601732) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 7379508356586416799760) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 9298122882434240004148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 828737103596027912) (lf 15638241477) (lf 15638241477)) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 963869282075574296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523139655) (lf 112163608789064) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 111062083518506) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 13086916632) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 138546787581976) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839052823) (lf 1080981565830070358) (lf 5839052823) (lf 5839052823)) (node (lf 8121131065) (lf 7231952437086679138354) (lf 8121131065) (lf 8121131065))) (node (node (lf 2214797333) (lf 1080977171206242382) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 7084387489496965791790) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733389981) (lf 990899676537126980) (lf 121510733389981) (lf 121510733389981)) (lf 8658034801)) (node (node (lf 2214830105) (lf 918839886764048400) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453701) (lf 900819987475267638) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 666609716033650700) (lf 16577781927) (lf 16577781927)) (lf 3522871))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 79174032212100) (lf 79174032212100)) (node (lf 1581201) (lf 102260219002904) (lf 1581201) (lf 1581201)) (node (lf 62128917192783) (lf 1080973869248675912) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177961) (lf 129754720993336) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715085) (lf 1080953531236483100) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 7379535384781250838556) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839069209) (lf 882780300131205128) (lf 5839069209) (lf 5839069209)) (node (lf 9298289549712696230074) (lf 8560172056890246201400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 1135026963804553306) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 7379535397975390371892) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 5460866824533992112136) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 352291) (lf 1080976070419546128) (lf 352291) (lf 352291)) (node (lf 5436416009) (lf 7379562422871689527354) (lf 5436416009) (lf 5436416009)) (node (lf 1080992019110461640) (lf 990868890010124300) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 7046897673) (lf 1134986279256850448) (lf 7046897673) (lf 7046897673)) (node (lf 129206509478091) (lf 900825485033406528) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 8560117993903508357140) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 113263388508184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361344659) (lf 117661435363414) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867093) (lf 13556645962) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 112162669617210) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532897460) (lf 9298059818845317169180) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608357357895706) (lf 1044916484390510612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 127550328799292) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682637) (lf 6862891436130552741904) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 1080976072835465268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 127552476479496) (lf 1990851) (lf 1990851)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 819750793317302296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 963875881427320896) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 101166210285606) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 89619862126608) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025301) (lf 138546787287064) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820741) (lf 1080977168320561230) (lf 6241820741) (lf 6241820741)) (node (lf 138554908639412) (lf 801731998506172454) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 810733704834072708) (lf 105564055994432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109979) (lf 963856088607408156) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555816989) (lf 828755794152849450) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 1044943972181082182) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 810727104206766096) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 1135006070466150452) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008067021611204) (lf 990866690986704904) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 1135006070465789976) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 8855365006862502707272) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 11945869362) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 131952334995480) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 6862999529118679597084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 1135024762164019286) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 1098976173398392882) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 10939531348) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 900815591039369262) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510666272924) (lf 945864779774967878) (lf 121510666272924) (lf 121510666272924)) (lf 8657969217)) (node (node (lf 2214797329) (lf 864770301345923088) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874311) (lf 1080976072969682998) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161895) (lf 101164465455116) (lf 7584161895) (lf 7584161895)) (lf 3309885))) (node (node (node (lf 109960827576454) (lf 3309941) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 112163071459352) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 9298239987019668127816) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 13556596796) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 95668451344430) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 8855274910680699322396) (lf 3825655833) (lf 3825655833)) (node (lf 6510256153) (lf 990866691188293640) (lf 6510256153) (lf 6510256153)) (node (lf 68727329235005) (lf 8560181064089500958776) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 138549404860512) (lf 1286173) (lf 1286173)) (node (lf 12953526433) (lf 7379562419573154644020) (lf 12953526433) (lf 12953526433)) (node (lf 942181) (lf 8117197971152999383048) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 1466531) (lf 8043708236831480463376) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 8855301948771138011194) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 101165002326036) (lf 1925227) (lf 1925227)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 981863889644453904) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044945627757707400) (lf 112162669264954) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 120956211920916) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 105561169854488) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396716465226540187664) (lf 1080977173957705806) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577896691) (lf 15838576700) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1135006073083625524) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 864776895999770652) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510157849) (lf 860288693293219852) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672121417788) (lf 8117513249515194957880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 810727101253746704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 8855301945472603127860) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (lf 3440913))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 837755296490422296) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 112163071623232) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868452) (lf 1098959680723976212) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9887580933094851559428) (lf 13691543619) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834773) (lf 13691191320) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 138552156323936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582258228) (lf 15838576720) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980732527781374738436) (lf 1080966176089964602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 1135019266753396764) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 13154115652) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 8560181070686570725444) (lf 1007727) (lf 1007727))) (node (node (lf 990878240020267148) (lf 8043483056850111528976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026932878649893058) (lf 963869282075836468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852597349) (lf 765686708812726280) (lf 7852597349) (lf 7852597349)) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 15839084684) (lf 95663954444312) (lf 15839084684) (lf 15839084684)) (node (lf 1062970472097464516) (lf 1080969471739166784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 115459861659686) (lf 7584210991) (lf 7584210991))) (node (node (lf 7526974222789667537028) (lf 95668450738200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152768102548) (lf 119853210615832) (lf 134152768102548) (lf 134152768102548)) (node (lf 7852433429) (lf 1135026961187029076) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 7231952432688632627242) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 119860458971226) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1080949679992864796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555767837) (lf 909832140437930040) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 1099005860212703312) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 819734303461523472) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 918839889314185270) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 945830694042075144) (lf 16040927463) (lf 16040927463)) (lf 3277107))) (node (node (node (lf 1140924421) (lf 3342701) (lf 1140924421) (lf 1140924421)) (node (lf 131403384971431) (lf 100061195714584) (lf 131403384971431) (lf 131403384971431)) (node (lf 999912930287337614) (lf 1135017065582329928) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312605488510992464) (lf 107764488110136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361882121) (lf 837759151358033948) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 810733701276532764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 131949449314400) (lf 6510272597) (lf 6510272597)) (node (lf 16980599003) (lf 1044936275599523896) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 138549404860500) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 963865985822670894) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 1044946171204460618) (lf 1826911) (lf 1826911)) (lf 141304157569216)) (node (node (lf 6510092321) (lf 8043681215233716191248) (lf 6510092321) (lf 6510092321)) (node (lf 5436416069) (lf 100062001266742) (lf 5436416069) (lf 5436416069)) (node (lf 7584161865) (lf 129751768203276) (lf 7584161865) (lf 7584161865)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1134986279256752144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 981886979791339578) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7231871355800711905300) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 109956800512024) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222141603906) (lf 119860458373204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 115461874925636) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 100066497560630) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 9298023790048298139676) (lf 4362543129) (lf 4362543129)) (node (lf 12691792315561036808216) (lf 990868890211549196) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 139105067180253) (lf 990899676335603772) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663780156267462668) (lf 112159849906192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 7600959377255090946100) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9127297032) (lf 1925351) (lf 1925351)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3342675) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 85767544340504) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 8855365002464456196160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 990873288056635412) (lf 15906726093) (lf 15906726093))) (node (node (lf 1206980094371930116) (lf 819744752043212816) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64325524332597) (lf 1080977167783411736) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704933397) (lf 113256140800078) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576181) (lf 127558113624156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840616371656237060) (lf 112163072270400) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 32439015923739) (lf 9298086840443081441308) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 14093639762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 8117513256112264724548) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 9297861653864642740240) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 98964100251700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 828737102253850632) (lf 7852564549) (lf 7852564549)) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 900818886352863256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 112163608494152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 134151559610406) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 105564055535640) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 8053850136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 131949449314388) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 8707691958588081111082) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 138552156643452) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 1134992876326813724) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839366271999406669852) (lf 891820484734795844) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067569)) (node (node (lf 1564815) (lf 837748701165731856) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 864791192066850870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 8560235080896750436360) (lf 16040911047) (lf 16040911047)) (lf 3359031))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433745) (lf 1135007169977434136) (lf 1433745) (lf 1433745)) (node (lf 53331750412361) (lf 981894676372734024) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107241) (lf 115461069619256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956877) (lf 89620667334684) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 819740899725983772) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967255) (lf 12818571324) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 882806687403638840) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 1135024764781297750) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 819754096281436212) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 1044956066809110620) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 105563922071696) (lf 927853683088670736) (lf 105563922071696) (lf 105563922071696)) (node (lf 4899512329) (lf 1080963973644025910) (lf 4899512329) (lf 4899512329)) (node (lf 132506789388489) (lf 828739302619283468) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 9298140877041540218896) (lf 3825524745) (lf 3825524745)) (node (lf 12175328519691862294538) (lf 1135009369001230394) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 7231952420594004721684) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 1080973869248479256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 138552156323924) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 13288210502) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 100066497855542) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 8043681221830785957916) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 111056043720764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 79171279847440) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868501719538221060) (lf 927853685504589876) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990891) (lf 9127460872) (lf 1990891) (lf 1990891)) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3277145) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 85769960259608) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871749) (lf 105561170018368) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980517101) (lf 9003001981259928535060) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758472331) (lf 927831143100301328) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 6443139096) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 1080977167783559246) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754100) (lf 134156257230956) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 1080949679992766492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 16375513183) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 9003056050843736145988) (lf 2105583) (lf 2105583))) (node (node (lf 778263) (lf 918833289694183440) (lf 778263) (lf 778263)) (node (lf 98531217785703672605851654) (lf 981883681256456244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 98962489376792) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 1135019269706186824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 11409162282) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 119857706909720) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 117655798022230) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 828760193340211250) (lf 8121032761) (lf 8121032761))) (node (node (lf 1677893641) (lf 1135020366734786638) (lf 1677893641) (lf 1677893641)) (node (lf 35738221977629) (lf 8855274920576303972398) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766813) (lf 1044942872669577284) (lf 139103053766813) (lf 139103053766813)) (lf 8658034785)) (node (node (lf 2214830097) (lf 7600923328666862616592) (lf 2214830097) (lf 2214830097)) (node (lf 4899528773) (lf 8855337975369133785142) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 91268860657676) (lf 15503777959) (lf 15503777959)) (lf 3359035))) (node (node (node (lf 900799099506311300) (lf 3178869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974465) (lf 102262634922008) (lf 1974465) (lf 1974465)) (node (lf 53331750412305) (lf 109959216627784) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248952557) (lf 134152767569976) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715081) (lf 89620667629596) (lf 10805715081) (lf 10805715081)) (node (lf 4362543159) (lf 918836589034422300) (lf 4362543159) (lf 4362543159)) (node (lf 8120885273) (lf 891787499385962504) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 131952334995552) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 837768493180338228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321745) (lf 76974940848136) (lf 6510321745) (lf 6510321745)) (lf 3326211)) (node (node (lf 417827) (lf 112159850692624) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 7600923351756606799930) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 1044912086343876620) (lf 128108541542600) (lf 128108541542600)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 162734700691494) (lf 1080943083460100112) (lf 162734700691494) (lf 162734700691494)) (node (lf 113813212455051) (lf 8855337980866691924032) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408036) (lf 8707691946493453205524) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 13690896408) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 119860458422362) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 127556905664586) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 927843788759089210) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630964) (lf 112160655704092) (lf 12416630964) (lf 12416630964)) (node (lf 121510733439179) (lf 1062930883168428052) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054703836) (lf 134148203872316) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572181645) (lf 7084252365015470014480) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 1135019268364009524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 129751499767816) (lf 1990819) (lf 1990819)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 1400973) (lf 837765192095219736) (lf 1400973) (lf 1400973)) (node (lf 130306960629957) (lf 981890278326222912) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 11140562982) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 1080953530431176720) (lf 13758505101) (lf 13758505101)) (node (lf 101167217918100) (lf 117654187327512) (lf 101167217918100) (lf 101167217918100)) (node (lf 7852499029) (lf 9298239990318203011150) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 98966516703364) (lf 1135012670153392192) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260044443) (lf 963856090218020892) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605909) (lf 860288695306485802) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 1098987168514834502) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 8855247882485865283600) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 9298239976024551850036) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 1044909887320457224) (lf 1892455) (lf 1892455)) (lf 3506479))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 837769590141796376) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 9298086864632337252424) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 11946033202) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 10939727896) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 7084360458003596869660) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 1080983764853325914) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 882806686598266936) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 13087014996) (lf 1269787) (lf 1269787)) (node (lf 11658630518499585720348) (lf 112161863663662) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 138553297944732) (lf 990900776048754758) (lf 138553297944732) (lf 138553297944732)) (lf 8657838145)) (node (node (lf 4362346521) (lf 9298023783451228373008) (lf 4362346521) (lf 4362346521)) (node (lf 44535120453641) (lf 112162400829494) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 9395732492) (lf 8121032807) (lf 8121032807)) (lf 3326269))) (node (node (node (lf 109960827576452) (lf 3342709) (lf 109960827576452) (lf 109960827576452)) (node (lf 32439284441139) (lf 927847081589604376) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843385361) (lf 1135017065582624840) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679251) (lf 655420) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 837768497676632116) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 837755300651417628) (lf 8120639543) (lf 8120639543)) (node (lf 8120868937) (lf 1044909887320743944) (lf 8120868937) (lf 8120868937)) (node (lf 68726792364093) (lf 909828285167910968) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 131952335061104) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559289) (lf 918839889179967540) (lf 17248559289) (lf 17248559289)) (node (lf 876647) (lf 81372987424776) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 1368103) (lf 927820694518611984) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 864793391090106426) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 9932603412) (lf 7449976939) (lf 7449976939)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eae44387aa8fa3221c3e8507784620d0283ac16d034141ce354839b20e31fe443e506f81fe411a836c1a102de156a835c79110f921662dc8858a0d3014402e840884d31d2c13481d0a0cf01742eb83d081af036c06b802687370e0c1cd4f6382ea3d8a832c4ad098e130c71444a38722128a707c4c70986383a831c4bb1e5d41860bb80d103a1417e2d885f68f3b1fbc3ce448d82ce1b84246851a9b7b1ba41a143ad80760eb26c2c5cd0bed35f628184fb09d22afa325c64d0c961682530c31505fe0c445304d798176069a6bacd791afa060c0c28d749afb36140bf8d7c9b0317342f94d799b0235e40c08dbca0bb014482dc03900e9416671684af1e61415e71b8f3509723d2a823c383006a04ac80d839a89471a5c2514bcf979e411a82ac16b01660682829c7610c6e1c62828c5730d920f0427144a3822e128a827cabb00d22832826c34d14ed14660b2848d0a31412e1c786190b414126567806914353e8601f8fa0868b0dbc1a243af886a0eba5e7c30f05fa2f3a823ca6d05ee2a1a822c10d0949410e01c81372083006c03a503f80a2084a81ec5d50ba21d2a141c1f7050540ee1c8810d094540e63748344980f30ac592834d180d3f263b08fc887031d8c1c050378722128a81ac03900f521ae0fc85cd041d1ee643587b8a067032c12a434786de0d1a818c36f0dd20d1a817c16d03492dbe5b79028a05b196432a85a0a057134c288439787060e5a814c1f5010e08ba5c4c50b18d113d627b84f109ea31da5b7cf890ef90bbe177902917122db41898b6e97130be41808b88a0530bbc52d8a4b05f62932813c74f0e093dee1c386071ef64082812c033203d408e1b786890d1a0d0a810c1f5011a08ba80fc5ad07391fe642287f88f2321143c8501d8cf219cc3a5501b8ff61e4e3f08792a033163c2c886f4a02f16242c586f49edf175c7b7473f8e7a1cfc1dd846484171d0439e820b04d540563b1871c84a7191c1b580cb04a521b6449889510d9404e3a98376a02315a43ad84810af11c8606280bb01661c8402a8026a01f0e0c2d68398a01b021c7dc500b8b561bec31250098d02131c07f812b05061f0c3c7500782ae131c0955005811a08b23e1c88d0f85400e06a80f8a003399c10b8e409e933a4c2d58e949e57400479585af1e9140062d585ad1e590b3e1b482ce8ef300bc1cc806f0ef21fca7e8c3651fa13ffe01783989ffb0e3402b80df07a108460fc805d04c208427fdc2d31edd10b604a842c9ff305bc0b5842c9fef15cc7ba802702d207427fac48108ea27ba7f9c3650eb63f4c7ee87e31fe322743dc4fef8382073c07c4799912a1e627e7c6c31f9d1b8e37286e30b413fb6308865c9fd707e41084fe9812a10ba7b7c1f91edd3f9e1b683809fcb16cc2f94fe38dce155c38e4fe182ca14727efc6470cd53f76323820104a911a62ba80df08d13f6e04a84309fb3155c38f4fd78ad2079c7e885791fab1fac426c84f10993f4e1b482f71fa3079c1bd4fcf86d208043238255036a0b427e6c6e102ce0cd27e5c36f0de23f26325874a9f8f01041d54fc58d2e045c14c41a98d0e1ae20d3c1a7037606a27dac5851f6a18927e1c2ab099e03fc0964fc18b8a012c1dc4fbf813616542c9858f047a05c40134779911e1de27dec6e90e953eee2bf86209f7300ac07380a89f6f1dac3f84fb590ba22344294fb38cc23ec630186209f5f18143104fad8df6188a7d5c3990c4a3ea63fa8861910221827d2c6fb0d551ec67d287b08ee31dc443d86aa9f4f1b340a782e6900f201c7d2c88d0fe1008e011801307593e8e2d78035099e0e727d0c441075d3e7e25d810102593e76366814f09c104fe403888d0ef904e601f83aa80ff04fc00a813880fb01fc008807c9f2f0e3c7cb46278b9a0b6402c82128c47189c2bd86229f373e4c09a4f998c0618927cbc619013e10ba7cac6f106853e4e084810703a111a632d84689eab15d432d846c87530e2c1d447218326066405981d1020e3d5238fc71f0e661c827aac1f9018e009c0c981991ea93e4602d80269ecf07f415d8f669f1f15d42344805908a2012435c89d10d53e3644688068ffb0e2c1d7476b8ed61ff27c0c10b0275001e003800505523e023e2c38b0f893e2e30286031ca93e2644687b09f0f007c09e4f858ffe20227c1c00700061814116482b8ee220aa42cc43f075d1db63b688589f030c9c34082848f8f1dc43e347ff8eda1ffa7bfc80b110220a27bec38b07593dee20a8f798eea1eda407c807111a21723e2c5bb075d1dd63ba880e8f671f1444087b29eef212c3c4c8710f113dd60a4814d004d3dce0a58147004d3dc6373816f0a613dbe02e82129edb1f5c44e889086f30d941bc46bd812e096c11e46b7856e042c14c42f38d7a162c35b42ef85de0bcc18682f514c10bce1778bcf05e62a1a177c30705de0c145364f6b89fa13ec2738ac29ed312a425e8ef09ecf042c34682989ecb06f40e181a4993b2a9c65284f119393d7e0b5816f08613d760df81c503493d6e7ad8f5d1ebe3a227b1c7390e6608dc1a34f5b9eb60abc1508e629ec31ce4399816d06893d7e1528e5c9ebb39947adce770552396a774cee70cc23ba27accc51090227827abc47b08e232127aac05903a13d4601f8f509ea73d4c7aa802b1ba53d566bf8f53805a00c46bb4f5188720eba7a7c1e706ed) (ReplayFast.packedGroup 6 0x2eec52d8baea21f174c1e750998dce4262886c03922173e4c09d51098b12165c35c5107877e11aa882c3bb0805440e2d986b8a203077487fc06901d943f61bc90fb831a1e6c3f550f9819a03aa87bc231206143360b190cca1eb05a40b58026a19b0d5486650f382de0692878c68b207543be3c487a2a067179c0359032a1db05b481850eb8e6a1cec38e50e98f02219a873c0c50c7e40bc0d2871d02d61b94872c23d048d438e4239010a1c31b143a544578c92115a86fc6910e951e960f5902e8eeb1dd43d250dd80a601da86dc617047943663788346a00b032c3239004a1af058c1a6818ca1470d6c85150d5819603aa869c74304d543462a487510771211e425886f0f12211c7f880cb0c8e3f7c449821b01d9433e0b190cd8dbe0cda865c5bb1ef943263a983790e0e21ec3f250c782de4262862c03f0751430e7f88782a18308d430d50bf9ee60ba285ec0cf08b142ee3798534a17302e40588026a16f159429950b5807a031a859c379211203aa44cc7070f3b1e7444c50b182ce1b8419b50af82ce147252dc4fd14b542b62e690ab80a23faa424c849077142a6328867aa14f17347f550a58b720e9a851c75306f142860b78532a13f175c1e7509d838a03e284dc6dd0a39426620d8532a12f107c05050958836424e0bc86f30a6542461dd8466a11f047c0c54723877611ac336c74309c5199e33687230ccd42360ec908b8eba0de2844c78b0fd5421e3af83789fab3f541dc508390de19aa43ac7ed10e941de1dc9073909a21ca830c27500f941663248254a07f173481f503381da1e3433548498e0e21ec424501fa0223ddc076501388a2112c20d855ea013013402781d0a00f16c42f9485583722152802c0eb0cd21e363c688749fff193c2354fe18b5e41ca7ebc5b11b013f4e327867a9f9f0eec2714fc98dba2112428c7db10a13f0e08b8697053504f6008801b02791c8601e872084d30dcc1344fab87063eaa7bdc1f921053d3e0fb90088ef30e0c3bc4bcf85fe3f3a530d06520b114662b58518914700b480348a186ca3f5a44fc36f20ed22762b89060891b15ac246489b8dca3f2244ac08d1ef50ebe1c783ae91270dac819488f94c22f3a446c365202522061c1901e90e30e0c7ff484f8c0e4012422c56b1fc120f63af8fd28af300d47e1428183ee0a021bdc36506f508ae0fa822a845f07d4117422d83ea08b220cc38708310ee62b4857887670e141d94369870a0ee2168c36905a109561b58254849f0dac1274415870e1052166c36905990b2e1b482ca86670d9c199425786d6095a128c36b04a10a160fb82848fdf0d947a7437786ca0dda1ccc38307310e561c18394873b0e0c1ce4491871212421dac38507690ede1c283b6891f0e2424744958712125228ec56b0a39115e2b784568f431fbc3d047ed8fde1fb23edc7ef0fb51f563f787d48f831fbc3e0478d8fde1e320dcc84f03711e6e427879a902f213c40b47e1909e20f23c5c84f0f151e5e4278796801f1f8400747df8fc21f7a3c0c7e10f011dee3f0877a8f971f843e54773908a1dca410c84510411dfe422877e905b2114416486f90e221ba40ac87110291ef643887bc8f5b21c43d6487b912a224a41cc89510711f6644a87d890a722744294777913a1dda409c89d10251f5e44e87d68f9f22743e7486990d221ea421c869108520de434883690832204420481d91022072405c881101520ce44788329037223c40d4585911a16123b4c88d0ed1209644688248e63227c398485791461cc242ac8a10e61214e44d87308b0b214c2c247a790ae16123d2c8550b0906e63d281b88f471e8c0dc47a18f4e06e23cfc7a103711dde3cf81b8801f1ddc00747738ee6003a3b7c76f001d1da63b4800ea09701043fe433586ce0cd219bc367066d146e2b5851a88b715bc22d44598ade1162209c3870825105e1c3841688230e1c20844938712124a42cc38b10b136f61b78dbc875b0e2c1d6438186da0e0281fc1f9207d3e861c58fa0a08b07ec825503986de40e2810c39120893fee2eb8ffaa02307948084fd18ebe3f427fcc6072041082e06d820a9fd30e3c7fc442d871e10b27edc38f1fb53e8e1c18fa29f9b0d9c7e64fc7871e3fa27e0c3851f813e561c58fc682730e2c09c4f7186de3e522bac5571ee109ae1b9826a88db15d42364f51871e3d421d5c38b075514b62b8852c874f0e2c1d34433871e10ca215c38f08551ade0fe86b688cf15d423344658aea1192235c57508d50b961b882e485d30dc417442eb86e20baa24fc391093d0d261b7834886870dbc1a1434186de0d02109c1f90425083e0fc820e842b07e410a46bd83f61af214ac1fd05290a660fe8298894f0e4425344a187221282106c1f904190f3e1c683ce89cb15cc27244e38ae6138a270c57309c10b8e1b882e285cf0dc4173429d83fa0a7214bc1fd052d0a6e0fe829a847b07ec11e43d1871a0f421e6c38d07990f2e1c683ca885f0e3c2174431871e10c2252c391094913762b984dc89bf15cc26f45358ae214d2298c5710a6114be2b8852e8a6715c42994f5f871e3d7a833c38d20cd3e762b98f9c9f8b07f47e24fa786e23e9a313c1f90c4d421602087c4910f00e482081348f2b221c3ca50839ede084c2e684088423175c1085081806a0e6a83fc12d20fb406c1cd507b8b6617cc83cc5910d69)) (q (ReplayFast.packedGroup 6 0x1b7c142509f80ba427a636d16122be2c4a518ca3118da28ca7dec7611f7942760dd909c9427472450952298b9a37628fbc08923ed489e2c18492905b20b43e452258e8619ea911c6d10a19488654f85091921485630c84308bbf00fc01d80410b7616e41d283a30b6a48542ef521f84b23faa90ac4af2429487607380aea43702240545215895a38326f3c55b02de15926edc16f0a69177e90a85df1afe486c7014415811210522efc5a30052004490e85df1b3e35dc7cf8d8e8bbf168c2c385df243e19fc08085a30b0e486c91182ab244220b46ed8de6a447486c72f44158c061052910c87d0cfe1aa42f48c4ea3eb17041f291f4a43f161c10e821b243e39d46ec8e4ca43f086c10e85a324363e7c90f8e3f05a639b290fc587042638fa7cfc2b31f4a05fc43e87911f3d379e24884d1079e3a5a6edc3e5189d177e2ef821d043637746eb8dd985a6084a3d3c6e90e31177e2ef82ab1bb5177e33f81010712086c6eb8ddb1bce084c7f581f7059209641418dd90f861f2c30288770f4e177c354521d9b423aa490dc3f7189d48661698298a42b162c2c38029002a004490a8e08a42f1e4c0955215891648541e784d11f3a485c0ab8d9ca42f3ad4080867f092220bc3c9812b053e0aac14c8e60a42b3a6462783e31b39484e39d873524231ac438c515d8d9a45721e5c3cb07a2014c206520f846e05d41a0520d8a3e408287ec1d921f9482e0828685092546ce00682848c4b181431248638fda222a402c86910c507ce21e91b2811720143ee40498eb20dea007c1f30116012400752098b12165c3594bf986aa2fe2903d20710ca1892903c7f91f4546f601b91bca40b005400f80c6a4071fe41cd920187a601f28ffc39d1f5218827d2c4bb0cfe3e928fec2790be947ee01b80f300ed47e61b9836d04f547de28b8416a3eb011c22a83b6a3e702fc13d4f859f0a10528f8c0111ef93fbe1b9836d1fde09ea8f7c597047947b626890368f3f1f443cf51eb8b1e19028f4c3f110e1479616391e50581479e2db86b30b2e19028f2c36f06e2478e085829c97d30bdc5f451e18b6e1c5c35951df86e20db444783211a45475e8eb885aa3bb133c83746b58b2e1ad28edc77d014d4766008801b027547561b7837106e6475410651d78ff20e628eac01b053a164410751d3803608528e8c0870151455e1b78373193b186404f823c8b0b18142c24aa1993a32648ab8aa0a39f0dc41b6888ea39b181c20a51cb802a1ff264ec4d1193a13bc27b8aa2a353085400887fc8b0303fc1558581114741ac45145818b4e0aac8d4436986d21604248482b8922200e4158802a39313dc2848a109427284c4cd84f11435471e2b780cf037147164c482fb131546a634091a8a387175c02e8214a3830dc41b9886aa37f0ff41d651bd80ee46ee00c80c6a37316d482551b78b820eca8dac6610c4146ce28f8fdaa363014c1e751af811a181c20b51ad81123ee28d5c0890159302e1a6835b181546a636884c70d51469e2dd8fa0a34b110c3fe51a38d161aca8d0c5b5074d467e1b78371233b045c34b829ca33718343205199807e1ff28cbc443075544de361915b0eaa44da5bdc34d16f5465604380aca0530c9c3029028a3271c5c1794add95be2b741a78aeaa3231b4452d518f8b7210fc1d3518d87ca17048c5c04706d146262dd83aca30f1a140828490a30b043409d5183880216d41d651818d1640828bfc37106da0c628bec37106e645ee028820c911b0d6444650b386ce1b7c4294c5d98ba2df41a78b7498bb0d4c1ac8bf493d7078c85949e393d6278c62d847913d1278e240847513c527ae4f58c5d08ee31d28bcc49b09c9437e34a90dea2ef1b7c38351758b7604e28b9c73509c545c60e1853488af033c22b516f817a07a40d24f9183a204447c840d181a2034c0135089a1120dea8b6c1630dbe0cd28b5c63f0e3945a63a8853b077143e60f2847721f1459e2a4818c91330d5444c4cdd8a1213c466e51659ee6009c14482e6a2c7150c2a08ccca2c311ec2378b2ca2bf11d458d515b8602050c36182d0971313dc2818cc089eb13d45678a9509e62afa27ac4f51712335a8aad155157613e454c4a919522141c8ad515d829e1392636c53b1471212636e88489523457463685091521457627784f11531456e28284ed158545660b481a0a2af142464e4111822a04440e84c658a0e13f463251558a0a13ec5475153807204da883c0dd0c9e441a8a8c16d068d453e0b784210a65280e5018ce7143e11dc65e4a039406120423c8cb89407286c23a8a02a29b196c06f846aa12f036484b514b890231da89dc29f22763d6a8a4c04102751f663ec87e4a10f079c84345fb8bf627da8a3c16d207117ee6528481195117e62fc85870bf53dde7bb80eaa28b05b487b514384620d1a877d0ef01d5450636e8706a27f00e403b513d828e0b8a89dc10b052944e60a784e2a26f1f5442b48498ea2212289ac16d034544ce21181770a6544c620d912aa25f0a6c173512d82e60742895c7330e6e14cc894c1c51f1d449e3ce818c9133058c36f8899031944963ce8704a247071429951218066447e1cc911d8152446e3c087faa22f069c7ae81a5222e03e23a0c7410e3944660299034a22f00e403890f4a22b1bc411c8346a22700e48048026a22300e45ddd00900e92ebe01d83a894b7) (ReplayFast.packedGroup 6 0x31ea282c50509de31aa559c4ef15654c1e519812314ad4c160e182e698cb3194665850118ed4c0e0a792df05d54c0600f8136986b14242818c34a5ff3db48bb52fd82820baa546c47515194a461469290a5f71d0c0a792fb22ba0e3481681f903fa0baa97dc6550cb21d0c1c892df205a07e417552f98796100a97bc1d906ae0dda97ad1c90ab94bce2c885970cb90c161828a5aa2f3058c8bc52f185ce0b940a58fea8b33166432e52ef82da0a1c1a252ed83f207f417252eb8b8e17ca2f8c5c70be149a632b9268a5d30a341a252e78e921d1c7c98136a5cb4b7c8ae52e3807a04da970c391071a137296fc1fd07221a5c2d040af815e1fc296ec1571bf14b6e7ba84e2a5b31a2c35c52c182de1292656c5530a652e7e27192c109b91a8665686a1173d4b5e628850b19494b5629a81c309c92b5e090811f15ad4b4e34e869f14a51e763ce818aa5a31a8c52d52cf829e22721eccf031df60f6477752cd8aae4282965c14f05d54b2696592c915d14b2e08e811f17594b260908b36a58f2d2427e8b38a58b3d0419052c3850e0b12950d2a118ea142c67352c18292129295fd26f1d194af614390392577070c17552b982860b3a7eac5330a5a05cc81b45758ebe3f542ba52b79b2e3a341f88ea4985b11c461652b587761972959c11303a120e60bc8171094906ae0a782e8832320e43f2418f831e06ac0c852118e7a1cdc90847958f2a050c0ae52b199ce2b4c2788cdaa55f2e944df847717712a1618a8a84a55b016410952ab9f860baa954c04f09c94a9695283f507ce3642952ce8d07de365a667d2a515a6333c27e8ce6a54f2a1c62184fd186d310602e8fea985f30bc2378c40a537016494d52a5a54a2b3427d8ab8a54b14242818cc8a5470bac18f52a18a0e142463d515598ca455294fc013003201ea94ec051009e0baa94dc2d904254a661eb8e96a52f4a5c6c883d71b254a5e1f183ef1d154a560168d90a527042c14c40af9f121fba055c0af000602aa948c16d0689198e425886f0cc5099e133865ca51f07a40d0528d80a60f32945c12d001a02b2944c58b0b0e0b4c6ec801b05391c860fc87209f5716b47d5459d8d8a16727d2c2b31f493e7e2d58f9ea43b00ac90e51b58b4a46d2424c53b1091459e0ed91669e9f0aac7a752878b5a0e5293ec5c724f913ae6be84ea9eef07947bb4fbd86de3ef28e3c5ad1f313ece2d28fb2a2f30dac8e351638a7a458a632c50918c943560f190d48a33150428c4fdd86d63f728b6c6c522f1453e1aa916ca1a315548a750a383b2428a863c1db21a142662a99098a04b1554863484f870640923f7c1f5109d15d63af87ee8ae315c42ba5285a50a4a1c495834d11f14a1e1a7835b11cd4a1648d893f06aa23a2941c3dd07d23a2a8f4c5a923d14a060438605045949fe28f84308b3b167c2ce8f75004e0f0c271511783d2445a90fc41f01b2119a89cc0390b760ff47be4f418d9a44e26e7c5c70b921d2a6e0c68d05721ae262cc5cd243d27fe2da8138859f1b0c16749e784624722239c47318de279c23b8c5893c727fc4f149fd82de14c2239c9fd08fa11cc65a49fd942a11bc4fe4cb78e861cf434c864a943328641fb83dd1b8128667a083df1b9d2806375816f092e155429849ff940227fc239847f196d27fe50089ff08e2286293ec6090b621682500c47d08f611bc500527b8aaa129293cc5cf079949de02b81d093df27bc4f98473190927be23e846f13dd49d693a847d08f627d293ac9f308fe328a939cc2d08e63072938c1e901a6074274ccea507be3a62937c3d907d23a5a936d0df053526160ec81e303be261266bc5690ada335a56fcadf24da2e0c08e8a80a4db048c08f8a4c95bf28a456f8121160d3dae1a5834d15cd13ae7b58acf1ed613ac66b526b8c32027c2ac8557086149a632985a09eef032c2408f77202122863af88a088b3033423c864508b1499e34686b2a25b15c4896526583d202f4801526383d63f9a930c645245d497e0ed818aa1af076486b525785f60be456752278d020a0a599cb33166932c601b9256941732c46648477141547de28b922723ed49761a6812ca4b70f4c03d525989761aa292bc051176549561698299003637625d9c0f300e9295652a8bb314ad2956277850914a9465e2dc803f232d494e01f8f7ca4a317047da524f8ed63f022c2c1f50b4a1612922d245169949362a48cc4a4970b4c10652498ff6491e3c091d0a48b339429e8ce8a487028c1235241853e01fa91fc4550b8948f61ce923ba23602b291cc039208204ea8d2d11b0731433e27785ea971300e441dc05100f51f6e085829a8f43028c22446838d1a042c15d829a8b8b012c2e283b68af300fc2dc91a48a3714245c4400f8d021e4c2d78383055615e407f86ab0d5207540b28683050a0a0c2a1851b06aa050c41d883f0fa21f6c3d0915b001e433a3b8c7710fed48de21f92358b72412a253c597094d485e90b87faa467027c30c8432a0d71a3414d4aa588ea2a92565c12b20d61aaa518ca3124662b1c2a48acaa46714f42a18ad0a45b076c91683b8a037406c093523190661fca841d08306f548be3ad8481202248b6839866aa107420c3f44bb389ee2eca915c10d094147fe306842a8e131d443844b33967614ec59951c98de605e41a3516186b60d54538515f8c0616b48ff46838d06))) (q (q (ReplayFast.packedGroup 6 0x3d02832c63f20e601cc304906525f618fc1dd8aa0a0cb41947a08aa0a5f7216420150658b9e4eca1e5c63f0c7641cc03987370e7a1c6c35787fd06424bac201863b0c120e342e783cb264e0eec4ac43cb8b9e0f2c97d865c94c3298483293789e5b12fc25e8f2ca78740842ab930ea783179466553bf9eae328a9dec03b10b14b9e01c92e6a77701449c2524fa49e1fc29bcd3791c193d1601a8e029e7703cc8394a1994323d1479d83e51b8d41ce13c9072a7630c445674d759aea06149d0539f82fe38226cdd39f1b3541ce839850aa6ff140c5515073a762484439e87370e324bac13a937f0e864d14137840b0b9e31049b68d86982341cc1a68c10a77313ec55845d18ba2083a9d9c26f0cb921d643a9356a76318ec975826f0b264ec46c381f90ba24c9c98b820ea0ef1d6c83b8668a7634dfc304863b25d609bc20685930c7e09d43fe8011270a4ec431d92eb0c1209bc9d9865ca76f333c61a93a7a74e4d5a9dac2871b79198e3ad866307714ece2e7840aa7634d143a1865706420bac14581fd0b414db615c936c84cf17441334ec98c06181476453af85720baa9d6ce751b3e085c7265399a732367a43ac8752691422e9d3908aa7572a3454b5353a6a6314a9d4cc3509d622847f653a790ea2f5a8e6c08d23994e961908d8683db07b41c053a3842e393a9d0cde50436375a9cfceaf043639229cec4ab1d594e6e1038320a71b4e34190537f84f24dfa9ccce4d04363aca9cbce171c4212dc70d537fa6fe4bac05c80bf0ffa4e56206850aa727040425c90469d3f3a7c10d8e42a7230b1c9a782c0a71f0b1c9c6c2d305894e2e38c9389a34e1c726c3d3891b3a361c10c8d8ca7134e2410e82171c954e2671e821b1ce54e1e2d685a91d654e162e88feaa70717441308feaa703055c55b537f8c7648429bec4d90a693c269be84cf09723c229becef909763bc29bdc55302f54de625c8eaca6ef00f498753759d22390410d8d90a6e719fc35553719b1e3a1410d8e3ea6df16c42fa536d85d60c829b5c73d0e6e1c6490886af0c954c4e1a69312a6d3252423d894aa6cf39b49b2cd97042e39129b1d3551b2d4d867778db507e23c0a9afc5e90bce32a272cce59043638e29aacea5043639124acc4eb12b1299617d8a649fdb4d54665496388ba3fb24acc96312ba13bc4ac52b383fa4aca9aec035099e3f82352c67f0d494c1634b9304a6b716b47a44c4f989e2a2c2818c54a6871ac42de5257a686495a9a6c73d0e6e1c64908934ca6b31cf439b871ca69b1abc9344c8f8a7a323a989c16321f92f261808bc8a5ef0f641f483dd1dd94a9e7748ee4a2ab45546524c35a54e30d49a65257a6164bda8aacaa30a063242719c1e7185f077c46c4c2da4ae4c4c1898a68983f38cc25b8e2a983730b460e8c1b183d30b6617847b1859142e8aa850b152a2adc27f8acea6af1d741bd53558a362ada9a6d34d15054d4e23a8c4ca58f138c27a5073a58e28da5ebc75d0cd12f4e5eb847517a5199e8398666a6a32fbc17c8acca69f042c09b4c1b88ea306a9a6c4fb15014d2e2758c37186a2a029a4c75d0cc9330e66184f115754d1e3ae866510ea422a6bec51b1afa2ace5598ab6a68b06f40e580f88bc7178c3325343a616077c0ec8a32a6834d041a7835b15f54d06609834d16954cfe05f844a8f3b1b7c0b1879d0e0d4cf614e82c4a677196499d86af264d4cee39e87370e324844357902c90a3431c42890cca627495c5f84c1782e642da5f5cbeb19512bfe60b834f06b62bfa60bcb4f069a305a95ac5cf2569277e4cf89de8e8f1d243a38613047a4c4c04b81d0835f0b3c0d78334a6631f9443d9176a2d711dc60d508f8e7a1cdc2ac916a939b152c847499fa662267c1aa89cca5ff4bfc8665339a0a2168299bc6af05892c3e1a88353161d26761ab834b13394cd63de87d2a66700dc0635331869e0d6c4ce532f83be07544cf4f059e061b44782532d8c121902995c137057d4ca631f9014a64f1824992c63b0b414ace9598026a6131cf498486372422192a972c65307764b92982c117094949ce4f789e0a38b0a1c9828344938749cc8e283130602270a939c9dd13360be44e44fb58e7a1cdc38c4c658c063ed24edd27313b5142e8aa8c650a16140c6314b6789e22d9a5b2c50909ee2d92991c0170042031a990c3bf00bd46ee00891baa63f06f4174531d8262068296ac73d0e864b52546d31d151a2a5298ec47b08e22ab298dc35117e94c66143920ea62f1abc14582c0a5671d243a3810f25654c5611b80a0a627026c96b43778eb20dda2c9c38d0b254c465848bfb06aa3112987c10d026d4ac61a78af495834ac49878ac115994c3e28484f719a92b062778ac0a61b173c1e84bfd8d1a0a622c9c38f0b262c2e06a84668b3316645c38bfd06a22c2a5f5c4751911034e069805e8d831b043618beaa617079c0ed81e114514b5e309823c98c314f42a38c609db33d0427a4ed3854e3b62624cc4916160d545fe4e159dd638541558ed295234b5c55144f5952213d2984c6af20a54b6e97092da96030d2c1ab835916014bde54181d5161143ee00c823c95d307641ab90fb25ed16662cc8ae9069a2de22ccc35706962bf22c9c5930b3114163a4873d0e8e1cdc28246118c2210ba66dc091011e0742635c01100260382282d03d042913b62828cdb09da) (ReplayFast.packedGroup 6 0x31dc69b80451a9a210c36885b90b6a15bc2b48d0307fa32e43278fff0cf6072c8b94d038ade15a42058ca987763212421cd4d008a153c33088430ad20e7c63a48439a9a34dc36880450a9e1984654455180a64fba2a7c5b91a69153600d81368a1b15ac2b4850c8a2715b42b49222874b16e41d286611a69143625f854e874b0e94286856f0ad2120c40c876b236e208c3c0817d1a0634a41fe921d19e514369fc83a502fa16e42b78569073e120c6ae881f108615ac2b48d351a621be42a843a58b7215bc2b48d351a0619842418819103e1dac7c68837108646dc1218d291a560e9428693f9086a1534698450d8ada15a41fe8cf30da2144c2868157095a34549878d2ea7f315a462843a587460e94628528b80760ff486e4d5d8ad615a42aa8c6e9a9b01142da8d329a873e3442e900b1a9935060098074808b0114693454d897e1532692c56f0ad2198424140459a6e4fe402285a31a2315b42b484c30da20e54918850c882700f49028136848715bc2b58412808b34dc9fc8045048633cc3f9881b0ade15a424287f7106e01a4261856d0ad2143a1dac23f1a85090e2d1887119e507ce68882431a81011669b93f927fe162c2d1856f0ada3494022805325160e543f887f70ed63e344128843076a1044247854d1aba356c6af920d03e54a2e6928053008a4ffc2b7856d0992133c25b928b0fe21dac1da8d28a517403c6988d151a5e00cc8b68d029a4b4ffc9fe8d250fe2403c01480749a4b209469284b7091d34969fe905b03e74ffc7c684110b1234ac6978d15099e3e8c01a87fb0fee1e4c3c088430a9a34c40f98d031a4a05fc159928a8a9b15ac2b4854ca7ff4ffc69953fd8986038c2d193fc891f15ac2b6867f091d4ffe2d88d34a7fb15bc2b4848527ae0e529fdc3f31aad4fe61f38d26a7ef014c8fd53f5812a009a9f9c093004d153637c854ca7e3023c04a8f8e882315bc2b5860308214fbe1fe807aa36f15bc2b691b688270224209533987160e7c99c53ed886e1ff2141c68505054fae2ac9310882f180c20b53e987f610d458553e78df616ac30f4129819e04a2939c48108f22e8a2bac1e70ae931369398c5108ee313290ac09f24294f8e02e93e2a7cb293c03489b4a7c7175c1e6498780da01ac4c353e18d92138a9efc58f0b1217da9eed0df052d4b4634e92d08d1f1a4c347874aa7b71b143a5869309c9381e26484cf1c0d4f6664b8b990d3e32527b6c5cd04252a2e3a686df219a3db438249e1951601a44f053d7903a1fd29eac6890d0e1d2a9e9c1310266035a9e8ccd9069e303282cc0cf20b14c963169324a113078c84453cf87763f3c0e5846a827f486c09f8414a79b078c0349089a11203b29e5c3bb08151ee62f2875501963f7c3dc8fdca793008421853c786b643f232ec647019619729e2c03f275316d47be53778c1a10ca9b6c5d30e95115e62e8456a6b71134224934d8b723df29a0c1f904d5434e0f1908a8c93434c175445798460d2c60141298c92115c0948254a65f422407553118c7e1c7a97bc1bf038a02ec947931d02660342973c041075110ae30a842aa59b1cf4399867aa57317b42f786e2a557053c7a08f9d18824aaa959c29f063d04be1918fa68253205c3df4005825e001409452a98b960ffc2fa522d8eb648b2619c5b9087e19025fbc38d26992c165828bf706aa30ca5a6c34f16994a469a09310a423337c6748543168d3e9663c8c1d06b62c621ecc3d925ee3bd41ea8efc9f3f16ac7d2461380623e7a133c61304cd45b60cf9376a1cf18749ad50d183ba4cba85ec301257141ce32490bca0671bb49484f918dce4b320d5c6cd035531062eb8c409dd305248b64c118dde43425e3c38d1f21197623f90328b27156487341ed83da142a1e5c05325510ebe1e583af18550f2e17b831117bd0ebe17f8bc683db0f2c0f690730e7a1cdc3a180730cba164c1fe92110e321c7435787fd0aa62e7c9b6874320e6164c1fe873d0e6e197438c86af0e3a01cc90887fd0aa62e7c84783af1616469c29b838b08020f2c03881ed04f2091c07880f725ce0afc9598237186a333c27593a926f23ba428d8c10a6db30d42758f3b861e0c4455d45938e7a1cdc32e87190d5e484479d8279048e09bc97581fb0c26164c201934d8b9e16827f6d34d1fda30aa9a6c311062a29f2993cfa90729197683980730c1218dc31d863f25d6197435787fd04de100c2c992b50b9e2564993465d8c6e41cc1e5863b25d6182403980710e7a1cdc38d80f301e203dc137824105820b1c2c992b3246e100c2e7865d08ba02840ca92e6a49349241cc5303843239227f6c30f154d0f2e13c83ca9987005400d807a956713ac28d8cc31995146e28d8ab287971cf439b83cb0e320ae413a8fed20e61d0c94f8321253a01ec9c180b9257a09bc96b82469fdb0f2c7f6865b0b2641cc9a680f324f307ec1234feda0e601c41e593590a6e0bb439e87370e8609d49c1871926da0c840a78fed27513cf63d587e6879741cc93c865b2776195c31d83cb04ea1d0c304832109ea3ca69818f9c9e4b3cf479283e11e513cf61f683d71e7949e61e5907324f209d49dfced906413d5e9df8f5708de321a93cc05324f14ece1eb83ed07ce3cf21e5c27507953fb656084eb1fda4de623a8cb30a122aaa832c5c70cb90f2e31d92eb0796419419052fb8776)) (q (ReplayFast.packedGroup 6 0x16dc2dd85a31ad235646b983e9098a12f44038d1f1ae245b468943b38e862a446a143ab8e7a15a41d581c31292106c9be846687571d0c2b48fcf128215a428088d8874b1bac3a58f8f0d8a109c2d0438b8e6e1cd49e740778b2216541e28c68808b1a742b68569075601dc1dd8abf19ae140c02240778d3a34dc1d28077008a25ac1d5856d0ad21194233874303963f3c68d8d16808b1a741d5856d0ad2123c022869d0ada15a42df40458d3a0e94022856d0ad20e441d9869d075615b42b4848e80ef1a741d583a5008a15b42b4849d00ee123c1c5856d0ad20ece660849712ba31a203bc56d0ad21a741d58077093a34dc1d984bb07f616fe6a18cc0897715b42b4840b091f0eec66043b387a615bc2b683fd080245346b08d6b091e209c3ff83b31f8216fc8558d3a893b0eac03b8d37093a28442008c5a893b34dc02283a50d3a33dc63983ab00ee12ec67983fb08ca119c3a181cb01b203747e7869d07160eac1d280450ada15a44b49269093a009c1d08c9899e7131c68e44bb99ee0e2c2b68569008204343fe84bb1a1e0eec1df8969004e1bac89944bb808212ea508cd37008a0e9434e8cf7075601dc2b6856919ea342c7d0904b19e612b46b58cfb07f64fa40738d43142133de20d87fd008212fc682851f19eb131c2568d1899e712b46864c7387161a741d583a5008a15b42b485910b2a0ef432b8c69196a119262dc4ad1ad505ce0b9802692d7130c25f84ad1aaa147c6a9469d8ade15a46578aad09ff140c65c44bb8aaa4c3a1d5c5690ade0eac65c85690ade316c27f8cae87570e940228d370ad20eac1c884bb092e25ac4a08c6324d231a41e285a1084e3e3c0e28c51213231e434e8c7698d349a4232846b084e072c9f085a092d70eac1d284bb092e0e44022896b16d20e9c7be841b002e49a42324b6987b60f9c6a7496b808a25ac1d683f519e525ae6398b6909770e942b6856918d2216c20d8cf5097631cc2e591b112d533d62b685691a2112ee2b6856918d201141ed83f509760eb467b44bb80ee011425d91f1079d12ee2e583ad19fd0eae1d2856d0ad20eac25d8cb5883632624b5c3f507ce33d225dc56d0ad20eac1d28077008a34dc4b58535038a3e3c3278cc10be212ea4b5c3a50ada15a41d5896912d601dc0228d370e7a1bac23285cb097633021d5c3a51a860eac3a18a918e7a11748b884e087570eac1d281cb1f1e106c2b48a908757350c1e2838d074a01142b484e10e761b142828f8f084e106c2d08017075625046398d4316d30f1402285f68a0b071422f8534874b15a42b585050ada334c2b78cb51a8615ac2b483a516d1350e26f84dd03961d0c2354d3583d2400a698d3c90b4131ce03b8d30952731cc2818a929a630f9c6ab4d2f98de33842b5856909fe3312282c5690ad614145b4cc6f158e140466245058ad215ac66285690ad6011469b8c9f0ad215ac2b78cb5074a45345b4856d19a63d045f689710722487c69781cb1eea053423583a10a0a101401c82011c1d34be9f08fcf0e861b142328baf883a168225dcd6b096e12ec5d74d2988ca119c3a18d278396139268dc56d0ad234546874d1799b21a7466b4d158aa63262688c4651616193c508847f19a9343e23284670e7a448a685c52d0a5e1cf48944d0182f242ea67ec56b0ad2331267cc56d0ad23302377d2d508c91bae37586ef0b4132a606a846a975f355c68e887980823df242dc56d0ad23262421c3011f4e2fb2420c64f0be120de00b8025026d20d60099300903b4da44a0480d8b921b142d045138ad23242286c56b0ad2327a242c25918810ed61378c4080ef34dc03b86610b4e15bc2b483f30da2120c40d882110be216c7dd85ea80ef34dc2d383b500ee35641f48d1080ef0ed443c8d37048a01dc21d850d0b4e0fcc68884bf1aa901de2d3856f0ad211241f98d111a123544121880d101220dc3ff881b0a2646dc40e8485098e12b46a78cf501c6345c6a9803900a64c3c03b85550749143643c843b076a34dc2d383f31a22144c6848d55106a210428681851a9520762b7856907ee2eba1dac879008a34dc2b7856907e6210c1da84bf1ae2110421a8d131ad2090c40487ff103646dc2428ca91ac50ed643c884307e6011469b856f0ad2144c41888350ed63e3440e91b7090a358c6548d13087235a420c83b49953039c8df8d009087110c21f843707e6011469b856f0ad2210c25f8d0f1aca090c40487ff103646dc2428d5f01ce46fc67e484387e6011469b856f0ad2144c41888350ed63e3440e91b7090a210c12180e71ab646fc67c48439086342a43cc87919520114681c03b0ff932a643c8d351a0642942b68569193215bc2b48ca89a0b131c68d4d038bb6011420583a6975f039c242487987e6349c69b85a71a21210e20c82411a09201e0198243100e0e62419d3d70731207e4198878883315bc2b5808d0c0e10621d2c56f0ad615b42b48cd3077632d2022cd37008a16d42dc83a5103e35cc1ee83f71ac63404029803b24b5207e1e985b50b0e15ac2b483f307ea0f6c67f8d61251a210c40f8435083635bc25f8cc490870fd467f83d3175d207e6b386031a86104240cc56f0ad21044241854f903620221d2cd4d1a6e01142a78661074a15bc2b48843088210e42418819103e3e3441b84110a2612fc6b248439a6e3534368856919ae) (ReplayFast.packedGroup 6 0x6bc3e682b4871f07ac0d141af8f9e1f5c0d743778a7e1232167c3730cb21d2a121c1e9017606920f9c0c508a106de31a867a808b15a42b78045155a15bc2b484ff195d06ce2a9913282e705dc0b941ad806e4fd20c4cf7d0082069a03bc2cf0cf5011602281b30e4a15a40f98733036e090c1c580770b7616dc3d081890ec21d9460e81ad225614dc628902508962c647d280a321f906b603b87a103e6090c1c581b708364fe20c4c0770f4207cc121838b036e15a40c4841b18a1062603b87a103e6090c1c5856918ea01142db85bb036e1cdc399869b0e5206cc0d6872522563e3c29b871318a2318c24e80d518f2409422587011ab212ec0518897098a1e6c0c4407783e61cd412192e1071606dc1c787370ad201dc1bb8501103a16842138f8f01aa1a72280c1f3071e0b3c022437783e606dc1c78377008912ee58c8445968e11fc4d44243836e0e3c0f980450486216c1bbd1310e261aca167c7610d65090e2b6856903e601142db85bb0e4a06b40d98729036e3264399869b2262106c81285370e26112c59e8cd9014625ac66a8765278e30ea0dbc5690ad614040db8243062230fa121c5690ad607cc28081b70486144c63742438ad615a42b68cd305da1cdc39a83bb04862b1c9828842836f07cc2b5856d0ad2334c0db838b18dd06de28081f30ad615a425d81b719c61d8c3b08c3f088a337a0dbc5010a0a222c3f688830f9e07cc399856b035a06dc2b48513187e0b3c1bb451383e615ac2b4876519be11fc13a8a1489771404282888910de07cc022869b0e5e1ca42b581ad036e1c942b484bb0bc6337a25dc7610eca338c25d8c3e8a0b011434d872d0e4a0fcc36c44bb8e66220c442888b0f9e21ec3f68703059f22341ad834f176e2d046078f6125de09f41678bec888b011434d872d035a1c943308818871f0e3c022868b03e61cdc39a856b0ada15a46698243077634ba1c7c1f3008a1ccc39b868b088a106c1c7885a888b11942828f8e871f07cc022868b0e6e1cd425d82439a4e11aa0f9c0450ad2090c222838f0b161a2434585131a520eec67e85051f1e193c6318cc90be2179c0f94513848615ac2b4851319890e4608e8baa871f111412180450ad20e3c2dd85b30f424414631438f888a20241c782430ace15a44ae8806871f0e441c7838d0ddd201e934807718d21bac2d084271f1e073c403874a9013090c67e47a1808a16ec2d988268a27106c1218512888b090c67c43b38b6e19021d2c3bb1a85090e1d280450ad615b42b48cd31012090c1d98b3d08321acc2dd85b71932106c22344198d121a2c4fe43b38ada15a466c85670a9633c420c864f27aa0ecc35944198ada15a42b58cd30e5206cc0d68cd51932336434d841b212a342c606868b06aa1acc41485bb0f41090e1d2856d0ad2202466c856b19a6011434d8729035a1c9429b84190c3a4784380867d0d1622443eb89cd167a159420d843f088a340460683550f3a453c2628242939b1a24179856b0ad215b46698567204a40cc8f3864f27aa33bc1b693d1187510661d2856d0ad2202466c856b19a6011434d8729036606b420c85bb0b663f4c66a8c9912d714dc20d855508962cf4051882906aa303424ac1791a02128c24a4829a24e409a20cc04510120e942b6856919b215ac669869b0e5206cc0d687250d661a2c64c841b0aaa340459e8c0d06aa106455f48098ad615a42b683a519a6011468a856b0ad215b466986e7196a3f543458d0a8a1b05e424ac6f306890e961d284950a0315ac2b48ce0892b0e942b585690a062b1a247c4031a06102a1d9c5b70b6619ea1d2c501074a073c2b38045092a4f542b4850d100e11941c7848f12920ecc634448f874a1254280850d1012201c23284270d9201142b4848f0b7616cc201481986f6218c36c4809892a0e94280850d1a86201e39d84d70a09143606a81cf0396159c3a5850d071a0f141dd80450ad2252437585b70b6619ec34ed27518a11436272852908c9127602285b30b76198424e8d568a03125420d846509770eec28544958e860e940e5846309c510662a59125139910462dd83a6875716ec7be80170b4107ce022868b0d1a19f40f942438ad615b46a88d531a12041424a8f7f048507ce2b5856d1ace35146b58105092a20a440584110832090c0f98d72874b01142b58569074a14341d5868b1a860eec6378501158d0eae3a192e10ca601145cf83bb08ba0eac2dd8f7d002e2fda1d5c64f008a15ac40492690b6e16cc1d58827093a12ec638450d874a01142b38f8f08d61a741dd83c5100e202428685b31032209e1f393fa903315ac549450d871e168420e850c901315ac2b48970900f0e3c2dd8f7d074e005c5d747ff887634c21d5cd59098a12ac68f90211ad90e961d58f8f08d6106c1dd83b307491a769ea868b0ffd0e9623583c51f1e109c20d838f008a159c2b4848f0d3a16841d287ff8d0e0734270469d8ad22522247c38f0d1625242d043b3808a16ec2db85b30cf60ecc2478d5707e619842dfd2a1152d123e1f393f88767356425584bd1ada147c6b843ab808a15a41d983ab0b7616cc247841b08ba2da42018c50897719846ab43ab808a0ecc345874325c2194c32b83ab0b41123e02285bb0b66123c24e8d511aae0fcc3308818893b0f9c24e84111a551276404881b1a4a34ca247c0450b66)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc71581fb018a36b4123861d0c7e3cbc45b893912a624944be88bd08f219141a790d2916f255c45b88b31162230c322847503ce0d3c8454957803a07e400b848103ca3d544ab807526c9255e7bf8957126224fc32290770a8a24ca4abd3a7069e19144ab4f7f923e246c7b0c645274d3d562408e7e9e5f1bcc71588bf12aa25dc49d8927130211dc1a78e7e9e5311d445b497184de1bca4adc95b12e23ca4479495b92b623c429c88ee92b714f42a3895a9e5315044ae4f27862217946aa46ef83fa07ec1a08343038a1cf43774f0980d2233a6bbd3a11aed3a4e0e5826a9cc7007400b80749c8f0c3c9e64e2b81be196c3774e238cea23f270fc0c50c7249e270ec2ab1d1136b60fe81fb16f536a631f80c524f123f603a937091f736a41938dac918f345c41b46f3918e23f428188fa82f305e43794e0f8caa09aa6b9c759211135c618b92629a371cec39a8d1b06890d2614783488c23196c3084beb97d632926b7c1e708ea19146aa4d6d833e025485a4c6f98f22c642a18c6e921f258448788fb1fe624ca6b5c0350202406c1cd4079807601e26b4c21b1c8d359e0178faa9acb130c2568f2e9ac712fc25e84a91e61338e2a0854b0a8e338a6b0c3551715357e6f88f1b03023892379c1fd03f61bcc1a44d5d83b2075c4594d5b8a921c1a6acc38b1fa5355e6ab835906ae2cea6abcbb106b62b926aac75d2105354e2d886409aa342740d04d4f8b5e0e6a6a6ce1d0cc2387a6a5c21326c5351624090049a8306f47f34d3b8e7a1c6a44fc1c3113d34de37490529a671cec38d497b83be4d5a17dc2fb1fa1259614382be92bf0d041a181bb0e663f9a470c0c5034d1ece34287b291b748c41cb43f387e63c9a331c4750c8a198a46ac95f11b62354470495f92f625944af48d589f623524bdc50309fa25ea0c5c1d902ca062a697c7d9229d07260e4874a8f67041419382850f663fe2695c4791f612dee0b6834096032dec5804d29850e0b94171873b102d349e2d686211f5221c2692c73b0e31347e06581e501d5347616d82129a3706ec7f34d19a732366c37f93709a2f07ac1c04d15850e0b02689c1c3037a068a4b2c50912c92efe06f8f5496f70d6c55d4b0195762c045bd4b7996f238341548dfa96f30a9c1598e628aeb2de45c38bbf069e15d2688c7150e1e1d2a686d3d7090d342e14383229a1305d498a4d05869e45da681c5530865340604e843299ff11bc5dc47958f2a1f9a67ec6090c161d2a67dc3c10d9a3ca252cc63d0c5e168251ad2c9146a048c52c4c49857a0c8a60ac51f0abd2d363a8854925fd1a7e234869e95fb31245a68afd06b630525a6c34d169933e65db81171f3933de34584a499eb025c04c861a99e74e1c74985a51d2133c66788e230986389a678c4c5098e3c42600c35d180133be0a484e099c31b3418f47a78ec61e9a66fce2d097e38aa66bc03307310e360fd8053071a00dc9f94cd3982e1582660ce09054e398265ad267057d325e01a839889370e341e0814909c2126c2d04c8d9ce61b4473b4c73816620d2638c24918812a0628d8a8098d30c9c8d9822e98b71fe41ca4c478876466a61dc035099641fa606c7170765177e23b8aae87530ea42ef83a690db076c29e83b88ccb21b43324beda0fa00125dbc6cd25951a7e34f9066975f0d1464e4b698d1e1292579c68b15bb147c252479f82861e7c85e4ac7869a423255fc16306aa063235ac5890d692aee56e8b01161e2bca55ac44120952a962b990e09527437c14e4a918b161902199c22706652a1612f8fea8d77451c1a286ed0d75299e06a872307764d142028439161522365518aa51539205e0e183448e9b1d4c0b2854321f9197636382e905d60a2c191451b9576299c136827513262adc24085e50eaa1d3451781d7148619747ef8a8f0a36223443986cd029e3d0440b8fcf0762116455548d38dda4ba2165c6e92029095e323820111a609420dac20105960b340da872b04ad299e13b8ab89423161c83c474d8e9a2aea333c4810cce40423a6ca670e9a2ada0d7c353035d1d360f281eb04ee2ae42408a11157a1d341368a430bca191c4238a9f245e45a4062853721e62ad2533c275132528460f5876304da164c54f49cd82de155c7f18245034925ae2ac871e91a74cd416648d186223f423e9c2010196191c44990c301d91eb603485e50402456c11187ad0fa52236284899314ce290c24087b891173c249cb48898b1e165c14d92f0910b0c2418a8a5a8d434f6496886a091074c148ae485b91a6234401343078bca088a182c307060a2a9a183c30706262942141c1050505210e3a193bb05d120ce3068430905311249bb8450904f4c148c082c08f9b0fa43e6481d8d6616442f948198066403a404c5cb26dd201e2d887290c811f368d280aa8f9300cc41984888f430c44542476595a60c3c623472f861e2b52396ca9f191a13dc64a47298b1e16242f947258b2a16342f947018b36163432046ef83f64d0234fcf9d1edd1a767a08c410355196614482e28c6b16d42e583fb0bed17c687a81a0815b00c40bf80ac8bc71e04433900a8adf0dbc1b882b70529159e07f922724061f22289c1df03c6265a282d3250e31140658f8c970a92324227fc1f5010e1da225dc0191a81127688e8870891b16e48cd42f588720ad601f80c6835f0bd413f86df0d3e) (ReplayFast.packedGroup 6 0x14dc3938243123e05bc06681f9109a080471f484d922614ec488472783f6091c07580cd049200740fc80171c4609ea383c379210e30ba20dc753031e001c20d87070e0a07ec30e82470d461c9c05f88ea8e4f4c8c741843d1cf91a8e0fd861d048e0314741869b03fa067c16289010d462512384c1b111cd106e07580cd04921b7436f892311ce05bc48e8e1f0aaa09568b7827a8363031448e418f800e03ac066817d250a064420d81b102c6246c49290a30a921fac3f187e50f363fc443d818f0e4e095410086db923e24220c7c75303fa07ec43987050c3a1a6c12380a3031e046c471441b81d6001c0be9285032207ec20d87eb112e428c48d89390dbe1d442a48d5b0c3a091c06681f9123e242c1008ec11d8610f4497441b81d6001c0be928503221e6c20d87d70fc6224485181fb123624e436f875122ce25a46ad441b8fc21e6c42680eb000e05f49428191019a09242c6859b03e207e40fd8709114a246c49c914f219a152486391670452497c7e480a30db600c407f8937048e09ec320893b01c611d48e889310efa106c3b482031d811c263cd81fd03f6428c3f2887b112a24942a4916724be028c08d82470c3a1c2434d88e3858a23fc46bce1d1cb9225627885490a9625723ffcc471cf91f4e3a786648f8f033412481fb23e6091a380c58d03f216540fd89530e02091c07985f326e11ed62a589328db703ac0fd80a3048e18e4497451d83f207ec123867526e113c685187e510f61d4c0b181fb1a0a25a487e419192fa238c27e896682f318e44a7400781d607f40fd817906860d0427886db02be05b40c8893f123225d447c82f703b2001c3da85630a391ed641f87ed06f61d644c14007819a06442788919040203ac49f81fd03f60d040b688f902f225d4192858d03f2103c003824711ae0d5c48385631a5639246b78f8910ba471c7208ab5234e0b122b1c53d12f9001e0c884f11232033410081f91c7e0644278891903f6033410081f91c720644075893f03fa07ec1a0816d11f20d5c48384f112320914066820105ee001c0fc8dd71c7a393c0bf82bd1bf1001e1928ff90f6a1f1c3db877f032203ac0fe81fb068205b447c84f11232091420780cd040205e40fc8e3b1bae001c0c28e2b0ac636920c8c1fd03f60d040b6815f09e203ac066896f13d608043ff88e905ee22540c881fd03f60d0c39e834102da03ac4748753081e05e40e289431b4a03343e9837b0fc63fc482c8f8f11d91f4e0f187d3115506460bc819111e1225607581fd03f60d040b6896f09e227ac3ff88e9019a05e4478820102be0c941238895081e0646479853b107a064484d489583f2375c44a8d6e9287250c4784d6f83f207ec71c8ff91c85225647881f9112a35bc4a18e48912b1edc3bf81f903f638e444a8e409adf005c42c4895806646523ffc0cd01d607f40fd834102da25bc27889eb040205e419281f906b622546b782471b5a1ffc71c8e431bae3fe449787b7087e1dfc72080331c57033412481f903f618e413d80e323a202a40448eba8fff23542cf858d0b3616543ff4dad83f60d6c0bc89370a8603340fe834102da13c44f582011b4b07e47244d6f848a34ae0fc8e4c912b05e4075835b126e150c37d889503f207ec71c489581d607ec30e824702f20c940fc8e491c9e469c72085ad1ade390c7fc892f112a3e2499f885d1c8a34ac4594d6f91aa167c2c6859b0b2a10f469849eb92160d6c472496f81d603344b789818402235a4b7c1fd03f60d040b683430db613c40bc890b122223940ec85430e9a25a486449438a7e23ba46bc1f91c7d21ce0ec90c88fa702fc2b140eb84ea03aa278c1fd03f207ec1a183410e764aea075c0cd03fa07e44a1827701d6230c4c081e50902238c03484f10fa625bc5db891881d709dc4a180eb12fe142446e40eb9cc6250c07586f39182142445446658cca4502334c0c512e103ae06686470ea207e406581e50902211c80890c722d214dc33480a3200a03ac30e878b1a3221cc3794669819a032c32381fb048e187433488730f16440446b88c512e307ac87949698c3a490a4acc1fb1ca5255603488e292a716342cd81fb0c824c8c12348fb83fa07ec47d4943917a2364034827712f2007400b897700ea236439281f9019a07f42f284f71b4a25a41008bb71225247e0fe81f9176e256247ec01d0b1a07e42ca80170be623f2379c5db0cd5033637982710199116635f82ea836f1d840db40cd88b203343798e2b116f25244a1847512950336379826f003a07e400b80cd00ea4d9a425c939119e13c449a40cd85da1bcc22c8e2b003a07e400b807526c6176c136884b117e25544bb893b11ba03343af8e4690971bcc7158949128635bc49744598de609b422c46ef9cbe39b41518e0288b325c43798e2b116e116445f895512ee24ec47a8477019a1d7c3778f2f124e18fc1a69279014627aa22cc8b712e211623c4c547126511663798e2b0dde254c942863f24f2028c4ab845912721356479834d1249116694285690902079448f893111d2246c06690f902c60d9c3c1878921de204c425814108b240441d884d50a6e24d487584e2923f12043ad891f069a23b40668e471189247e240875b123e033472388cc92af22cc458834d1155254e3798e2b12a639fc2408f2892a71bcc7158953117a11e473f48b792e2)) (q (ReplayFast.packedGroup 6 0x2fc48e43b983fa07ec0038dbd02f213540d88191030e239c47a86a3064e03340fe81f904023af20d8c19102f2061c0fe81fb000e36f406682770c6e09e4123895701460ee426a81b111ce0c9c10082f7107a1f9c3f187d11fe20b3439588928363078c06680cb069a06c441e43b983f6001c13b819102f2061c0fe8dbd019a07e448d832704ab080471d4191877209540c88277123e242a12ac3b902f207f40fd80071b7a2494479891312720d4428e890283230ee40bc81fd03f6001c6de82550322249c48a893b06a2241428ec3170a3906461dc819104aa05e40fe81fb000e36f413a86db122e142446546db803a07e400b80750e4a1b6c45883511b0e0c5c45646db890207e49b146a3890223ac05f8956877309540fd800702f207f46de834d0db505e60fe81fb000e36f448f86dd0d46242447283b912161d7c0bc87610c6e091c05193130a6e14f438e86e7122105e6003817912190ee600388e50e02033413a8277115e2454240875b108e0ee443685371222243437393288e0724bc13a88b48e03079c0f281db11d209d445546dd923e244c351c98101991996430876e8bc31b9c4ad451d800e07f446382be831f15a4066836b03fa07e43af90870fd61f8c0dc818f10a5106e29e8844830f061c13b841a88b31b9c80a441b830e09d400e801700ea07ec6c4858d03f216540fd85f31cb1061e0c3841a83230644497441b927a07ec06681f90836242c1008e38883707f40fc8bb7126a13dc4674187830e07f40fd80071b7a03344ac834d11e6106c13c8957019623dc46887e31fe2093c10082548837061c4ac834d032223aa12ac91f11c906460bc8006830f07f40fd80071b7a24940fe81fb000e36f40c3891b019a092413d81fd03f6001c6de80cd1162032c47381db0c6e091c051819103631fac3c580e900d223320c8c8d11251061e0fe81fb000e36f413c891d02f318fc3e340eb8fd221bc3f5878b019a07ec5eb896921a9001e0c381b102f2001c075825502fa4a140c882790f8e187420d891b12761d3c22c85150a8619942f2893c89e3202c8e6445981c624e42a481db169a1e7444c91af0062491c408441b8f8e187420d892709e2152c4b0441ba1461f9443d87e30fae07643a980cd03e2191c9a385e10bba179449484f10a860e1c36f914f219a1c0c34086070eea46ba12ac191000e03ac12a8459069e0de63a8892484ab06c40c380bf02f2103c00380eb04f21f1c30e83790836095448d8923124a1b740f387ff2191095620d82790f8e187412a85db0a3a14dc332875326621c1a332c0cd127624dc32387d28a3b090c22491832139095636f841b04f21f1c30e80170a3a095435190c90a6e4d6a12ac0cd127624e449b892d0c8e1d3c12a85e70cc91a8e066875303ce1c1c4bb89410fd2191c2f3886f2691147628e85639c6624e40f088ce8a3b1b7c20d87c70c3a147449d8939126e212423a893116160eec425451d83f24dc43e3861d019a09243a990c90e0e14dc3f2844910f60ff43818b0b097e247c4a8895d019e243a1bcc0eb04f21f1c30e80cd11d2239c47a86df0c8e23cc0f3908b0aee43220c3c1b1000e03ac066824903f609ec70f8639250a091c051818711d223e445587530196078c1bc87eb0f161c9a0c3c007019a0924075827b0362387c31c92850cbe05e40c3851d12b23a1c8d7880f0c45147606681871186032c003892b01d624fc6ae824904f606c40fd8639048e028c28e80e90f0a1e642b190d68a3b061c4aa88c2830f03ac00381b1030e22cc78480cd1166032c48d8d5d049207ec13d8639048e028c07487850f321ed455f418781d6001c066824904f606c470f81fb0c72091c051928502f21d340c389590c0e02348d78f79045d061e85187e30fae1fac3c5879b0e9a03ac6ae8387019a07c42788163229e43342a48187011a46bc45e80ff1016032c074806700c61dba0d8c0eb125e001c0d880eb019a092413d81fb0b1a166c320824701764a1438041b1929e001c13c81fb0ea606c4123932302fa1c241a787070fca21ec4a486df069e1d4c44891770d461c120d8c00704f209140d88e630a391fb670f892e8e4f03a403488c4831f1afc97e4179800e063c393817912fa0d3c49241798e4e03ac94280cd049205e429b87ed04f6090c0b787ff069e21ca3ffc92b0a76248a3f6c0eb250a387c0d8c7ff129d05e639380eb250a07ec3f68e1f0362091c0bc87ff869e24720d8c94f069e06c23f6c72701d60334124827b01d64a142c6859b03f602ec123864108361fb43a8c75112411fb61a78975069e1b84857883f0fda20f448f89188ea313f4466472781d6116649c893309fa233a20dc16f0aaa090a0c7c18f000e03ac20d893f11d2246c49c845904ab033412485370a7624dc497816f1c3e095222cc0eb127e1d4436f81fb08b2091c30e9177112e1f8485789371d0603ac2aa892e88b30314497441b831e001c20d892b11f225f422c884d03f6091c74181790b1a1ffa22cd0870fc614dc22c80a30e4e090c0b7887392ea14e44b344598ebe15a4066836b03fa07e40fd884d1eca37a46f58ded04020934198891908b2214a426c0c5129d106e0c787530e0e1f9443d841b109a21cc0628949112315144a2484d831e1d4c38387e510f6106c426887391e61514477484d8ea61c1c3f2887b0836) (ReplayFast.packedGroup 6 0x266a424c2ab23b921167c6882523ed20fe2e583d09007134c4068803230d0c26184830314f504d601c8134907b17342fa4831830230ea253c4a70865204633a9006901f00d45f6480d89a63f02405c4d3249d1ffe355858320151fb64d789a70a7626a23cfc79f16391fa67d18035242d1f961888be88ae715cc55947998f3232ba3eacb35166213bc59c47d38a2e3312186ca070a8a285a182c305185629f41868b7e8f8f1f046538c9f0a862c8a3e0c7c1164e14ec59047c18a7a152465047bd8f7a151c64747bd964214e458f47b582ae3d3a1b4c04706d11e7e9588b028f3b4584513834f145118c618b8d1b238a0b9c3998d408c5318a4318832c8f3311dc23c8cc88f1300dc5dd47858f0a290c2848b628f0b13ec27e8a488ef331047a047758a0613f465c450f82160aec09d436989a6055c080850f10621dac41283688edf1a042d586fb0c0a1aac43b8f890f8631a23aac101097212423a8c5af09921be43b888808e9b472414e400b8016052426f466b8eb619aa095c0cb02551cc63238d548e4f016c93b472185363d6a384c0dd004d1c1e06080b3065d1c163458703907240e2380cc4108d24f8a095c48103ca407a005c4dd1e821b1414c40018002002c09546f384e23272375c6e70e311b8e02091848dbb173c9b646db91aa2962361c8d526491a8e46a933a875723541d541ad91aa06b2282c8d50a09199646a86ea8cb32354406417391aa05ca2f8c8d50be1192e46a90f48bc3235497b45a191aa4f4a2cdc8d5217d165646a92b88b1b23549b5456f91aa4c222b5c8d524d115a646a8cb68ac7235488b451d91aa49f2068c8d501a1144e46a916489ab2354816448d91aa444a1dcc8d521710e5e46a864a86f32354390434991aa3fda19bc8d50dc50cc646a8f72865f23547ba402791aa009a196c8d50b410cae52a8a5a86533a646ce42fb8b5a1de217ace591b11005e00b844a859b2edc190427f8a6220a212bc033072d07260e381c884ab12fc6b2424f86ea2c02125c9ef1899090e0b8834884531b9c65641f183ce144a0c8c09505e9063e0a38658830f10dc2464179821615ba022c0451a91035e0228d2c819b235412480cd01ad003e2b5800e82cf195c9724103a5064afa075c34b161d03a60b4931c80cf0374990401788a215542194007830e25240bc8017030e001c0c7876101d618dc7f1827904ee07ec12380a3128e1b840b385690cbe1bdc066836b03e222d449788a70196079484387eb0fc61e2c0dc87d701d23f3419b806700c63a1c08182290cca188a0c7c01703f238fc0c38243121a07ec00b8e5302f207f472e8331065e0334125824d030e0644497894903ce063a121c0cd002e26020c8c275002e23f20c3c0eb1b52001a0bcc1fb03fa001c6de8378802f06440c380eb002e02ec00381fb048e18fc30e827904ea038c0fe8dbd019a2474381894b0696191c9d381791201064600b8191000e07ec07580bb048e18fc13c827503fa36f4497891d069624040f688b7036303547c7419191aa001c0fd80eb0176091c31f859f0b1a166c2ca8f5f1a62155c1214187802e09d42b1417981d6001c0fe81f905da0b0438b888f1eca0b8a00bc179002e03ac3f68187061e0c4446f4187830e064406682551fa21f9c3f187d11fe2093c12b81b1002d095e48f890c849f032c100824f11260c9c39582cc84ab005c4a481b19c3e03aa0c8c01701d6387c45a4187802e03ac0be81fd03f6001c6de86370e12091a0bcc277002d009603480e8803b09dc19040178362005c06681fd03f6001c6de80eb03d61d8c12485931239005e00380eb0362345c176876303d627340668249003a005c0128d7100ea1c942c98179032222bc4658187122d0646066864706d608040c888bb115223042b586e1226d064606682010c8e224c3de894d019a191c1b587550d860cac12b83290e6105e600e801700ea03341b588bf12e6237448a897f019615ac0b381dd0f3e0c9c0bc402583fa07e40c8802504aa24545db896d12fe13dc46e4255819a07f40fc8254804b064406681fd03f2009417d88af04ab09fc12a42fb83fa07e45db88b9118213dc4544025819a03ac1248007036207ac3b18593129a1c9400e801700ea061c012801d0042005c42d42578d86095c17d832b819a01143dc4257819a0cb412b42fb8d861d54066864706d6215c3ea87c1179d06460c888ac83630334124827a83232414071801d002e01d4464872514b6061e03485e511f505e606681f903f608040348da281d707f40fd80071b7a03341b581f9030e05e40c880eb04ea06c449288f3117a0cac19381d70402032c69c89790f3e23620d8c0eb04ea06c417d84810de506c6380856901d609d40d8819102f2061c0fe81fb000e36f4066836b124e22fc1958327019625fc3cf88dc85f703ac13a81fb019a191c17d824701460ee47bb88ab245a179446043b981d609d40fd82472646001c29b85e126510bee3ad80cd0c8e1c04075837502f2001c30e863f20ee1c0c47581851a8903ae075817911d207f40fd80071b7a24e40d8893b019a0bec12380a3125e02fc4ab87891eed0bee31f892e81d705e40fe81fb000e36f407582470c7e23ac1a6891c81d707f40fd80071b7a05e426a81b1032203341dc834d124e191c28e8957090203ac17d89288a3b07f40fd80071b7a))) (q (q (ReplayFast.packedGroup 6 0x70c050833082eb070c0ba869505d5342e1628d058946298267fc33d02260a7237ac34702e2249c1a141778b6e1aca0bac17702ea1bd267ec3710662009c0e8811305d5336e8e491fe921b05cc4864cd1853a0afa664c2c520ea0a72662c549162932e62d491d70bd5327e1008a68929f22dc09b47bd917a253a2a0c7bd193e32442a08b22996f102c76c4cad919e1aca1f9cf2527660f6c1f948d991b24f841964ca7806a374a647c885191e0c0c1858a86991f323c52d455180761542314c32f25b64f84362862893df1b244f74ca184323902647c31506222932637c651277531961b781d098c30a244854c4d8ec219ec39e938a922b31bc48a8c61163930ee39c87490cf52d1629c8b4487d74d8461d83f707d63bd261fc735244930ee6d883e91b6d30be9108c9498570ba468582ea984b22dc9714c1f86620c8260ace9f1b292fb62c385910d652fa604e817308652f961fb8d9297c70f741ef8d9c97772eec74b83e31b2d2f5e686900e979f0c541878b0c979b0c541878c208c0f181c04684551f0a48fa5e3c1571c052eee1fa83db1b252ece1ed83e71d152e9694c8e8c97471a745594b7f800e009a2a7c371065a25f446192f0890f1a04754441588aa10542a7848695074ec45414b6f8136009a5b4c5c90d9d28e63ce8a3896c71d8438c4b4d919e230c1624b438d2a0b02598c97d05cd2c86020934c962f14245d54b0f92fa0baa3f4c4cf0fd12c0630d832c8937167424d8ee895af23247f24a3b948e2d945b5495d8b9a240c4ae4a2395ae288c0918a3a957f16bc8738eb68a7749142a4853b168528362e593e091730dbc3a588b914192af63a281cd09c52ae630d8658946b1cec30d897c883f107c7c7445fa59228d455c405b80b6117c0e8434981c20d2255ac90304192a968e98298952725f43a549eb86e61d2c36689ea94b307bc19082d903a1002e7e2800a8997132c2678eb09487132c2584a278962133c82b41198232009a509c60b141b1bb41964a07954a1b2419649fb8b16127a4f7c3c10bb1271623b8c24937714fc61f4301979a0c0462141af941e26ec50689c5035e273a186c30d0a7214ec50749eb86e61b747fe49d793f611d450449d38a3e48ca4e6c565182a112a4d3cccb19a2152459c4995969e15145a44983941a14245044981898a131c2608f34879b1b741e6497f9b6a3c0c1f28efa92fb1b2c363832c9097284c42549798cca05cc2994977a02e1d2a487c8c30d6d0c061808a8280b7016c487496d92da1b5c36a8f2292eb0fa476f412d825a37c24b7c96f1b7e25d46dd496f92de3c541ef8f1c92df25d44b7412d9e363c5c712812d1e3125d61ee83f71b7125ce7738daf07ee3b924b7c3e51e2525b677586d11dcd25a600387610b2a1c624b3c5d51a3925868ef88c305c223a4196495d8426192c19881d092b7276c23789d692b307144abc1bf0345255695b89551b220fdc748495587d20fac6ce4953833a065c0e84935926a380a4a8d38d0645253e0a881d085270a4c196494d8cba0c824a5ce7d08aa39ea4a4c2d323851476979851c928f0ac474449458216009a4a1c0f501de07424a0cb6f23a124fe6f18e570062474249ec6650c2924ee04e81d08a6305cc298493188f624c249cc2390c3524de332852c926b0ac4754493398620be45f2493188de2f8a497c5f706460c842e493ae8927160c2fe84930a2a10ca496c32f09bd24ae822844c92530ce4123492791860a62492c47108de33a2491c4711655245e48b892308e233fa491c917174a11ec5d146158c2a10ca37fc6ff0c4524867538ea30dfe39fa48fd16b13a5211611f844c8f1f1994299433f867e08f2096c101030200c4422878f025924760b984230141246e75181811bc524666ee8e71030237f248bcb93171e11d45c849158a9214ec58b491382ea24460b88026921f136c887490d813a10c2485c147023124268e4930491af235c6ff49078cb24b6a318c2870c61183e822860f08952416066826a9207016402a81d08ca707147f48f5f0ca611aa480cc59048d23fe23a899691fb045c34b921891f719fc3aa48f98356128a47bc5af210123d600f813a91e7064c0e848cd80722332258c8f3096238d42648e28896312c42598e2c91e7307c71b48f18dd21c6a477c09b03a11c9e0f590748ae715cc39348ed8ae62eea3c4c5730f111b762b986dc91d715cc9ee48e98ae633f2473c57316d123962b98d1091c715cc88548df8ae62a4a167c573059d23762b9910c91b315cc9ed48d58ae649b2468c57319b51a3e2b9868e919f15cc9ea48cd8ae63e6a465c57324e123262b98dce918f15cc80e48c58ae63ef2461c57321bd23062b98bc6822315cc088448d8ae6123245fc573222122f62b9900884d315cc134489b8ae6226a45dc57320790de62b98378917315cc7e548b78ae63e4a3a5c5730e9507462b981d0916b00dc5d948b3a0721aca458c5831f5522be3308fae915b3edc1ca48ab991227dc23b8ca4849709e412548a984f226d2342ca81157a0d3c53a42858d0a0a12453c4050b9617ca452c259048d22662c585f2912f11044ff4895888204e2424c5af109122461888afe8b0b19fc2c24881902217e443dc5cb080921ce85382711b0121be2c886b890db0e1c632485b80a248a242bc6fb1f55213625783e11005212e4cb899509de) (ReplayFast.packedGroup 6 0xc842a883d305da02bc316863b12fa3224064826b0cb64c32064c3230642072c17582b91a0a1cb2057c27b049212ec12082450c3a154402988d9019209ac7078643265a196c30883b30b460f440a780af0bae379c0e881d313e64eda2ebc9f71e5a3a8a057c9f31d1a0e5472b80af1d3903263b3827b0aa2018406481c5037e098c06f89eb03421cec2b2885113ee3a8c6dc8f2d134e30a46b98a0884230c8c19080531962259c62082d3090a175c108826f20b6091c0fc938f16de1d9c4288b4d0db52dbe99b86c290a30ecc3b388e8902f0b540878b6f03a118ae315805304f201d401b832306420ffc2a882710c7231042258c3f259a091c3798287102e30aa315cbaf00a609e403a80370052416c191832107fe15441388c411bd218ac123885105721de45504851844e4b345b182c5050e214473f8c070a124a42315c271188218aa6f4c2710cbe0c8c1908e9f259a091c9778c9d1d1a380c7538de91d393a7e190862b8c5618cc6b64baf80a609e403a803706460c841ff85511d3e09c431c8c41089630fc9668ec305720bac12381c3175d3b0e2a8805304f201d401b8639089609c482d832306420b14123828719393b06286855e9d7b0ef420e832c9d3f0c8c19082711d3e0ae475dc779156522be0e188ae9d631bcc1234e9f80a609e482d83230aa23a7c685cd0b0e593a7e13c8ca5877627de61789f726fe32922efc8ff0902177a34fc69f1881292e5258a5a99d30a6c97988d4944328846748477197d3a6601a907e954740643a54a27804e043e0878aa293df27bc19b464d857216f225ac64d0bb112c651384b1099a12d2525c315149538ae93f859715b935765fe868d18cb044c0878c65052d17a652d85e90bca2e4a557d35f1c550bc61788a6c8d6b303438b86b4951b1d8c6ae49f5966e26942408b3493e727d44f9446fa7562a34557846f15993a2e21a87c49cc715ac6544c878a3e12824facff513ea11dc6434b479eae2d1a5cbcb97173a11d45cd49b9a55e49cc4dc8475137939660f49074905b0aa472f4309861220b45be4bad97422eac23a8bac9c931ad41d94269859e4a6c1344991821a04d247fc99911fe26423a3c46708ca45340df81cb0e8d292e17f8a4a936f2e744db8481173523662c391ea8cdb19b446c4e2f957a281a549c371152537d678d8df502fe38ba723cb9f1565390e316897d1c8307b44724e399882100a71bc557034d38d619c8e07a3de0a723d0c58f0b12165c30747658f421d925f8cacf05fa2fc2653c6cb0d9a25f420e83d08e5f1cbc6254ca38a8e151458e4c858066329a4f9c9f3190a11e46514c5198a23272636d2150a1a3272628c50d24652d1e9a98c5093a7112c4e984509133164444c492398da2c644918b4697eb0d6c5fa4981992227c42408c928997260470384cb1c192be657c8b3b069e2c1a719c1c103412cb62ce90510db526ae59689ab08ee2d1a716c56b08d538ae62a85e518a538a639d873d0bb114a60199248889314a429084489c4b0a1c1a28e238e7630aa70fd019117538764be859a9c373e7498287789523165c5484df1802a41026f6d38f1adb32245594d6b8fde3de48d748af837a06823b7c5a5115d19be154876e897312e46b545f1800e17c21eac3d50c0d1476337851c8d47001c351428d8dda0a32478c76311e133fe21e8d6c8d2b1a5467f47cb8a3e10d42c48431003e162c25245678baa1d2a155c2ab0acd003e3e5800e893b00bc24e4cfb8c0a349a35dc16d0d75322667d8f408f9b16a43e64a9d8d9a4aaa545c3551515158e00385628a274bb4289458d800e16324fbc9f708ee32242848a9c93ef263c28489f6938b27544e28c2893bb0c544ee429382e20a4a66fcc91190211dc4f849819302337a6f5cdeb1c2e12bc7784bcba33a08e496f4b01800e2c023f2c7e517960bfc61b4deb8956131470d4de9898a457a616c9351cd92c266168b0906b20d6c573482d861e293a141d20b105a0a0a598c2e725da0cc2521cb3103f20b8a25ac4b514863cc26b0c311061e2922621c311061e2ac2541ca83061e0c546214b09970a0d745844c2d969631141ab8bbc955330e41ae8b068b374bb42cd4301985a0c024bac9751dcd0a4e0038293068d2a8e08981d0851b0a341a14851954629cc554885114590f6e90d90e91f610f5e1ed8eef07ae3bea600c00701a12bee57d8c01170a0d445fd4c019ed60d5c5bb4afb96123dac57d429384720a4c1a24b739ac22dca075c0eb1801374e19784e098070d346014b01872e2c02375c6eb02f52f665ae820117b1373e04d823c944f415c51390630961370e5708b7d06b62e526dfc11111cd36e628085450a8e2c9a503ca070e9536c63b0871c9b5b19442e84da992063faa6d2c68b0589368e2f7832c9b2b07f414480269b2707641bd4d91919e440a6b8cc41080d35be181831114b535966208d869abb1b9c3a54d5ba59a1c726aac1310266009a6a4c3dd1b8535168b780bd2139085e6c782171c7d35067328e85043a363a3e6c0330f9934e67328d319c7e08647424ab98e762ae2696c5ad264e1882695c8650ff221c46c64bcda00236c21edc3e707b63bb245dd1df11752a665db8c4122b91de63bc8bb694f72f3453d8311153134761f28d969a37001c0d281a70072192a688c97d185525e61e083c312f114be0b9852e9a1b)) (q (ReplayFast.packedGroup 6 0xacc7014c31862228da495cc4318620c5449546219c22188229ac6650a69356e3b08d5a9c272c6423b8b1294033044500832c854b389c15882a51c25389e71382a31db93c8e19b87189e3315cc0e88097004d23be04b88ee9e2f3d6c1954dc38216235246dc28b11b5222e81b888a96872d0c2a746158c2a370a764c64f27e1247e48f8c1c9c233ea41cc41af835e361a2b7c0070ec215ba695c97d263d343617282e312fa072c3068d0c9a0b072c686442ba2a247242154cef85520acc7084ca78e7617620d7c675035d32960eb899685e30bc45254c2f805e363249ec619013e24f450346079cd239447368e3d0c0e39aa562cac515a213bc56a4c05985e455427e84fb154d06be0d782711872301427a4c3784e23102613c29d233a33ba0d7c1af1b0d30160d7840c97430304059859a96c7001c19b905295ff2c7c613834d18092a265108e7694f34a5c53d49f79e762a0418a8c3693bb27dc18789dc93ef262c188899a9257310c53f460f84720cb22a7c2c123c60b1a1bcc13106f106be28581af0a9e17b42f786730cf2183c54490450de648548ab88c30a19183e2a781af07f619cc138827908ca2acc61c89f726cd06be2a78271156630e434e81af15660e841fd85ed0bde19cc33c800723be183c2cb892b14f22a267a8824694f3113455c80b725b524ae11f892a835f10d455983fb0bda17bc3398679000e477c9b3860f0b2e06bc30d8ab90cca391a0d7c279000e19e433985ef0bda0fec559860f0b2e10d423283a1047608e430b892d233a06bc5b193c3057e440a0d7c2391566001c11d892d233a32b40d782c11eb628d652d84fb0a06295a307c32d0cb21a3c26e41af800e08ec11c892d233a0b047ad81af174211dc5d5454f8a9e09c42028c41080a09e49b38ca51541153e1388405188217b42f786730cf209dc13c80070c1e114422380c3018a02dc0f78a35111e323c1b8854f0b36063c69484211a0a329a51ac60f08a208fc1388405188217bc1e986730cf2197c9d68e51179a2a243028d2d0dee12f42618ef91e15183e1388405188217b42f786730cf209dc0038a79111e153c2cb8a350c1e091a51ac0c3047e02dc21e8a350b3529e6138840518820f4c32f8a790dee2a269d68bcd0c4616b46954a798cbe19e433983d30bde09c42028c411d92112c2f68aff1e2d28e607088b681934a443ce850901911e763ce8a3915120d3453c4f17880a0f4c13880070cbe4eb48ef8ddd179a439c66b87f510c23ebc31085fd065a230c7288c9d0a1a48cc1608f5b07760caa57fc5ef0ce619e477c40c995fe032277cd1df19593b2611f843d275a477c5e68ec91a5a130c6568e769d87006c7614db59b6a055c70c4a6385fe298a70bc8bb1b5135ae2dd91a280bf0f0c02f45178a2e35aa6b9cd731c2e131c77c4f158c0a3942789c8c906593c362da8d809e1325f41744efb8cb63bea781c0ff05013bee06f826a9dd70bf45ef4ee989c22aca76cc381037640c2761c01902f6240a2a6c0110a993a7e0de838091b725f4172451191b61442718d2f110d537a643d90069b7316a42d68f0c9ae7130c2628e2091f323e48ce469f8d3e102a6abc8a70bf1342e087829c9a0b05ec2b94cd998821012534c041275125e64bc90208d5b0bfc53446a799d613dc66c457d8d5a15f43534c8389f62a0262ec56b0361315e48190a69113429c00d88888a87150c50a4c4b9f3a3dbc26e84df0baa4ab261cc69d041a3104107814d27c13066087829a85e3221418582f0981715ac2324bfba0da069a5fccdd702fe37e25c1cafd181617940644b4599c615145a24b7796ee0d3c5de40c981922ffc1aa8c4a96df4c6448883409553355c5548b828c2b2fec611835d160502be057837106410b7616e86af23cd1496228844b0a4a1852588cc5718320d6c58840af815e142a57ccb6f15f22fe461c4bfb86b20d5c58e4b9597f60d4c622445798ba115c5ca4c298e9a4c12605cafd0bca2bfa16ec5b709aa1acc31682dc815f02bc5d7d2c515652de601b8cb112092dbe6058af8944312b42638e04940b128c162456f8c6e15bc33d49eb91d2354a4bbd29115fa12044cf490d9442243450e84791975243623a84811409235e82188518072066c0ca88ec902f130425f8e308e5b3424013464d88ea320a315c3210baf053c5594487890e397a214cea1096e3aa21eace7b1ca639e471f83d51cf9048e091812114590ece74a84ad1d1d08465bc88d682eb37fc2628e7881932bfc58640af815e014c06480f301e203dc039826f0642001c12388171d750326315855107fe02bc10883230642014c13d8075006e091c11a8ab3176e193464440af8c560844191832100a609141208007015e03c407b807302ea18f431f862f12fa32243b38cfd263203240e18d0d212e108c1e890190db90326190897d0cba0bac5fb80c882eb02bc03980f701e2001c122862b04220c8c190855100a605d431681ed0c7625f46448cfd1c82007c68d82dd026e342a16ec7110e162a4a0bac0af04de03dc078824107fe18ac108832306421544029876702ea182495a8aa082eb2364039800701921de497c81b10c1a466c1d9890d058a07441a088b7091a0b74214897681930b5408782d703a2009c47481750e9502be3158211064202bc31e862f1ad902be029905b0c5609ec00382410422) (q (ReplayFast.packedGroup 6 0x1d9c00385b91bce082c2058ab318ca0f040e092df169a073479b420b9fae09ec19082891209070619683c115c5042619182b7089221641d0862f03822e4c3b381870482091400385b902121d0c39e87491e22082c0988f651eba379c0b5840b165a2fdc3c78698821304242248859074207045c9818704820914003828d02623d947ae8f8f02d6280c5968d7c9bcf2efc190428d889221641d0862f1726082e2dc8767000e04dc98781071e6e2aca084c2b7089221641d0862f03822e4c0c38241000e16e478e8de7051a0d0c1a0920f065a0424013820b04f53c761d08241048a04c4711cf651eba05ac5968ab282d705ac0504de7819239fa2a3c0c91e36388c2a3485997261d9c12084490b724cb43208a91137a379c37a8e61042226dc42c4e619dba0a5a42cc245038226f40d38de7172609043b384490b724cb432086f511b2401c54888589bcf2e4c3b384490b7219044de82c51dba0c826edcc99239215047514c99a3960a7237ac60b06de3dc476e86f490b303ac64c885883832e4c224843f18662a443b381871cc2070242cce2314b507063059237087e090412288590aca379c2ad80150342376c0e0831f206e23a416d8f309cc32e4c224843f1866182c91b8767030e09041628e611dbb0dc416b88e89cc315942ad89091bb537b68a892f497270c8c5c9862d089216e46f68320972718fc4ded235089126d64de89b5172504b6621812c9c77014403c4e239e3a1b4478f4b7388d231045b94d5f8ad63e3a0c1c1831abd1e3e915816f0f1d0996132820c8a7f4f8c2348bb0861b0c3429f4dd5a2a21f6a6e9c10d1259373e0038a912336302c4f94bb98d2613724dfc0d908d526f64de89bf08fa2ee24dec47f08f626f269dc36f052933ae41a930f1ba5107e01380d9083d2eae73f81851bc5237646e81a0934f333c4d38c3496cf001c90281ac96cb0a1c7118342962f3b0c7f54a3b8676370a277ca3b162e13bc5244b1794762d945b34ae3a0a22e7c96d81cb029a247250ac4fb0a0623fa4abcc9d0e8d060e0c181851ba9194e235865312ad269e0f893a6932b2b8c5d5453f9412287429f8a148a8f269c4ca85470a9633aa1a9cb1714b50d461a88352948b127c53044ef89de14245224cc9856e143264dd11b23d131f60d2902f1b9d317e01780351afd2fd6799854c96fb02cc060802696eb1c2c38886af1e750de68ef837895c32dd45be834d15c12ec684f8f9d23852dce233846501ba4e123c7d03b245616443c744b1955203ac5de84b08f3f07140df81a0886347249078430867b0b5416b833d039207421aac79f17622fd419283550f3d2bde79282a91dba38ec10d8e6095773a143688e88849f0a9c70140eb95ee2aec12780ea964f31f463c847518bd2bde1278b7315750d4e593835315ed2bee106886b20d123fe47f8aad08f22b32384cad50a9228da1a8c35d06a23022074c0e91991036606c870895eb015423549d586962bd24ced2751eb2314a2ccc9b715f61664240899d13a9326662187db105920ce31f8d3b1c3e2a341de846508d60364419464d9936193464c4f559b0235c269dc7371a753d3608788de9a671cd469949a388ea268a7a5c27506453cee45d86c29e6f319427049b5936a12045c8482d905a39fa79ace611c76086c6c54f33833606540e84f31976e22047ce4f2f953a2ef47ce48f5802623d2583c19502663ca40e849d9966e2c1c0f193a6934b27644d2834d139d3cb64ec8a0f06b62692721c3710c76390a2f0c00703d2178407c4f2981420cba6f4ca8715aa0d6c51b45a19bd210321b1c5e10b4209ea045c08b06c53c4646490069c3f001c31d83370e350cf60e8833d183135d619882ea9ac72cdc23f89a493df1cf44f74c239c3e3faa609cd751b35300e6ef80e71cfd09566b1825495d72bac7888b83097a12fc79b4aeb95d62e0c7a684c31e652ec66018c2296732ce413d4bab97562b942a48b990c7e2ec25cac26b04f52dde5bb8b9506b20d2c6094f21951e01a44f24f11897a12fc7884f0fa5f6142a4c0c735130133961908c459f3a2aca5bbcb7717092ef68e493051889095612a8f3509563d2a575cf2109863c3a571cbbd0a8e1514571863f15d52ef6573854b177a18fc5cd4c4586860d043498838981f12046724b4b869e14fc60749bb937631125a0cb4b0a7e2d0234ad1d50d29260639d8743140d1ee64c087b895b32a7455948819e524c12224c44911024e524fac9f515b13ca68e48fc28d2b083c55a869511753c966d08eb50436393a76ecda10552362a74dd30513ce3f0a708ce0905663ad22e2ce4f0b8a3a6a64ac0331bc520b64168ea8965726ac4d484791655319639d87430e8a281a5edcc65053111262248aee977f0c5c0574449889202ba5afcbb715651126602844904da18f43178d6d215a38e259ccefb1ede2efa577d061015d1126057844920c12426484919c8f732d7c4f88bdb192a1ee46494ad996722cdc5778ad90f722692224c0af06da0df413a8449117e416c821805302de100c40888990b92391a224c37f04ea0db41228e1107fe16c440892eb0b92232418f8df108913846136837f06da100c18f8ab31c2230124f5ce831bfe06046ef44499c4e0db46d2844913d5389e26e8ab293d72a344f54e118782001c31786db256a2d326d2d3051b4a1292621ce7f1d52) (ReplayFast.packedGroup 6 0x59c2658a5315ca221448c42f1980a0d8c1b6843f087618f4120826d08920bc41638ae30be6172c46b840485e30bc4931873322a20d4c0b38ba322750bc64a4816706561a7436382f113ad0d8e602843b04f611a421f84490c7a0d8c4ef9391058e004401c8ae3080a17cc1e0883e86c7301421d827b08d218745598c35128e0d8c6b749df991e25244ebc167137326e47364947928e26ce5018a150f31251e66789a70c8a26cc3ba8ab109f62ab23ccca0b0f32275a20fc947083d26de434857c93672aac657850919651e3e3c7858b207526ae1a981671f023d6a4d1cd051e11257e509915086270c4c5e44947877e26fa419c3a127211f060e181cb1e511ece4d58b2b090226ac4d18b2a8f3312043cc474d9d963bfc7728f010f663b5a1b1cc050876042406282c70336001c120827b06c60dcc583470f80263e1a0c1c1831be91b1e84883bb037e119439b8fe68ccf030c021465b9a0a0b9a2bac4c327390c760ac815b1b0504be097831c893f4c1424f84a5176e097c088455b85320a5c089903086a728d41a98a52825b164436392f081bf12dc9b940cd819a037c096810903d626f41228bfa825b04b42ad80df100e296c5ce85e51ce504b606680df152204b47ad87db02da2364003824122a243645098d530b722b8a2adc12d01be03342ad857504da323a2bac2411522236464792630e6a1ccc5258dd525e1156e06680df152204b47ad87db048245443999263191d04b606f812d100e09b464780cd048a069c29b816714b618744db896d0ab62ddc45085750cce26ca2adc9e70ab5059e0b382af128e37fa157c2af055a38320b3ce651cee0acc6fe412d819a037c122827b03d62fea06fc0cd0c76037c22489bd0ffa0044084876306da09140d3870f03d64564457824121da09b431d862d000e0c7c4be8a93270a0bac67481671565037e0668d17191e037c4db8e6c81bf04b406f80cd228a3d6c89d8fc31889037e066812d01be26dc52d8373048a069c38a870f1e2213aa06fc12d13be037c32d8f5b048209ac5968ab28deb1cd46324561806648ea1a8ce6d1d520abc73f412d819a345c13d40cd819a09b41208245025a20cc2fd89b70e9a2a444038351089226f41bf85b90422190499686f51cc10d4646c89f306a216e40c38dcf16e64a2c6c34351861627448558ddd1a720d448e485611ce21f040c28b22906704b412080cd106616e43a68a910c824cb44af89bd06fe1bd4730821114b627bc5cd495f90661d34403812d246a30b42758a5a8e9b20cc2dc812d04820334136836d0ec618b43a68381037606f4818904b000e2d0c478c8f1156520ce4af8833100e2364224812d019a09b409e8887166d199e2f2866692bf20cc4038a91089204b412080cd04da27446f88af712be2e8c14c4af795220a6c108856515ed2cde7f58d86906711240968241019a09b41b687630c5a18ec1c081bb037a40c44198007168623c44e88df1166e290c42188d4966f0a5459b48f1987223c25a1c5f31b0222642e48a0d05d20a5c59bc211065520ce03f812d819a0db441984490e9a0c5c1bf85b911b22a4432088e90d9e04b44f983bb1b9d04b6419874d1522033418b84490b7226f41628241025a376a594d23515c520ce163904310660b1c066826d100e23646c3854d1fd527466b2840890670b1c066826d06da1d8c31d89d1106648dc3878f1120863d546c34ae388061034029905a93a318ec163904b019a0e040de82411db218ec163826d13a21cec5a182e91b0241746b849d1819a0e040de82411db21d8c1b6800713a21b0c2a786cb11760ba24e8cf1105820b1c2c8828b2722004401c8d4a89d72b8c78240cd84f6090408480cd058e323c5948f5b13be399477d8b2d09d62742596d2fb1f8a312a594c2c7136e323c7364af789962e62575c9f326c52b8e36a86d71e8d0336066807e92c308c43ed4949910e1406453840c819b09ec08482c115c60a2c08580070a0216e402084d5019a252446c87670c8209044b08e0e8a03140457149498c761b0c26a820904822412280c10905820a1c4a488070aca2bac2808af91d052b8e13d92350212410c2a68f7b04823bec510c9f326cd281e509834693df13ec5cc49df93e630b2331cb810cc62e1a10ad06904290a961528e1493b33dbc6c349d1a6960d5c3ea4949821218ec316800712fa090498b86c304f613541048e9305d123c633689ef256a281a3a6c74d0c5a11242dc88f1156632247a089490ef123c613681088e9b0c7c4de874d02121d8c70f859111e20c5c22485b919320b12419cd330ec60db441989f28e9b042418b89bd0e9a0b1412089088e9b11242dc87fd137a0b143878109062e1d8c316836d002a1574120826d1bda1d3446f869113772acc95a84dc933f2bdc9b848598782137240bc9df133e27441a689ae8e9342942244699976a13dc52e4479995611e4645454792120b12146ca211d5a12bc706412d830e10fc61985611522182c60b874c821311240848241048a16e430e83a71efa10dc21f863f0082238417685f904f611a44f1812d177a151a096cea30306205c0968f2d166e2ca432289d884172d2c4dd41c1877a195c23241098646042422488590c5e2e4c3b385b903821cf43a48f11058a001c6f3840b17ee0a2c19041c18212091422488590c5e2e4c12082c50742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc26e87350e8619642d98a610abe09d405787e5058e40c447582568a4324b4559442387ae03dc0788177230603cc2a985211006112c29388bd0842108c003827910161434087802700e617e2405c0f304de4392401c27904ea20a2290c1770e76148471341778f7a0f5c28e8b2d230603cc13c845104ea02bc4018241101620a4344817690531d9c788480b858e059c258899519e22eb478d4803a30603cc31f84508f7b09d428e80f3015e1ef413c8b2920f627ba3dec0af0a3a03cc59482c7057e16cc933451d8a3a0f5e55e8ab284af0f5c3368e691bba38f4737880b04ad0f5e76a8ebf1dda3bc41eb88028a3b09d44148b2d0f7a001c07b80f304de42b405780f1116e00e48c182791a5217e43948071004e233464e8423048e16c431f851d102225f43b38aa2919b4cfc2d8824113451ef646680f701e222dc3de88cd000e00e413c85f911322da403881731c8d233600380f3015e20a401c8b2d230603c446682470b6218bc48386590032247441384dc919b09044e9844b013e24b2414cb2d230603dc07880f3000e23d4414836d06e245fc1778d22905322dc466848d02de06544144b2da43e28d4078846b0e8601cc13c8725134f4b6c559493184ea02ba2f1cd2f214502a673a8ddd1cee399c7358e650066180c2f180a885f309e42378c1b05f2269c4988bd2934f09e423782f926a2269c5ea4b2b84f23034472837123ca0bba255cf691de612ac7834b298ab2069a591c6370891038602680e094af0b6c107496784364b72481c90312cd079e0f38a5703be2e12583c1e9034a04c40998a8c95ef0f8c1fc8f3895cb0f0c67c83b88887110c220871e817b02f45704aad87862ab2571c6f918cd2b860f48d50957f16e422449639b3a055c70445cf8b9e258a55ccab907ee352255ccf4307be37421f2cdcd1e8e0f9479f4a4d87ca37ca0f3c1e103ce2932556c32f01a524467da8910955708ec1234a939132440a546cc011e6527562af891d0ac915d630a9039067d0ece2ba83b28e831b741e7433f95c21d041ab89d48393151423a8b2e8137026c0e48617067d105e04484169107220c7d34a7f957e3d22532c1f900ba009a525c71f1b7a4dea51cc5bb10f1281e0038a06946b09e42fc486f8b0e21ba46fc10f0672237a375c7a70dd528562dd8dc094271bd4272455b8d1a156a3a0d31b16051ce639c874093af16ac90349bb8bca2f623b8ccc11d0914ae2d78770894f045404e852b094d26c64d88eb30b563ad24d8c5a70b4a3ada4d3c47117c1093e72f824f1cfd13ce63a8cd509e6339a4c2c1d5194925de8568cd8928b165496649378ba60f42493c9c9040226c2488c719194e3c8a005cf41001523c676e92de907f0eec605474d83be078c4c946b59a76249a343ceab1ad23662047c08f01c119de4c28a288b33299453f45678dea2ee47174215a3520852149c01f052608f22b0c4ab1c09046632581188a730d049078910861b083c2e890190acd0bc641f8404819b090412280cd180a18fc31c862f0c7a112421f843705e2468c3598687061a0db4136837f137632b2186c27b08d20bcc15e81a70d66408c8d1800717da24dc29c8799121a1ecc4bb830c8a73069c0c183631d4513563ce8069102d0c362a58e8285e31ad460242dd8ac2335a167ccb5058d082e10c8ea4819b033433a8c050c7e0bc45f68810819b03341228241000e16642db82cf0c7e18e416e843f086e0e845f686b32346499c34382bf0cb6082c136820f1b0e275c821420ba4ce0e8400386b30d0e196c81191a317da24dc14f888f16721d3413d83730ece1e644868cad04c234e4738830d0a72082a16ec2cf0c7e16642db80cd24ce2b8c15f42cf8b3216dc0668241000e0b3c91a87fd057e005434692670c6e18b438589450cee09ec16e84d504d60a740e291428cef3b641c08d2b05390b3e2cc85b7059e19dc31b86711df10b3e2cc80cd0482479c31689450b6e479c35787110e162acc003832d0dea0f040d582cf04f6101c76c8d171be2410c668421d9cda365c10e8ea48b33166435ac63905e116660668b29058d033606686390c7e0bcc17840cd819a16dc0038a131c921664316870b0e220e041b6826d1e2206f4478459984f60dcc0668e490e161c4478886b5191e16dc12282410c3a28540d386b92046233c73286430b32269a50ad08515c5284e31b82f2819b033433a8b2913dd282e1de8e2c93df059c1a949df880e31040d747c18f82137a274c4fb09d22cf24ebcf651dd126ae31f82f292bb20d451c81368a7314e42a28c0e929301049c8493382ce1f6c7ad4313862624ca1b4c4af06d1251e8dd8b66928b07e45ba442b9f2e10aa42cc09b1c69099602a82648d931b2442c492f86da2a3246bc0bb1cb1229e0fe89448557131c155400f806a003a419c1f912b9126e2c5849a8e6716cc49746c78e862ae2282c0070a0919b65d98ba480b71d1402d436396662d145a042f1980a001c317863d048a0904178844902120e8421b836d04da0dfc55987c10cda4ad499c868f1e6d0bc61b18241048a0bc46028007058e0b0408586c7074210dc71188328d8f0d8c1638c050c7a18bc0038ae30be6172c20284bb0072132e4838ab286c709041b18323063e09b47978ab286c730141b183a113550d8e1228c050c7a0bc422483632472229c571436391c2) (ReplayFast.packedGroup 6 0x73c0be84eb19e637f47338e6f1ce637ac08083ed1d3114060038707115d13ae22785591a2e3fb2227c41911c2301220cc197042a001c09887e50e72106405983790332064c2468d86883308543f2871f057643ac7b282e7048e451c35886af026204cc0cb8d17039e223c20c827904de32742278e730ac62aba20cc215048e4d648758d17032e001c20c827b0466096411a8027065a17640298d86883308549ac81970e490db655580268633255453d42158a16033405d821515c207a403980710be1085606680bb03d218dc0e784490c7e18b40038215007201c412080f11a36192c8768c0d0e2a0c640f682c11c86477c7a64319a3be237210ac0cd04de18dc0e78197089227420e7c1cf0c7e48d40e78501019a02ec6bc93bd15c1073e0e782150b76268a10ac1cf06322a8c0d387131652091c2dd87fd00261064003879f082249ac1b68e37002a33dc01d80110e1a22bc0cb84eb0dba0f44570832d09c23e7411a8239187e0854329936289d7065c20544198d1a233c8a3825d25ad0db62dd8f8f08d215ac96b868d228d0c660e785bb032e001c8428041018a15648478f7d21d63d747b2850f228e11341238619193a096413682eb04b644e41b69233083e04c418c8d8686db16ec0208f7d210a15642b88419267243c212dc46b0bb248cc20c9044839f1c7c9f584eb20961624020873f048e3ed40cb872506da072c0e786bd228e042c546825a86db3ed438f93eb0e7e091c9358f8f032e1c94275904b0b0e01040ca819b10660db413a826d1b5223b457548339f6a1c7c9f5873f048e49ac7c781970e4a3f64275904b0b1601040ca819b04d620cc46680f90aa2391a466c00723f209ec45b81d1228a08cc09d83310a9d20ce0cd8197015e03e44f988e489d71c7c9f5873f048e49ac1358fb5032e1e7c41984eb02ce3e3c3928c4313e602bc57044eb9f6a09ac39f93eb048e20cc3cf871f24d6065c7c7872509d627cc5cb8ae1015e0b1a419c76303d609b404d81a089d71cfc7ec826b1066091c45784eb11992396472827a919b22bc9f58197119a3ba2472c25926c5233621984e313f513ae0cb84eb090a3ba498282c5254520ce39f88af04d63f647749305058a296a309cd831af637343098dca8e7f1c7c0cf826b1fb2001c559870709c24c141088733858a0d4a329c9f307761d1a0f8c1f106f5140631f90a4832f140412280070a02194c0c981990e6602ec060819723f202cc062819f26b21cfc24685b31b0243ac54982bd1a2e166c41989f313e120ce00380d906911cfe0988a928ca71ccc28080bb032e47e42d980070e52226497585f3165e17242e580c50e7e194c7e3473f9f22391a1a4c23f172909ae39a8d24832f3f6428080c50e661ca47ed873311ca140438f8197033a02ec8fc8789119a3ed405980c1018a23ac003826b0ec609b438c83490e7e2aca1a4c19d032e02cc06080bb080a172c2b9834907a109ae8fc827b08d227cc419890504d627c420285cb19f23ff24f8c32126cd239639985f89067097c41948cd847e140212dc25b11c921ee8fc88508a0314042d993eb1809200e1e18ab28a031ccc401887b0a0247e44f88a21119a214438f4a218e6627c440180390a0221ec12385f30b961ca40038d1704f608cc26549f18e6617cc2e587330bf223ac20248e58d7a1e9c13d45018e6617e447581770a0121ee39985f30b9217e497588990e5223ac31f8b23019a345c43d88e51656348a43dc5630bf1200e0d3853715461e7c71b8b2911d61ccc0038a210bf217cc43d92a902ee176c2f988990b92200c71689f11902324c9308c909547071c7194a45819a17e2510c7130e1a23242f948eb8b6a268c47591a110f22ca2475c5b51346460c4758d170e660fec5228247154609ec11a8259046645345968b2914412cbe389870d119e3c4a596c5b51346001c82580410ab24fac2268907246643c42b84aa38ac62b842ac91b891d71ccc2fc91830b6a268c4758a45819a18fc91a8ae091d716d44d188eb048d268e06280c10ff923ae2da87330be6172431a91831132090411f8fef119a3f6472348cd95260af40d387130e1a2b5a462c4df156520a63668ab2902309c4853480b96be0c8236cc7590db11cce60286370ec2001c062855927d6423c7ae90eb0e3a16cc4628337048e172c1388c9d08da1cca401cb9f14891cce31b871f21d64d64462873311c20314341824718a21132399c0070ec218dc38e871f0b6616546c2880304ee202c0d78c491a261cca405cf9522ea069a401c6370ec209e400387e50e3a165403e47e58ab230123dec27706451c963b0867a8daf32141ce46599ce24c0c7574585991a1b5c36a8eb4867b0cf45ed45618b16161c92a451d8a3a13142b0451d9d1e12bc70043e98cc20fa4310448f87121612219c48f074d108e0e181eb06da108c0d080f30f11108e0e181eb06da09d445f43d784f201f2178c2f1081905de0bb83ff146905de0bb8c0487ab09d47f641778a3a460c07b80f101e609e41eb87bd02ee108c22585b1000e17e444c87291fae2044975807300e21724472844904ea0904466888f08660b1c5ed8e6d07aa14e407544338b624bac472881c88472acc596842304f222643948433003e129432c422f8c0a08ba32ccb2d084609e43948d010e4a3d0481f923302ee1ef41eb851d2306)) (q (ReplayFast.packedGroup 6 0x22dc0888dfd109a39ba022c5c310ba219442f876b10421db47e090cf0911000e06780f31bba033c050818f01ee03c4038807302ee038c1e9804503f602a400180810112009c0878db907321fec3c080ab028222dc0a892a702fe05c20a8c0f701e205dc02281fb0152020401380890282044445b8003001a36e41cc87f510c21fc441280e31cd639cc7368e751bd639bc8da8bd708a6124a0a0d1571a8d043e0678e668153038c0b58e66808b038c022816b1dde3bdc76a8ec71dea1dbc42e8f8920523b7a022c04504f2038c00180810112021404180871a7e3b2c7668eb91a7a39547638ecf0b52170c1cc87cd0cc20fa43f987c917ae17f430085ff000e1db40ed845317d2009c2f581d1227a1d5c0a0832f0d822152050c0cf01e603dc078807100e605dc07183d303fa0cd42a880a10152103c0a88081004e043c68380871a7d05ae6dc912082a333cc6ee91211ccd02a605083350aa2063c06780f301ee03c4038807301c605440548745039a467c27040a9835607f408780270102342414e868d0151054607983350aa202842258aa081430cd40fe818f019e03cc07b80f100e201cc0bb815104de09d412091df021e009c684816b0142070c1b381b10e861cdc39e88431a160a5434683c11c821c6a1e0c9d507d90d9e1b381ab126e0ba21b3cd0b233a164434884e107a1054607b80f102ee03cc067833500e601c420791df03fa043c013809d03a20d9c21d818f04de09d431e863f1a360fb450383c1174605421f6ce6d1a7219642bb929086cf03dc078817700e601c420791df03fa043c013809d0c1a063c13c827506ce19042ab903111c234e21b3c0f7031e0cd4078807300e2103c8ef810f03fa009c04e81d10b162a840d583bb09b6336c6134335866a033c038807307a60d9c73680f101ee03cc0bb80e307d9103e0fe9157013e289a1f6c1fd23be043c013809f02be39ca1b3c241066b063c067807100e60f4c4c083350b724fb430343359cce03c407b817701e6038c8ef810f03fa009c6ee8081006639cc2d4911e8667059c52d42e58cc239d2110d06b02cd063e1378c4102ee100c039807101e203dc079917d04de45ec855859105ca063c11085d50b0e0cca0c7c1f9021e063c3968c188667091c0fc93ed0cb50b96039826f21560b942c387fd044203cc123807301ee09bc85585d500e245ec289801f22fa18fc19942e582ee09bc71c422181ee09bc8bd807301e245f403890ab1f7e175c0e8418f83f2043c16f893b004d05c66a68e1882c7244c818415f9cea37747348e6b028b198420a40cf84ea0bb407980f701e201c403991cf111e323c0c781ff02e2033c0b1831502be24ac1378b592156310482c85d50f7e144c00f82e5187a05141108b0d0aae0cce5f689a2844307548bc416384f21d940678a870bca03c40c781ff000e323c44782ed00c209bc4db8a412156161c505892b20b21eec3d58220819f01cc03880f101ee03cc0c78007191e223c8e782ed06220c3c0678a370c96074419882df066a058c1998ac8866b09642ab90ab17da0b020b1c51500e603dc078807106220c3c0678a3704f2063c0b8832504de155c3b38c2282bf03c4038818f27060ed423540cf86220c3c039807101e203dc17691cf111e09e43b28c8f000e063c0b8815f158615b43ae8367158e1fac3f187e1019e009c1988513225a1afc3658ac921561b844298645156211a4207841b1505033e13c876500e601c407880f701e6063c0b88ac70fd61f843f1834d03b2058c188830f05da473c4478c8f000e057c561856d0eba0c941b38335159222740a081b906660964242809f0e8e2924067892a866b1f5c2b68367111e1b847e690b104fa089c19a8d05081e14644fb4335911e473c17681d105ce027435f8b7310a61914495415f8d9a3e9c0a7851304fa074444e815f0c962b2451b86e1069a2b1c3ec833485cb4b3c4414171800e323c44791cf06ee0a1c1728027116e04440b8890a85cb323c98c888e831f001c647888f05da01c4039818f004e4c64172837786ee0c3c18a8bfe86ef29dc1888a7085cb0bb444781ab05ca0c449a542e587da1cbc137888f05da06ac172934a866724747f642e59ac209e43b28647069e0c3c3a7807305da223c647818f00e2001c01380f301e23fb44fb82e5210e2a0a172c1ab158615b436f87eb0fc61f843eb90b306ee1afc56482e5123a09f419943ed800e323c44782ed07da165c2c588da87db0fb431f8fec87db0fb44c0c0f3048d0fb603982ed111e323c0c78071004e07b40798177013e0fb4120823b130215444e285d9065a1ac49c849c5a42625f24dbc28b0259268e16082c727220b7c5468d1a9303112c7f6490584923faa47bc73b0e6a22ec52b46b58e6a0b5c35a48e58cfe4962470c8e511ee0d344708a7c91ef238453948eb819a429207cc1bd039602c407c48e5964a2bfc2818a2c91c3301c2818afe91bb260426e48ab91560c444e248cd936e1fda419c4cf11ed1fa62fc8d85035d1f9615887e88f3f05dc1ff90dc8e7f05dc1ff807c8e7303349b7471584da02ba383c63908910fbe0ab84c507de203a35ecaef12620332329c4390271155e2ab8637818a30122abc215039e1f94287c451180913ae6778ed31c41113e47a905488331b9486043ed88320afc2278557260a10640cb8215053e) (ReplayFast.packedGroup 6 0x477c3a541d1a3be074239bc0cd048d04d609a88870006330a19ec33d12fd1cbe397895b123d1cbe48f847d13b51cb68ef81931aaa06642b946b78816494a1b1c36322c6338c9268cc68d43477c979868e8c67477c477823c8b8b31049c28ca888c709e4066850a88c309e406686330c720e9a125c24b168d0c6e25d933282f31bec52e4029a3be0adc085841903f61cb40bc82d5048208fc18d86b70e5e226439487db06760ce456b874b0e32074497590650b4616d422980d908c2118c01482b702f20b4c2fc83d30d423a541cc87f10ed61712350c44b0d411cbe8ef86731476231a18dc2b71e9619e41bf889912c209ea0bcc2b702f20dfc18d472d86fa0c8a35bd1df046209746e141798d6e05e433988988e3b1abc358832c824700e4457411d82fa047454f812314a1047608e811f17311c6e75e8d5e8ddb130c2628e0c8b870acc37d85c28dc31c5c40346df80ba3162149c007065a08f437682928d83477c6c845f58b6a172c1fd85f48d6b16d43fe45498a920332150c2a1055a37ea355c6ab06ea296c2818aa88d5729741ad8a2486bb1aac1ae8b6d06b62dc21aec35d06ae2f42355caed15b60d64578467780064d122ccc007047e030c29c431386261664558466b89a619aa0eac1d521a219da255c43509551a4607f81248d07470462b466b9056462a334c70d0e2622ea328c5cd1c6104b60fc83970ca204b46d6465b8eba364a32ac0511712000c82d464b815e0df4476464593c201ac036898e8c7b1ec40464629806a133c2954625916214aa24fcfb50e4900b62638157005a127a1edc66101ce0f6a117c6030112402c87480ac811b0c9c046822e8c43138c559460d900a15f2300c1eb034107760ee81e1135117f613b87288baf1bec2d587fe8b87150c2c189d68af713dc424456d800601d2295c52b1a9d152613c84488a8716ac3559071109d01be073802b0ef61e0403780091f7114ee37d85ab0c0a189442e8f890f861a046344519886a31b216cc2d91569144e62090a7080d13fe701802d1b2d088e17e820104451386003894520a5136e196833711d21c72255c7cb0ffa004c00a8e2a893f03fc3408aca8937040415988a31f3d124e08b82d30d2e30a21d7c597075d05e60bc890e82c7001c0b1448d8b5a3ec221dc74512050da61f183688863000c533441b8c7e301220cc7430d69015602a8a8483b7076c4c2440f822621621fbc17700f90fb63198abe87cf06648ef88f287cb304c9b842ab8b5e0aaa007c4cf001d0f7e0fd893c87bb2224435437186e2127a1ecc83719d50f462d68620878b07ec78c43c1800e18a21d7c59f09350dce7b8843086df155433441d9865a108458041d797222e3c48b8477115107560ea81d703b2262a1b3cab907c90ca6194836717c62f921b3cd1d1d2d0cf619e8efd07be36da19ec3dd07ee36ca10bc2171cc90cbe1978b26866b0a7c508432f924a32fc23d8cba85cb465c224429581da1e34335425b952a26342408a9684af369c1fc8ed0849b09343ab87591839093663b875f1841070632b8465078a070427a41df9d4a16a474641cd902e4a4423e8354838f09dc05741a5853e0c8a0cdc5b51f4106566bd8a4d1bed063e8ef91bb00aa01644a941718a7648420b6c5490a85057e32a841882a30f9c8074141a086043e08780f30281043e087803900fa01d40668053048e06640c980c50f122af4550410f848208fc0a084bb02be155c123810f0f4a09b40a8410f848e057c08784510072050403a805309763d947ae816d1ffe09c47cb81712302137c5504171a126436c850416d848e057c08784510072050403a805320ba3d9413d914d04621a0c17183af13e639b20a0c15f1eca043c01c827902ee000c0f4814100f620ec817845100a61a0c1718275075e0f646298e7305ca39b20a0c15f1eca00e4001883b03d240bc34182e3034a071c0878275111e05020afc007032a066c0af887b0006330c94f816ba3be12320afc27900fa12ec428837306de03342ab824702a3482411e410f8072460c51c800300ea013c026810f1e6648dc61d91f8821f00e451c8003097644e48c1810f019a001c61f89a6821f00e451c800300ea01340278df120ba42142dd9139230647e4087844d02a209ec2ab824704ba096c39a8cac82a3001c9318d1703d625c439b86b303a226fc2cb8d008283043c7b2803900f601f441d8053119605b40b78683230212ac12b410f8006033207bc033247903c60628016819f118c20140a99942399a050ca9d063d01ce2d786aa80e32fe471f40039262000a025c8c3067901160b984a48007033c02280030aa239a2001c0cf02ee39cc06780f31bba000c06780e307a6399c01985a907321fec3c0824123a23942022c18f019e38f406780f31bba02840678e5b000609040678e51031e05dc69c808700960e1406780e307a60c9c02280711cce00cc890857b128101c603980f3000602840c780070b72343430e80cf00e20184003827904de09d429c80a901e22d5451f8b5303be1e544bd40f1840209345e08a5f03be21d42f28bc481532d5c1008bc28007033c0018e74808b021c01880ff02fe13fc8ed400380061544050818f019e03cc07b80f100e201cc0bb83d31cb639b40718e69015238f473986610b4a01143b740a99c7a038c7398d231ca2057c0fd809f004e))) (q (q (ReplayFast.packedGroup 6 0x199406688f303b2108442245a7848e118c224453b870a169c9284455855214ea21dcee51b5e3b8c7628ee708aa3b82134c43b04d11bc637889388dc3120468f44eb8cea1b8202fc14d00bd0b660e182d8855f0abc27544f3838a13ca1d7c6c5075d00c664280308ebb1bc447747538eba1d4a4a1c5bb25b1250607984ba82bf18b40af493d84da310249dc96b1495076600381d89223001c48846eb8ec61baa429c54d10a524de3188b648b5318c471242ab806a0aaa1f4c5a907d124c60088aac906f0a1c5b7426984d220da458c0071389220e4588e7490eb16cc441485590ea4a3a279c1bb10a913b627684f28627001c4af430193860c4c18042e3991e223c14382e291c739dc4718eb4843337f470482191bf105b60b6891508fe05c2495c89b058922ee0a788ba924b261c9f2474f8e9e01ea48fc0c106f206643e5411d91ce01fc08e491d80822222475cc371b0d047608e8dfc8f8f092c654899c874f0e9c13c88ea874f16e41d38245048209d485285b90006106c84e88d90c82061c503860b246a4a3c4708565216e1f1c741490f849242aa18dc0f30635242e2628dfc920f0ac47054363a46e0d8a481c2470e6e417a47fcf9d05e123d61cf840291e717b46d148ef84720d0a465c6731195237e64a8e8c89a712fc57144918cfe12b42698490919f09bc0f7445788ae34e244ec5bb0d1a0e5a018cde1006238022f8c013003223d42f8467ba14e4e1433d46a18d42129242cc97300ea25d2367cbbf0d9d20ee16283228adb059c16389b4878312ec4d3407580ea20ea199c2c706650b3e16782f280eb216403a856d07fa000c01d88910032006c027804d1cfe192c55984df09c6167439184a5022a148c2a68e831bfe0b1426085bb0f8a468c3cc83c121d5224601d807a9117014403d485980ea2efc2b683fd0076001c55980031be212ec325859d125a20e414e40758ada0ff403a81a980162aca03ac56d000648e401d856d000621642dd81a9113a01d242cc21106a520ee2b68003230600ec03a80511a710cce4b6833290231ecc08f81f88e731074605456d8076460c41d8aef1a7114e646f807a854737fc73282a31cb911b6029846c80f715b403d431d863a36d2297c26d047a1cda1b1c0cd048a1ce43838739000e000c13c81870742427413a824122de15349a7930f0a7214bc1b180c91d051ce613c89bc8d83452c63d45df80fe2b7c6fe421391222c120fcc5df11fd041e02c8f6d05be051c0a786c103f2041c10986271e1a226444582c314a62e9c27b8a5a8d83016440841f98b66016443941078b9a01648538c59020e072c0de81f904de09c439c824716fa2162109c29f00b2429c13086c10b9a084c16f86271eb5224e01a92948ea71d643a98cec908309e42fa480182160adc8a4478981e61e22296c52d13fa064208ac11525811cae14f88cf02cd1c866208d9a8bb317643614547853e1c8205acab30af216d48cc8f51000e4f141fd803f1e8202d439580930d8e137441a85468e57001c01f85b5047e1caa05ac0b5120e24b42cb8c11260a408416247d9a61e2812395c6c725b513c68a6895688ef2104232430d8fb205bc186429583ca0a5211ac23504f511568fa845509e22002168c20111261cac168431388ee0c4a338c47712551636338858c91db085487548e98e1a1c4c3a248e7945a2c942818b1e874f03341d348e38432393a335c5c10cd50176833805d004d237e026804f109d22fe20485bb117d183637d860d27cd237661b81ae91b70f4c28547ed9872361a236c04d08d9159e23581cb09c50f9e1f391bc8a7b165c2b3416d8fda05b450b853d1439221e443817a8e0b4c14382428f803e0a3c11e48d59f42091a3d1ce1313410e5e003839681af035c3d141b981ae06e23bbc0d70eed15ae35786b10ad523464538b308a97234463c8b190a96318a468cca3198a319a467c04b0421232e2d987b106590f9e1f3913e9193482443d43e7809e01341f348c781e6251a460c0cd0472091a091cfed04ee2304176827b03d63f9c39a84bb0246231c18a8a628247166c1748ba10245231e7758aa6918309d446048c384b23272460c8c1000629ec13c87650bce05dc752847b1505230613a8c8f01761782360c6c105e5078e0f1932e917f1adc20448bd8f0a2d82298c26f16c209bc3c24391956e0e4459a4027804e126429848bb840e017a360ca930ec21b0226dd0eb0bb2136a45bc20b1cd922a64548ddc815302a4748420b84163912458ceb304323932454cde50432375a451cde5273e3a1244ed29d063d0b668ef82d889b7477c26d464ba3be192a44dd1df1a1522268ef894e910f477c4774883a3be2cba43dd1df11b921d68ef8b068e83477c3a0404ba3be012a42cd1df184921568ef88de90a7477c4ae430da3be0c32428d1df162d213e8ef8bf49093477c4a943c5a3be0f121efd1df07bd20de8ef8e169057477c60c4821a3be214240bd1df1d8520168ef8dbe8fff477c5a647e1a3be29621e6d1df07991f668ef8ab48faf477c4a14573a3be15ca3c4d1df0f111b768ef86dc8f9b477c47347cba3be238a3e4d1df11a91eee8ef88d08d1f477c34747b1a3be233a3d2d1df11951e568ef88c88f1b477c463477ba3be230a3b7d1df118104468ef81108eaf477c45f474fa3be22f23a5d1df11351d1e8ef88b68e8b) (ReplayFast.packedGroup 6 0x214400d805906fa44ba00ac1e7058200540cac26d031f0c5c435401583ce0b041628197002a16c438f81130b120b7c0c7825925c6091a0c7c1950032063c87242df8c4e10da083c2e7191e041a0f3c5b503ce09dc13689770bf1079e08992890b16065c00a81e705364e3c16f85b10e3e104c21bc5cd00aa09bc42790a68827044c2d8858908261d9c123827121f63162209c197082500562d88015003e006c8538c5904de031c12341139a6e16c43d385cd0b1610dc3748445047e40c41a181130bf23d8c2da819712ee09bc22480c302c62994028840488934ccc8dd90b51ef637649c789ee888b17e42da876704de25da21fcac109de1cc49a544378dd214121f6ca8114ea0d345174347862e24aa172c3d307ad0b4606590fe84af050c16841c980fe117c6fe4025819600920cac27b214e4e14392418380da03340e4416d83ee397a084c913068d01e6688832080db03341f6846302da01e403682ed05ca11241208e3b087e09ec0848249231e28e40d3818309fe39fc852861d0c7e10dc3808b73032a3e9458d8b0316264c2c7b04195832a11148d5877d1f121fbc12b444595ee371221fc3ed06fa09b462088f708370b6496343ed8d7a01e40b6936283130df40f7417180a61d020b6c67500da291203cc0cd00f103760b5807e80f305c41f6806d0e0e18fc31c9197086e10fc4f1846916e6106c03c85510e4235dc9b881850312152c6b184450a8a11f44d7407993c62dcc2338d0f01ba3d740b680791b3505c60368463133901b627380bd04ea02bc13c8449087e0b9484e916f0c7e0904036817104ea02bc84e93631cfe13a41a082d3064113a694883550a0e1e720b8c0bd146901b605e827509ce02bc13c8449087e0b9484e916f0c7e10dc1f685f904ea02bc137909d04f221e403685330e7a06c419789eb124501b613c84e9146224540b885e700da3672274c2790e423a0c585832f9836248c1ad832e89cf02f413c874888ef092c9b144718cf2232a0eec1db03b906ee0e281bb0e8e044c162406b9e4201b4035899288cb086c6bf441b901211da1eec6c113d90eb600388f2874f4a944384363857223f2002c793098a0012182cc3114510476182811c8447088c3d48ff10f9e0b42025c37d00950cf621c846486271d8c0f5826d0b250be62818c66852f004400c82070b350a4632a88b6848b165c148823c819b02f40664213842611f423f8acc8427266423d899683fb13a45a484e7167d01160e881110089042e05e810b2149072610e883d26cd042e122810b039210fc6a285b9017a21e418e8183145628cc27c8a2e839316e405e83ac821716e405e83ad017a09e42fc80bd214a09d412293450b7202f4120862f0c7e10fc21b8d451616042c52181c903fa084c4b78a7a842709e41aa821308e22bf20fec287191d072619e843b06aa0a1c30a410b961609e449182f918360cbc1ad843a817b000c08580bd0392361a0f3c54f052d07261da810b0006102a05ec549074e000c13c854903fa0c4c0c3836303ce0fb405f8275017a10fc4a88003213a2c2c085824104f20f740e4937087bb0d1c7148a0683932be49488afd26c60f940e48d9a83fb0c4c0858275076a07f2189c3ed04ea18b418983b51ada0c82189c0030a92079c2bc93450c7e042c91a862d04ea001c1f689511e960c84587865d03da0b5c2ec41e78216000c20581e70c5a001c38587110dba1c747a541e784f215242db91a3030e042c001869f021609d40fe410b821609e480385cb04ea2eba085c2790216079c2e490068217106c0018275021616c42ed824104f21874321873d0c124cb405f826f213a41941a3900324ca03ac0e9807f1bfe117c9a38ade83cf042c0f3919303ce0c4c21f800304f21682189c279083616c40f38c47036209bc08580030482190446c8a910c160f7405d8ae106261f6c258cf5b06a50f7600182790aba334c8e483dd0a8e12c20f3c41b04f2079c317880689632e5c9b341e78836042c13c907b0006106c13c8d531a8a042c03f81670006351420d82750216176c30e84b107f626546548e8303ce09e43558663161112c613a824109622654741410b883609142d88279103a23c400184eb0ac609e416382c1021604dc1d085a091e309e440344eb800609e447884eb087e1682478c27900060b1c91b85a0854b0a941a947678b9a09ec12c89028553042c8a440738d020aa437d80728e371c6c71642afa05e05ac89a42a5855e0a9233bca231179068e0f5816f12e205ac0d1436d86fe02ba0fec1fd06da000c84e93451b0e4dc419083230b5203220fec00303fa4e921b6c003017642749a288551e96361a0fec0030816001c5728ab281a309bc75d81fd017e19dc00182750cba24e4191826f213a09e406887350ece4af4175841b048e0a2464e8ab3045212947ce40d184de3aec05f8677000609d449c8323081a0e841cf828901a22acc7ce8c8920a2017c478836c81f3387407c8f089273000c20583b51b0d1e3e28188bc8e5b0c7c52d8f4114a905ae01e8007033e064c0cc8945230a0af40b580950f761e3c26c8789127105ae01e8945230a0af4086800703260664396816b127324e428549458a16251c0cc81930f120af400389451271251e622831e928b31cc3964939880a02d420548ef84be3102422c01f1ba5108613c80070bda)) (q (ReplayFast.packedGroup 6 0x24847cc40a1807e3a949b187c51cfe365c701815700da3a9c2d284ff1d52082c05086fb121200b2050c2c905a63d3c72f4049843a00847544023800e3a3407081e302f2008c0249363004216d41fd81d306fa0dfc13b85f311321e5462180a121b60cec162872c8143025c11b834701420caa0e9c5b50042074c33986790bda0f8430b878d10760b5c19043e1865a1dec41d41d3847e176c17687290be609ec9a28079141a18cc0e9843e8093008c24280490042102a03bc01100263fac2c78591116608f2024c179090a008c024840b06fe0df447b85b50d063604339809a809325440bc402382f201b41f093631cfe121401185870b12162c2dd8feb041e08fc621938f00320b4c208823d00ee09ec966834500da249441c804880ef235c84e83290ae9008e0bc83e126c6008c11f8f7d00223fac925858f049e08f42868077058a1044925883a882309d413b85e9124a372203bc01124964e140368411242a10d403b837f05963be2208c0111fd616440368411089a19a4359407780223fac2c8938518a2171403b827a87c30f8400993a887c305e42da80210bee4f7c2fc823d04ee20ec2e4833b0f1905e627f800726ce087462c80210306006400d8c43058e3aa4753886b059216d42e6831d083619441f0826b02f1106e122860f0535078e0708e8d03c6106c010821c883708740c18ea7083639fa0c1c5b50cea060a20dcd971d521bec2d582c71886082c440802c8417380c24d8ea083c70384746806d041600847538e7f0836078c37d8ea883c701b410580211886078c05a824683c7078c010806d0e3e16d446a41e380da0bb45a882470146078c2fa800b08671a6452d41e384f209dc4e08b8b0196078c3ac8a5a883739fc0368ea70042310c75486fb0b56106c016ce03005a397a20dcd831b4e36ac263866e87c33c7c6dd8edb0f6a37fa09cc40b02710db6169837d06fe1a52105d3631882102c1058277277d082e9b18c41081601b4105827b048e02fc8ba89508417310420588f706fa106a070c0071d1a15448c1803b01c2082c1f0806d11220064027836d048e2acc271892d0e76338416285bb2712468a1f0c88b116d082e003820b07c200ec2a880af00f62bbc00c801b009a2acc1be859d125a2ef444d43e1977e10ca105d183089222da070ce8d23060384224820a81c33a3401d91830aa239b474b8ea50892391407083e10867460c7528a151d52310c8c843e187c20ae45df8ea9081e1b445ec80030c95038673684491c8a01b48c18ea50aa23a5c7018e5f049e2134750845f058a16ec8c4868b2346000c381843309764b5c64e84f1036e08fc070827b089a0df41bf85531009117e8c18ea50aa23a5c72f884d1d42296c4a186d11d51112601d888a888b00e403d44138b36223a200c05300f50fde26785c287031bb470084c71d290b7e2dc80cd10f108a601c854d00f5075687884a3058106ce9d18e768123363c6bf82b31b4101263098dc6804307e40108091009216cc1c085f3037a283455941958c22173a010c007036600840ca8c050b6601242f985cb0e5217e41d084ca8367024402485b307ee460c60280cd25d61ca443a8451047e01242d992eb032a05dc6f88b7904f5065602485b31aad02460038194804306cc55980950122024c14a81d50042007c00985b305be142c20285790d6a1b1c1148cf709b906ce0ea8021003e004c2d98c0515660b7c0d98cf710f6109411d87c083671b9c0d942958032004c03d41d58092172c7f240498cf219cc13c80070f62142c4798049180a16cc33a85ed03f2016407381d50c32240a0eac6790ce61ec42858c05009207e400388f30b6619d42f6805901ce10f414a40e784f237c425d80070ce6111c22588b5009e0134424823f04ee1bc458081ef0cca05ec3c4405991ba1012024c6790ce61ec42d986b30cf2012428580070ce61ec4479867500b10126209850b03f209e400386790ce61ec447981950eba09dc0cb81d50e961afc29b84010d36176c414888f1b1a30d40249049209e22843af84fd146e29dc4cd80e72625104e2858271000e19e433987b111e616cc209886b05c21d2c35944138a1607e41fd8279000e19e433987b111e6104c8d38737118208ec47c8c0507421482209c5b30a1619e433987b1000e19d414ac4130d65048632380cb09020a5208fd307023e048457344378ce64baa20ecdef02fe3b92209c5951b6107f60fe87d480931b64431804885bf468c46441f983f216cc16f85cd1b0209cc19082db000e16cc62291a3066e1e32139c31704e621aa16fc1f90572202c2fe82de85df165c20e883e85bf0b7c0fc80070b660654559871d0d5e1bd42e585c7125e391a16fc007032a07e4003871d0b962eba0fcd1030d16251a0f3c5b3152621bc35c91090b3e11c20cac5b317da482423885f28227224c700410783f20c545014059a1d61d2a00ac01500b20654083401580b200542d885b50226079c06181972721079e12388c30895041e02c85cd00aa16c438f8113032e189c94482c5002a0b7c2a981ef03a21d1c4438247016e24ea02cc1e70b16044c2d88fb504d601642e68055032e041c14d882b0036233c85341078226162c49985b11f6a09ac02c865104e209bc0838f6f05de45344dc41e78b62162c0898fb504d60c8c02cc5cd032e09b449790a710d6) (ReplayFast.packedGroup 6 0x30fc16382bf0d1a09e46f8829d004212ec1eb8463259a100c8a8838d115e2acc6028fcf002d05de2318c3e82b705fc5a7411188c63f4a024c463000a3f4c12540058092056c11f8463000a00dc3cf811100020e4c32f8ea91d4e395c3368605098634b2024c0010726118c0888f2b0cbe3aa47538e7f1f5a21943fc8048824b130c2a1404980923a32088c021000901261d38d96800b0014752402d8332064c3c44023806e0442002c02d1bc6176c0ad8d9702ee118c0118e7f0092380c0bf800107ee0fc464b821b024a3aa43fd8e45043a01a425c800502f23a82024c0010bb639fc231802d02b6365c0bb80230cbe0fc443887f510c23eb4311821d1d521bdc024417986c6093a016c02d00020f4c2ed839324de4fdc4aa402d8bb609dc0168d9702f2380c057829082f3000408d8177047e395c302865f1e8a0f42016c02d00c213fc0bb823f1cae181432f83d1000100b62ed802d02ee08fc72b86050cbe349c746417788c63a9a0adc2792402056c8c18e8d08c6008432f8de31d4e3aa440c87f510c23eb473f415b838e0b941388de302b6118c61f92cd0cbe0004019938707321fd44308ea51d4e39b41e8848d0c4615fc74e86f719721bcc45b86d322f642ac75491c51421056e231865f1bc6056c019800082b700049c383990fea218472b8faf1d4d04f65e783048253002403e411187a643741f940f5807214e204dc2d901360742075c0cd01d618fc4ce40f38426096a075c0cd030e01b48528b2101d6278c317856d0d1a07041d540eb88c203ac066806d02220b0c0798393136a0002075c0cd232e061c0368111058603cc2dc82410012245c58581b10c12195c13a8c330e7a00240d3834301d60ed48fe8c8f01e90446066806d057e26ac85240f590b2115a079c06d05be03be15182a11bfa0a9c72d40178f42005a070c1ab094644f481b40a180761d3a004c279014217e40b68e8d01c23a941f880f303be03bc13780a101c6086c9aa8de31d4e0ed440c849d1d2e1fc400480890b821dac17d83b702522d6c27e853081e70384030806d043903be05f8c0481c300046cb81770726028407180f3253e2bbc1378275116e42ac0ef8655076a45ec2c78e0307e6325c3fd878101c20c244b2823d127d038664b87fb0f02038c6f7841d015502860018d97014202c405c816d01de03d411f800701c204441dc8007017a3a34017800307a61014206876f077e0f0c01084a71d1a3a9c73f8ea91f16215a070c0bd02da000c20680211d4e3a8473f8ea90936380c05080bb017203bc07a8888814305b4001813d09fe02f41e980e31d1a03841cc87fb0f02378c70180a1015504f609e829f02f202f4001816d01c2237c746826f213a0f4c07183991d4e1fec3fb87f51bc63aa43c0886910c214a490d80ab1cae3a7464e8e7f1756234c2eb8ea3241a10a209ec00302da09bc13a9345213a04f4289815a827b1e9409e4179800605b4010840c82db0e4c000415b86464d9a09dc92903a104e616a8d5c823f01fc6fe811f072104de31d9342824b326c0554105958a337435340e194fe008467940a7821a25e481b408b820a0a12032c441033e1592024c2bd05e5008e2d28ea6800300047468049005a1734003802303f216d40368065056e02d453483fb1e1a09cc19082db1e82022c2b486790f1a22e44398271048e006486d408b805a043481b80878d261e32032c02d004601b48ec807f02d62402024c0011d1a00b401181f900da3a9c73f80491d521bec032800700823e049d4813b105a0fec422843280cb46e44b5807e80c73b040644049805a18d401182b7000e16d402093a90d6a2acc4228bb7026e0c841b782770be6226481086c8805b008c0208007005a1544057837d06fe01ec027804d00322bbc0019043109e0f0455981a30e862014496404795de000c91c402d9cfe008c400802326c601b40168a39057a4214371840b0d3e121421c8246805b365c7528ea9105a4d8c243806d1d4e1bec72f816d08aa395c12c848506523a5c02385c10a76180c11f8e9d193a146462883251d46114c5d5808b076d008e01182910439008e73f91831b2e008c0108351230601249b381831d4e1bec2d58e6d1cae056c36a82590dbe30e474b8bbb005a3a8435284ad103e40aa016c1d50dc5008e0108351230601240c18227048e02d473686d514b5000674680010076222c74680230002460c38a88b68003008c746800104e2087478693668003008c746806500c63a840008d9700da3a9c0108ea91cfe1bec62185ab1d3600b2032c0631d4200040108ea900da3a9c70180b51bc639fc0bf822f0df63a742558ea30e3e069c2668b3a80c70004010806d1d4e122c7548d97041639fa000cd9709fe09249b182591cae000403180651d420a7c1278ffb0ac204e422084391d46145c74e40639cae07d40368ea71c06378c94080870f6e1dfc0328ea1071204043b98063014e02860bf8e7e80cb0a7c47e824e80034d8c12c8e5703ea365c0368ea71c0613fc12480a11bc64a0404387b70f22000475080e100ca03fc2498e5e80cb1dfc3c880650ee503869b18d97070a0e1c74b8e9d1ff612ac72f891b02ae1a42032cde300ca018c092921b123612ac74e40018f22365c1c481010ee6019425780008143395c0368ea71d4a1694050844108723a743f78f8910ba)))) (q (q (q (ReplayFast.packedGroup 6 0x356a009c2711c3500460019345213a2154004827904de01bc009806d048e01941da801100ea161c2c48055041e3fac1698019047a0d1439e846b0a4a10143e3407580060ed40368279000e398c03a8d81080d01d6123827904ce0ed413a8009107a01d43e3844b0f421144197809f1a0501d6004800304f23a146c78e870cc2067c73c4011802609bc03283b500da091c037827500ea0c84001909d002223dc036827905a6360403b8951081621e203bc003213a22cc3598c9d03da23a422640118ffa412c008820d249601dc9c7407580ca004c001826f04ea4d1484e88550b0e16ec7f5854d12a10196009806500e901e611e801f106a4cf203ac06d048e000c1378275268a427442a83210b52327403a826f048e327413a827901c617cc2fc87290b4616d41e9823d267e02044708e792242377a03ac00300da002413c939926e201d43308cce80eb000c6bb8d9d001201b400193990642305430191ad0f02219c8058f2505722d7a032c01300ca163c2c3827500064d1484e8855000e4dc403a850b01a20c8203ac07911c101962e58003268a4f8455940138006004c2c380650b9601d405e810b0fd101d603780650042004c2c3858f000e000c9a285cd1e12153c2e580d305820b1c1238237114e010400182791aad01960018d870006004c1da85d50816000c9a292c6802701bc001826f04ea4d1484e8855000e004c05e82410d861b6c82f80751b0e35041da83550216019203ad05f06820a1c03a401380de000c1379345213a21540038013222a0cb406f820f1fd615344b240df8b4601bc13a8003268a09e4071829f05c64eb46c38ddd1cca16d401085f9179a0b1c1e98cd7224239dc3fd87f701121bec3c088691cd602ac06f81851cde483473840a792920b1a009c247000609bc0538589047a00647f58d87000609bc1238589047a004c9a2909d10aa00849c840a7800609bc13c85f3014e03ac1da8cb681d709e42f980031b0d029e0018075841e361a037c003213a234c2cb859104de09d49a2806f00da091c11e80191fd62532037c0030b2209bc13c89b7041e01bc12380bd26de361a037c00304de42744698597268a215411e8013003e4cac346939080cb09e41e985f900060f541f540038006142a015c0751b1e00ac743806d08c6399473f83f501d602f40c3402b80ea363c09f80651d0200ac03780211d0a051405383a8828b3a0c015806f004228e46ff85bb00ca3a0430e80751b1e39fc2bb83691cf6051429f8bb10ca622920a2c07526e101be01580751b1e066474285b5028a225c43c806f180637fc0ab8841131905160158144833300ac0328e810332051401580a725cd06662ed8e890cfe12b403a8d8f1bfe066c080866b1cf5029e73f866100ca00ac03a8d8f088210d46ef8c031cfa086c20a8e3f0a7e39ea032c02b00ea363c03280a71bfe01049738879021a28e49d4858b206e3a1426b83f9028a49ec1ec41459d1218740cc8e82827f0fd473f40a78056029c74484c700ea363c0ab8e7f07ea2a3a053c0751b1e055c00385bb0d16494c0538e83095639fc60183f5131a09e462e846e814f16ec929811b00ea363c29b81a280cb00ac0d38dff028a00fc8658e7b027e3a1403a8d8f034e37fc0ab80651d060f8c015861d1d121c7c05341a79cf604fc74280651d0601d46c783e30056187451c8e8903331c7c26941459bbe39ec09f8e8500ca3a0c03a8d8f07c600ac08d84c10302069c58a413f805601d46c78e7b07c616d401088791d1237fc0ab813f1bbe05140378e82828b187429b86f903021c7c0d38b1c827f00ac0108e890b6a27fc44a84431d06029e37c8a9a80cb01d46c783e3095639f460284411bbe39fc6018144805701d409f840b027e01d46a0813f1d0a01946ef80751b1e39fc10d8e3f014e00ac2d2861d07b639f421a8c37076a0662053c0651bbe04fc74283d300ea363c7418e7f0816300c330821b0aee38fc24488230f0240342428e5280cb04fc742861d00ea39fc2058661014e469c0cd8065093e333a053c13f1d0a39fc33085a507a63a0c05385770912206c42f81c10b763d447d88e7c814f04fc7428e7f0cc2187407181b103a607046678f511cfa39fc741857700ea102c01f8d8f000e4b340ea80a71d0214b425487d2814f1a2c05341d59bfe13049c041c19cfe3a0c2bb861d03823a220e9c39f180906c603a8e7f01c6102c8d384411576066c032849f0bf5066e7448e8500ea363c6ff83330436160471f8ffb1cb904fe1e983fb03623a0c0cd806f9cfe39ec03a8d8f1bbe300c09f8435095646e47408dff020200840ab8e8900de20bc248413f805639f44a5813e836339fc2bb81b10a6e187434d81c1897e1be438f8ccc8363008474441a393d6069c6ff8e830982055c517419f87263a148f48e7b0fe21dac8c684d1080e13b20ccc24704b209ec1b68c6c8327055c6ff418784ea29ea084c007006e08fc0844183844203ba087c10f04f2155c91c82f313dd05e66dc8c96821f043c13c84630caa09c465884bb057e42ac8bd82470b1e0a1c11e410f84f2001c1eb8df1097609c40bc88210072043c6aa82c1009e014c55980071aaa441c34e93e1075e24b414e8827177a424c11c8bcb085623cc47a41798aae0b1c0bc85bb059d05e6163802102f205dc1748ba1115d05e6163802108c6) (ReplayFast.packedGroup 6 0x9ca073c08704e21a742f785ed033a0014231829523060ffc08786790ce6008413b82e5060235cc1d680e709be07bc26e8273038600dc39d827f0f4207642af40e78cf20ffc2f7867305ca0eb40ce8271010e460c002869d04ee0c04010810f1ae6078c2f684630412159407383df087a0c22104c5ef033a0014252842104e5021e2f785ed010e1114087854c810f09c461c8463035e010431a808704f207bc26e823b03d210948dc408784e230e40d780410d6a4c3c11c90210d8a021a0cec19d08c63564559420788c630fc32793f1007e2dfc0a28289186e0baa0cec5ef0c9e2acc1d2838b0d1e0eb41778c0482c730dc174412f823e222208ad30503661e3203ac31704da083202bd359059d009e5598007825e01d415c86af0d620af40368501018202cc11f80270ae2001c00d811500ae0f1c1e48849085a058c08893590c3504562b8827b09ca1b943a188ed0c36212406c842c804f04bc05980c1004601d403686af0d620af408a819d12b24d641c7813f06420a74104820702c60444013815f1e1e10b20cec0750d5e04bc38681150e260674134802303f20cdc14c9362866f04bc03a82b90d5e0af401b89410a020cdc08a82a0866f00dc00383cb009a2124476411398be044a14cc251279607d2097c29900ea04bc0cd82b90d5e1ac4011813f066e2edc0a7811f04be08243dd81d3022205ec0af842703ea238473f433786420a6603a806d047e069c35786b103f20c5c13687630636083419b829926b2116416785410e410a660fc802311d20aac14c433780da09b40d38317041a0c6c011873b0e8643ac125855d0c36109c14cc1f526c504be03a82b9025d01d603a812f0aae066c3468299047e472467b8f9c825f1ba411f834280eb008c03a812f027d0cce1278b8c825f01d42ab819b20d6069c670831f176e2a649c2892f19ed01d62ab819b20d609b40974003800601d20a0c003028103ce00180f28663000c4084119800626ca003c00702310cbe00183dc865b000c4c142ef800e0bba15ac0030569041e001810683bb000c0ee418980060622180c00306010cae00187b8808b001c0224329800e1c72184c00312050c16003873885f7000c29742f3800614b211ac00304690b96003853c85c7000c1f3408f8006023a16fc00716f90176003805c85b7000c39b42cf800e136a013c007004d0aae003856a80d7000c03542a9800e3552152c00311550a8e0038b0e8543000c32541cd8006073214ec00306910a460038874850b001c6ba427b800e284a13cc00710f507c600181f084eb000c3a641db8006076a139c00319bd09be00184d484cf000c49342658006214a12dc007083d0946001899c81b3001c06c424d800627d2125c0070de9090600189a48473001c5004237800e14d2117c0071815088600188208427000c322420f80062772105c007106d07ee001890c83eb000c4f941ef800e24b20f6c0030f6507a600386c683c7000c6f841df80061e620ebc00719f907560038c1e83a7000c3f041c9800e25f20e0c00319fd06ee00182aa835b001c0d64191800606420d9c0070cc905ce00381728363000c63541a7800646ea0d1c00725b5067e00192388337000c90241998006278a0c3c0030bf506160018a0282cb000c3ab4163800e0cda0a2c0070661031e00180c6827f000c13d411f800607ba08ec00313250446003832c8217000c50d40f980062792075c00313d1038e0018a0e81bf000c4e740d58006212a069c003138d034600189ec817f000c50440bd8006265a05dc003131102e6001899a8163000c4e5407f800626b200bc003139100460018a1e801327e4001c0bb002202fc00b80bd03f209d41918011016a09e42fc826f12ee0044003801704ea0c8c05e81f9017202c460f87d703760ee413c85f90012000c0338931111a2fac27b807e817b0044003801704ea0c841918003017e02e4058823f183e02f49b8893711c102f61378011017e000c620807700060fcc2038c4f017e004600b827500220c8a05dc0170176042c7a5400b80160a9203fc00904f2193200bc275002e02ec05f80df0239005e00b80eb0a15005e001826f01be034c28580bd04f207ec1138c05191e005c06a80e324ae404c03f85df03920e841cf8dfd26ae1c6c33b87e30b2e191c7f8825103fe080407c835d1cc9005e28580d301be301464780bd04f2044400b811f01a20722088c2f30961005e00181e915c2113c15480168217000c2f040eb817a091a071c003017634d2069c0e3191e034c7f640e38a16301406f8ab30aae09e40e4811f0862034206fcc0501a702fc00840d1801211d49bc87752771005601080148137361c01081b31b4101f6001807c81031a5c90640778816431203ac25911ee09ec18b837d06fe09942e8809a8093118c0108c3e8047012401080228093008c23189690a15008e01184631899008e024802300cb00dc20084028093008c138856f0f7a277a011c0750aae019413c8049237611040118954809301d4032876108c601242208111259a0f341f940498ec2012203ac55704f201dc8dd91fb00e901de2ab80650a6e028c3b082790aa60444002856f08e61e8c0eb827702ca1cbc53d824d15d101d6231876104e2155c2b780490cf608fc13b80c302c60cfc9b8406f88c6127a032c06508c61c7a032c4630042)) (q (ReplayFast.packedGroup 6 0xc8a002cc050032142c00981b7000a1d8411d89df073e002c44e812d1b0d002e00c806f0025001600c8463000a071c602850b002601840268db9036e31bc37b83d30016197c01983990fea21843118882800b142c13b8004802709dc285801b0032004c057840c8027006c009850b006e2acc0248062806f142c002c1570009006e009801b0abe00dc8e4805c806f3014009801b0abe10d401b849500bb032401540378026142c602801b0abe0e8401b8f9d1e82053c2918497093212141e2818901c100de190829900bd006e2858005033a0bbc559801b006e15447a040378036053c285801902ee102c0b1801b0a160064205850b0786053c8288f9d180a002c231844d073e0e8400c81ef0026067408f8117176e1de401b805d075e0dc200dc01b0642017e00c850b13b2102a00dc39300c20c84026401984ee142c2f685ef011e07e419184630642002c3158019038a0154073894d1d62142c2f685ef16c6004c602800b08c61134225855f07f608dc7a081288033023c28583230c56004c08f8c05033a002c23181d100320adc48e805f08950066047850b0bda17bc0fc832304e202bc1908013180a03ec96180930032006c0bd81b30f1a0b5c1624093864205cc70d8ab2811f118c28582eb00421382009c013011e065c175408f84e2004c08787ed1565004e13b8c050a16024c057808f073e102c6728ab30642136482882390025024e285808f07f609dc5d7408f8a163014231800b0896067422885552466091a02cc059273101de4838eb680bf002c231827118a2091a02cc6fb1e4900de04c809d03a5008e485804c803b0b145df84f28017007403e819d0046118c02c8037000a002c010827705de04147328e770df639d201bc01d00b2043c0ce83d3006e0a5445a8cb1018e014c13b823f000a0bbc02f82291bf9017e00e8061009a118c32f81790c0e1fd421e88610cb234e437f8e7480b3071c00e403f8ffe0d1a00ec27700ee0164285805f033a0c8400e803d261e153447f401d803a142c2f7805906460c840fc82c505160e5c1d68289050e0b5c231807700be17b41e980230cbe19e43c681b30c2e1f341498af91b1e00fc7434077818a016400e81f90a16017c0ce800500ee05ac1c0827280ef01dc02c801d03f2142c02f85ed0bde06740cd81a706424b8c17882c51f3a1b3408a40778646016202fc01d00b207e405a8322807f042467d8e52803b4e5400e8059007e0b7c02f88030815017e00e80c5218900fe13b816902d6008c1908323051231846b582c4803b01dc05b8277003a00fc11f81ef000a11040c880590046023c00d80b3012614cc17981c525c60c8c6b58951035e017c3ec41af839a4dc2049c01b031205140f78177102e05ec1428573096a0c8c4a682b7057209e41cf8da5012502ce01f801d00ee02dc0a28277047e07bc0bb805906860b4c615408f80ee09dc00e8059011e193c19e82070645023e03b81ef003a00fc11f80b716fe090c02c818904e209dc0bb80050046023c0eb8c3708160734015401d803a0162049d3711b360d5457c83670966286203bc05904ee0c8402c827700560c8c15a809304ee069c01f80230416032202cc27700b201dc059803f000a05dc0d78191054a02dc1778b7308250a9600282a51d920ad20d7c0c51fd9055e0ce82ee816701dc02c8277035e30dc059840714f502ce03b81af186e0fca03bc05904ee09c403b81af186e25dc53c40778042016413b80b5191d01660118059007e055c03b8021275202d40058f811e2d01de0ab805904ee09c411f88eb1b0e05dc03b80c5087210ec2a680b282af016413882e91aca01641748dfd1b1a1adc0ab85bb1cee059c16384c714a50ba601f802305d24ea202cc271035e30e402c84f4816700f410688d1016e02cc387931911c10bbe107867115050bae28582e980162aca08bc463022e1a5c96f8b7f072e33d402242e5827e0964062824685b3279c09f403380663772026c04d1ccd068e12581a2809b3634000807d1122013c0268299059f2acc39181188533460c0bb855100760a540d18ab2852710340fc8a6084ff0c743778a4e84f700ac0ba427988c62c02134c0db117506ee2c481ba837b06f416c423b88c642a210ac1112029082610a8fe283df118c96641e98222404a00fc01f052507667878ab28377165c182414d899e203a0a4c45d04b504a6251903b05890446066850a821300ac73c40fb8742199a073c8d3222a0442043c0210e7e310c8c18e8d010e1bb40368f2b1e8a0e743f8876b1d52380c3368e9701f6039c2688fc11c8903ee8c18e8d010e1bb40368f2b1e8a0e743fb88690fe21dac7548e030cda3a5c0738e45101a3f0475084a31d52121c72f857b0d51039e8c18e8d10b640fc72f82c90375021e8c18e8d0dda39b47a28c2d1d52380c0ac87e5010e1b5407d81011fc21444750867d23d9021e1e9812880c7002c13b8463259a06bc20183c300c604240648d3880c7118c00582770356134432f83d31a72220c05488a9006620641e887f10fea160c41288611f5a1bfc4718659139a018c7b38dfd0eaa39ba024c00b186e100a005c08701ce09c461c81af0bde01248d18635058e002a024c271187206bc31a869d0bde0674002846304f2137c26e814d0292012413b8301151207645bf823b03d2109460241d98742) (ReplayFast.packedGroup 6 0x23d41d081a2829711042014147855e088483a41418aa6116209fc1e503c201e209cc093180a08840f94129819a045c0f3812901de1f6c9498231174504a6094824681332a1c51b8ad50bc629da049c5b50132172421b809307f60e4c55980010ace0462095c32103920a12039c1a9042100260b4800880bb01cc18a82ff00b9016602c9370825300f47c080ee824f09646c340c9819201ba08ec32301ea0de44a8410d8646254416280671b29002e005810b14f6083c23f816d0216024c03e8318821730d4181835315660bb44478fa7051206ac0668f410d3a0f0c16f88a482070444228409d828e052c16f88ae802b005404e41018a1201e207bc4411b3503d6452803280970dfc02540ef858212c204ac095009211f400840ed84a6018a06bc2bf01de0d4a01fc0b906fe0df4395803f06a502f69f192c68173059c055c2c706a50216318835280f3047405e84fb017101de0078d8c809b072c09c403580f209b41904023801e033401a800f126a008a01ac02300ee00d433080fa806b38241588eb4804716141638a5a801f018402680f51bfa00d401183d3019a39d42d6839b0fe21dac1c981e3001e377445a8cb100a638f47348403101a3f0473784d1022e40da007c061009a008c07a8dfd019a39d40078167004239cc6908101010700d41e985ad07361fcc40d876d0ff61e043c9839300c246ac07b80ab001a0214041812702aa054c3bb80d70f062054076866107d2100c2bf85ff076217ac22d8509090504060958dfc801f0334030804d0726028c07a802307a639d4080850f00c201340f18dfd0b5a00d41cd87f1104a1fdc4348e77021a39bc7c687fb0216003c56e81030949003e7378e771a4237f433e8697092e4d7431482c31cb62ea400792d28217042c737410da726239427b88fa82030334030804d03c603d46fe803500460f4c73a85ad07361fc47c6810d025239bc0808e99025705fc732412995e6040c67b410d814637f473a85ad1ce22464418800d01ed042e2508c870207145420b8e6a81eb008c030804d07a600e407a85ad0caa01ec0298e3d1cd20e543f887f70fea1dac4348861101a3f040818e6f09a243c473b85d71cc9040e14f819e81eb033473a402380c2013401184c3097a040c07a8f0a820701840a080228177017405d81211479021e18a86ac80e700dc17e806e80db02e417e8016805b000401680871d4a0e4c03683d327ee040a036c06d005a021c75285e501f501b60168e031d5220cc3fb8869099e01b47538c430afa1bec73f406d819a01f2016c8b500020e4c036802d1d42042c75485af00a2014c7228e97115a2032036c3d3223219b2016c10d005a042c75480010b5e0e4c4c8916d025239b4036831b056e3a9c2238e5f1cfe06b4039805310fa19b462d41299d460a7c085800107263aa436a812905c640d498880530cda027c37e8e7e82533a8c1e980cd1d4e1be446692868217000475484c9085245b4751402b825204fc1ad802a81f3067408a40d1849200ca04fca9b05f231fa04ac47f08f6042a00dc6dd0805001e010850b0036001c21e85530e2e091c08f923280b74f0407d401b8036001c21a83f30ab210f42a987170a6e091c919914d00b6100c030809501f213ec0684095835e04ac45e84fb16b9016e02d8b351692140c519405b83b60fcc02d840318c5016e1239233229a091c113806107e6100c0d78c7701d62d6c06582530f7e1e2c28180f301d9006e0038435087a154c38b8247246613c4382840700b5001e38981c7041206dc010801b234e07040cd88c7000e0fcc2038163047e47248358332800f008438981c70412006c8d381b7118e069c04a81c110de06544748955081a058c1e786cd000e08fc2ad827e80371c5c0e3851f036e027c884842f037e006c02dcd4309e9006e0b881bf02c6071c0db852700b640e434690f70e2e008404f824710de0654474801b26c505c60df81c7036e149c02d90390e261c3428f81d302e23e740e641d3839a457427a41cd99862ff20dfc1c7036e149c02d90390d1a1ae42dd87170042027c2019109023e10ba02dc7170e26071c10481b7013e091c884842f0a4e13c411e819504da23a402d811f87762aca02dc11f00b5027e04f8246836f00840df8713038e08240db8027118e08720dfc713038e08240db88c7234e058c09682ab084e23a414883290ba6101a0dbc6af0d62071c38687130e2e091c7cb904505561b74235914d09e206fc63682b91fce06da0e3c5570ab9001600282e4836f001416c41b3800a0b3a001c005000506be00285be81e70014079419d800a0cc208cc005023106560028194833300141974107800a041a0c3c0050655061600286a082f700143a94179800a08d20bbc005053905ce002906482d3001423c4163800a09420abc0050499053e0028b82827f00140fd412d800a07d2094c00503d9045e0028898822b00140ef410f800a1ca207dc005199d03860028ac08193001495040c7800a066205ac005030d02ce0028184813b00146c04099800a17ca049c0050bf1023e0028cbc80df00145694063800a2fba02fc005159901760028a6a802300140084057800a2f72024c00519cd00de0028bf28067001409f401b98da0b845524019842a1d8c344805680270c948ce400b8eca001600280130032301413b81b70b1a))) (q (q (ReplayFast.packedGroup 6 0xd4c000800720c209b41be800903c60a541bf80130846003411f8147193a08f496b90db0b1e165c3a286cf003a11140b2805308da05bc0c284de803b0d4c14a823d25ae1804904801c801b0034830401386a60004001800704da0df40f1837f002608fc8a98353177e4184004801b0d360ae400f8027089607a462840278176239c4518bf904022f7c2f28056803f00c41138cf301760dac0848e871d0a37fc72e8ddf1c7e05d41c186d701fe020c0fb8181040608043f887690f8602947818267151602c200dc353177e418400481e3052a0b142de8e07012a0cec00d40138002001c830837d00120036032824680130e4c05081c3038a021a003c0af0001000e0288075015d00061a98001056e0af44d88007047e000c9cc8d771e6a01647928681024a4dd4020800904da236c006826b1566073c02083d8801b02ec79a81f7013e03ec006886d182a31b4628861908160e7c0a483bd003d00362ee82051c950026019800311b608cc11882bd00b200240e782a90642027c1348104801301049b882bd056e0c8406480d2800f0d4c00082bd056e001c9cc937105ea3cd422a8f24800f00041a9824702d6001c2a68074800f00cc12f8001048e00f40b5812e80030d4c003823f00064e64000837504da0c5c46d8009072601ac28540099aee4dc49ba88190ff61e043ef8009182a3274192840d06be06bc45189bb17f100266bb93711ea602248d580ad114611945fc400180020d4c003823f000600cc0bc8231046600241a989551aee4e649ba88190fe21f0c0218cf30572003409b812a801b30d41a982b91e6a35dc9b880d302fa0b74190800d05922edc140834f02090026019825d046205e4001823f0b760ae49b880090026009c1f282cd03f9009e2dd88e904962aca009cd6b029e382475584af15f1002645782a3064100061a98007047e000c9cc8f5300b23c940008955070218949ba4001800e0d4c0018027006605e402c82c50012000446d809f06420e7c009400187261c7c21a8553000211a4982828d0229009e0018f2500b20b1411f8d7726e209b41be837f062e02ec20781a1004e1e9c7da8719007e025c86d402781d603cc6bf86d102b500261a98007000601649b88033046200240e788e0801300cc119823102f20d4c001823f26e22384457839311b60c8404f8027021a002400040278746004e6448104800f0d4c1238013057200ac67989550226031c003826d062e009c022937527320bd479a83990c0a1fc47d58f891a32023421e8c14808b2bec10685d1188223dc0de8af50179009e1a98007062e0dfc1be826d06ea004c15c802b19e625540638113048e009c022817d16f60c349ba939905ea3cd4193835f0fba1fe40a89362808b004c1a98247004e001c15c802b19e625540638113034e066c03a937527320bd479a8327008a022c60a863d0731022e1b98af31a323022022d3750226255428e839b0fe21f0c0458686800f0d4c00982b9005633cc4aa80c7013a091c06180c5016e00cc15c832103aa032c06986af000e0624875828504be03840228c4481a709bc0a78d9c8197030c05b81d5064216640708936813b0d4c00982b9005633cc4aa80c70572091c01383210066039c04e80cb1df619245db80d308ed032e61a817b05da07c43f387ab12aa07fc06d40c7821209ec6ff8e5d016641ba015c35305da0e4c015826d062e236c065806b82320002015c0130066091c1c9802b00020464063402b8b76466412340138056004c6c7402b80560e04206806a80570d4c16282470726301422180c5000200ac019836d11b603dc08c854a805710e4062844304da11a40158c3480270d4c1628d9f1b3a35fc6d08d890da2131c37d86050c1a15f42ee887710fa21fc7c4848f0f221f7c6cc8101049200cc1ba831700260d82080c605017608b41158f8304da003492e8c3481d703ac079ce4b12c6080453740eb92ce1b4456a40db881a036a073c8db081a2c42070d39b0065036e62a8213060e06ba069c0db05e1033e0c78032819702ec0d78001033203cc08080eb0f5a2f52063c439000211a406340c984d60a1205ac17b06f502ce0c98d8e81330c3c1888098800f1a8c474800702be22c204ac40f01ce381a043c1b3000101f603e833b06721d140e880cf04ba06c43a7407380fa0d4c01083ff00e5005e00b810101a501b616289091189017602e826d0176021c5f8812100d9023e1768c35006605dc188830f05ee1d0c14b8a6c80df04fc05d8011020614dc037803709fa0cb2037c75b0902438a01bc01100f2120405d80370f7e1e2c3708c05014605b40088079090202ec09f875b108e404429b8102806f004403c80bb019604441298fdd044e091c0808033006e004403c8481017604fc3ad8847202214dc0888a6d00de0b2c56c406f8c6e1c2201bc31714d9004607080bb020201bc09f809500220b443c387d10f063fc401b88131e820ec4839808f0776032201bc01100ba095c01b409580de040405d80b5016602540088199077601a490f92fb02a6017401b85db0286088a037c06f020303ec0b384810201059e09f80bb0c8e3c9c2848c8282c7089c11882530175055613680ba80bf0c5c1a9404980920c5402f411988162acc1dd8118817702ec3c28b6a81771e143c78a46810f021c18a82ff0175054e1dd84030376) (ReplayFast.packedGroup 6 0x1840fc82ed0bb6017c399822504fa1ea47f887cf000e08fc45a804f00d9001e002800102aa30141768093019a091c0378227036a03b400b40038006001c04f8007256600140018155000203341238029009a2aca003c001000a0554001803306fa07e404980cd000e08fc01e816b00264c3c03e83b30a360e9400440139b3e36846c78d8908aa362a005c037193e2b447268e3f0df6393a003c0050006017c0008117021e0df40aa81f905da024c0668247000e00fc02d8c0500de49ec1d9851b01f602fc5f387ad1995001e0668005048e017c0018001022e043c0aa81f9012600d43d380870abe408412a84510139000e0018005000207e4108801f022e043c1be837f02aa024c1c092b305aa0b5c0488007047e146c032800980d20352003c0010126033412380430036025c04780d9067602243a24003800200140fc805f022e0df400186370095000e0008093000a07e41c0873300be001c11f851b1212002408a800280130e9455940078002024c0028155017a07e41c0805f180a01bc59a8be7040201c2002c0af000203440038093000a05ac2d38031021e033407a81a5064200bc046814500ce03c46024007834a000408b80d1000a07e417680930bb603341e9803300160c841648bb7000e30d408d903b07661f5407d865b0fce1fac3d5879b044a00247438e8902123974740800d03160a0a005c001186a0bb42ed81ff002a495c05a8f3d043d00160d2800103f2002c0498381186a0d9406880cd14fe065c17685db07a60474190800701f609d49ab87e70fd61eac11280050d0a01a4071834f01bd002e0d28001012603340fc8a7f186a0d9417685db07a60e0492b832100ae03ec9ab87e70fd61eac11280050013090403483ec800b3a240848e87001a1e6c6ff80b31d1204240028079029a058407e818d01ca06e2002cdff208e0422000c0050012002c02480390002498c03d8735009e014c310400b801208a400492410012001400080130d36002c04d81550a9a241401586cb17da3a7c173401380260004050806a8013001406680010076055468b8049001e008c0f18009012a016400e400983d641540629209001100ee00280130002011c011800f007603340f1805904320ab46984059921e0cd433482cb014d011e0008d87000a05546388407008e000401d85bb01ae1a3405d4047800202e201dc0010092008c00280d70d1a003c1ba801d0432056454084c5098202a432c85bb07fa05b401d8e8b045e03e200ec155003a021402340498002361c002815500020164559401d852a243c658858f05f500460088048802705540024001819a0002002c005021603340098e6d001e0462002c0cd000a004c00e80cd000a004c61a80d10032350405b834b1b1a39d4739835706b239442d2860504563e2442e861f0bca01fc0348a36800b00141a940bb853e1ae200dc29f0035007e14f801e800f02ec003835280db01b41a940bd8492033c1a940118492004205bc127017502c614f8128802f092400b406f849201ba01bc249006d01ce14f8072815b0a7c4424035806a0d4a053c29f0305029645280ba8143029c1a9409f853e037204ec249030d025e124828e812b0924091408f849218ca046c2a906a5022e68a8352811309240b9408799920d4a041c24912ed01f6124826480eb0a7c09a406b84922742032c29f1e61016e1248c7c80b3092461c4057a5860d4a028d39106a501361248778809703a41a94047849245ea022c2491085010614f87da807f04c41a94033856e0d4a018c233017500be0998352805709241064027846202ea005c2bb06a500160098c3500660014007800b027a009c12c82311a720d341bb402783c600cc16d8b79196222d4131808e800b004c0198127053e361c16d802702fa002c0028379018236347398e751bfa02e42d283ef0f8a399a013cd41186a009c09e888f061e0c441a68de9276a29da013ce75081a39cc72882db0492064473587ef1f1221747d98e6c803b003c00cc3031869004e000850a80131c9c17d40018026000400480648003009c1bf837d00020a7c00980470012091c015801d053e011c18f81d9188a274c00c402b83c60a541bf837d053e084420c831f05aa01f414d87c904ba0912004c02706fa00240094027815e004a00ec1e3009a2ff416b807d20d50066096824e8027000400c801d0056009c45f893d081a05ac2dd8dc10025009e00c802b02d60074000829f0422007c013402b881a007400c8001053e0df42f8802b221216ec6e086bb05f500ae14f837d0be200ac01391d90082229c4cf402b86fa0a7c00f821100821f2c477840a803704ec41540198032490400040198036000414f831f004e00642064027a6e238440488f2504360acc6fc4013a6e21dc479a82a70025007e1b6825f04c2012a00dc01d0002490400d401d834a000200dc001053e0c7c1698211003224f4204401992863112009cd7f043637e2006c02f0ea21be42c18d66800f0a1c118889f126d000e5e38d9680030d4c0008003000e41841be837f0012003409b8013057a1114029891080270034003801306263012009c3530002000c003906104da0df4004800d026e078c14a837f002622d418d878900a61bac0a5801880270d4c5df90610012078c123801b180a01bc0a08cf70a3a055c02d88a2801b)) (q (ReplayFast.packedGroup 3 0x42c447813d061e085c188808b2099003600580010042000c04980cd0b9a005461a80d100aa03bc052827d123e0014447808b013100161e980771cce30bc002400b80020084004c0030171001e0018001004203bc04980cd07a630d400c811701a239d47328e6700820d6461780271e2a3eaa002ce651cea39dc07780ab0df600347d58e710b06180c2958e6b096e020473740038002000c0878005180a01840fc82ed0126176c0668007023600e432a82a102aa04e414a81e30dd601d4112805f0f5e1ea400587970f163fc40ee815d0286005c01280a3048e01bc17d816300c5001e000800300e60004001800507fe) (q (ReplayFast.packedGroup 2 0x2e401c8445009e021402282fb04b6041c0164005800200840048005000602c40004005800e05540028001012610140419365023e041a002c001000603340498004800f00040108003000e003c00080190216002c01c80508017024c1c089f6800f0034003800a801b003400080210006024c0668005186a) (ReplayFast.packedGroup 1 0x285800700020014001800f00c2176c0aa8011001202b4185807902422b3a004c0010bb6000c003800500c2003c0aa805d03c6043c14a8021180a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28897 : (runProg 6 (evenMask 217) (s28897,get4 s28897 0) p28897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h84 h86 h88 h94 h104 h106 h112 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z922 20),Z4880,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1860,Z5662,Z1860,Z1860⟩,⟨(R u49 Z2705 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1256,(R (R Z5005 u76 76) u106 106),Z1256,Z1256⟩,⟨Z2050,(R (R Z5789 u38 38) u106 106),Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4386 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z5137,Z1404,Z1404⟩,⟨(R u44 Z2257 44),Z6023,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3198,(R Z7667 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z689,Z4726,Z689,Z689⟩,⟨(R Z1655 u94 94),Z5534,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2515 49),(R Z6737 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),Z4902,(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z1905,(R Z5715 u124 124),Z1905,Z1905⟩,⟨(R (R Z2776 u22 22) u38 38),Z7117,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1289,(R (R Z5023 u38 38) u76 76),Z1289,Z1289⟩,⟨(R Z2131 u106 106),(R Z5810 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,(R (R (R Z7272 u18 18) u82 82) u104 104),Z2981,Z2981⟩⟩,⟨⟨Z475,(R Z4486 u106 106),Z475,Z475⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5160 u38 38),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2327,(R (R Z6185 u18 18) u82 82),Z2327,Z2327⟩,⟨(R Z3229 u94 94),(R Z7729 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),Z4758,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1751,(R Z5559 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2540 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4955 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1968,(R Z5747 u112 112),Z1968,Z1968⟩,⟨Z2800,(R (R Z7178 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u86 Z290 86),(R Z4042 u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5044 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u44 Z2149 44),(R (R Z5839 u106 106) u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3024 63),(R Z7345 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R Z4574 u112 112),Z512,Z512⟩,⟨(R Z1494 u94 94),(R Z5183 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2355,Z6339,Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z7784,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4825,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z6850,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3543⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u88 Z1162 88),(R Z4980 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2019,(R Z5769 u106 106),Z2019,Z2019⟩,⟨Z2871,(R (R Z7224 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨Z349,(R (R Z4116 u76 76) u124 124),Z349,Z349⟩,⟨Z1382,Z5105,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R (R Z5864 u112 112) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7634 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4662 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1522 u22 22),(R (R Z5490 u106 106) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2398 u112 112),Z6591,(R Z2398 u112 112),(R Z2398 u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z765 15),(R Z4859 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z1826 44),(R Z5628 u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u20 Z2660 20),(R (R Z6907 u18 18) u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R (R Z4885 u106 106) u112 112),Z961,Z961⟩,⟨(R Z1868 u108 108),(R Z5679 u38 38),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2727 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3862,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1264,(R Z5011 u76 76),Z1264,Z1264⟩,⟨(R Z2056 u38 38),(R (R Z5794 u38 38) u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2943 113),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1408 20),(R Z5144 u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u44 Z2261 44),Z6063,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3203,Z7677,Z3203,Z3203⟩⟩,⟨⟨Z693,(R Z4738 u76 76),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5540 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩⟩,⟨⟨⟨Z35,Z3701,Z35,Z35⟩,⟨Z1037,(R Z4910 u76 76),Z1037,Z1037⟩,⟨Z1912,(R (R Z5721 u38 38) u112 112),Z1912,Z1912⟩,⟨Z2782,Z7131,Z2782,Z2782⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3974 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1295,(R (R Z5028 u38 38) u76 76),Z1295,Z1295⟩,⟨(R u44 Z2137 44),(R (R Z5814 u38 38) u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2989,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z482,(R Z4506 u124 124),Z482,Z482⟩,⟨Z1454,(R Z5165 u106 106),Z1454,Z1454⟩,⟨Z2338,(R (R Z6199 u18 18) u82 82),Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R Z7751 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4764 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1760 u106 106),(R Z5567 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2544 49),Z6790,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,(R (R Z4964 u76 76) u124 124),Z1129,Z1129⟩,⟨(R Z1972 u104 104),Z5751,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7184 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,(R Z4066 u76 76),Z300,Z300⟩,⟨Z1341,(R (R Z5049 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2153,(R (R Z5847 u106 106) u112 112),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z7426,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4606 u38 38) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5188 u112 112) u124 124),Z1499,Z1499⟩,⟨Z2364,(R Z6467 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R Z7832 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4836 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1811,Z5600,Z1811,Z1811⟩,⟨(R u113 Z2622 113),(R Z6866 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1174,(R (R Z4987 u76 76) u112 112),Z1174,Z1174⟩,⟨(R Z2027 u104 104),(R Z5775 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2883 u24 24),(R (R Z7229 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z4146,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,Z5112,Z1392,Z1392⟩,⟨(R u44 Z2245 44),(R Z5870 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3154 127),(R Z7641 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4678 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5499 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6623,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z786 79),(R Z4864 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1830,(R (R Z5636 u106 106) u124 124),Z1830,Z1830⟩,⟨(R u20 Z2667 20),(R Z6921 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z4890 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z5703 u112 112) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z7095,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1274,(R Z5015 u76 76),Z1274,Z1274⟩,⟨Z2107,(R (R (R Z5798 u38 38) u106 106) u112 112),Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1412 20),(R Z5148 u38 38),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u44 Z2266 44),Z6091,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3214,(R Z7696 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z697,(R Z4743 u76 76),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5547 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),(R Z4916 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1922,(R Z5730 u124 124),Z1922,Z1922⟩,⟨Z2791,(R Z7157 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u86 Z276 86),Z4002,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1304,(R (R Z5034 u76 76) u124 124),Z1304,Z1304⟩,⟨Z2141,(R Z5820 u106 106),Z2141,Z2141⟩,⟨Z3009,(R (R Z7289 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z491,Z4522,Z491,Z491⟩,⟨Z1465,(R Z5172 u106 106),Z1465,Z1465⟩,⟨Z2344,(R (R Z6219 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7758,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4811 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z5571 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2568 113),Z6819,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R (R Z4970 u38 38) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1976 u104 104),(R (R Z5757 u38 38) u112 112),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z7190 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4086 u38 38) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5053 u76 76) u112 112),Z1366,Z1366⟩,⟨Z2189,(R (R Z5852 u106 106) u124 124),Z2189,Z2189⟩,⟨(R u44 Z3085 44),(R Z7471 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4622 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1506,Z5430,Z1506,Z1506⟩,⟨(R Z2372 u38 38),Z6539,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z757 79),Z4848,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5607,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6882,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4991 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2036,Z5780,Z2036,Z2036⟩,⟨(R u88 Z2889 88),(R (R Z7234 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1396 20),Z5126,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u44 Z2249 44),Z5939,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4694 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5520,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6695,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324⟩,⟨⟨Z811,(R (R Z4869 u38 38) u106 106),Z811,Z811⟩,⟨Z1834,(R (R Z5648 u112 112) u124 124),Z1834,Z1834⟩,⟨(R Z2694 u124 124),(R (R Z6985 u94 94) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z979 20),(R Z4898 u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,(R Z5708 u38 38),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z7111 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,(R (R Z5019 u76 76) u124 124),Z1285,Z1285⟩,⟨Z2122,(R (R Z5803 u38 38) u112 112),Z2122,Z2122⟩,⟨Z2961,(R (R Z7262 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z455,Z4466,Z455,Z455⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5153 u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2317,Z6147,Z2317,Z2317⟩,⟨(R Z3225 u94 94),(R (R Z7712 u94 94) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z708,(R Z4748 u76 76),Z708,Z708⟩,⟨(R Z1735 u38 38),(R (R Z5552 u38 38) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2535 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),(R Z4920 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1957,(R Z5737 u106 106),Z1957,Z1957⟩,⟨(R u86 Z2795 86),(R (R Z7173 u18 18) u82 82),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u86 Z285 86),Z4026,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1318,(R (R Z5039 u76 76) u106 106),Z1318,Z1318⟩,⟨Z2145,(R (R Z5833 u112 112) u124 124),Z2145,Z2145⟩,⟨(R (R Z3015 u106 106) u124 124),Z7295,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4538 u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1490,(R (R Z5176 u106 106) u124 124),Z1490,Z1490⟩,⟨Z2349,Z6243,Z2349,Z2349⟩,⟨(R u127 Z3252 127),Z7773,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4818,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1789,(R Z5581 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2573 113),(R Z6830 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R Z4976 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2002,Z5763,Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R (R Z7199 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4106 u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,(R Z5095 u106 106),Z1375,Z1375⟩,⟨Z2230,(R Z5859 u112 112),Z2230,Z2230⟩,⟨Z3093,Z7577,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z581 44),(R Z4650 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1513,(R Z5462 u124 124),Z1513,Z1513⟩,⟨Z2394,Z6563,Z2394,Z2394⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z761 15),(R Z4852 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1821,(R Z5615 u124 124),Z1821,Z1821⟩,⟨Z2645,(R (R Z6902 u18 18) u82 82),Z2645,Z2645⟩,Z3591⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3843,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5001 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2040,(R Z5785 u112 112),Z2040,Z2040⟩,⟨(R u88 Z2903 88),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z401 u104 104),Z4186,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1400,(R Z5131 u106 106),Z1400,Z1400⟩,⟨(R u44 Z2253 44),Z5999,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3194,Z7651,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4714 u112 112) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),Z5529,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2478,(R Z6720 u94 94),Z2478,Z2478⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4875 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1838 44),(R Z5656 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z7037 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z923 20),(R Z4881 u124 124),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5671,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2706 49),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1259,(R (R Z5008 u76 76) u112 112),Z1259,Z1259⟩,⟨(R Z2051 u38 38),(R Z5790 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2930 49),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4406 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1405 20),Z5138,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u44 Z2258 44),(R (R Z6035 u18 18) u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3199,(R Z7670 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z690,(R Z4730 u124 124),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6741 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4906 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1906,Z5716,Z1906,Z1906⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7118 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1291,(R (R (R Z5025 u38 38) u76 76) u112 112),Z1291,Z1291⟩,⟨(R Z2133 u106 106),(R (R Z5811 u38 38) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2984,(R (R (R Z7274 u18 18) u82 82) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z478,Z4494,Z478,Z478⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5161 u38 38) u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2328,(R (R Z6186 u18 18) u82 82),Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R Z7731 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4760,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1754,(R Z5562 u112 112),Z1754,Z1754⟩,⟨Z2541,Z6764,Z2541,Z2541⟩,Z3464⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3746,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1112 86),(R (R Z4959 u76 76) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1969,(R (R Z5748 u112 112) u124 124),Z1969,Z1969⟩,⟨Z2806,(R (R Z7180 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z292 86),Z4046,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1338 u82 82),(R (R Z5045 u76 76) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 Z2150 44),(R (R Z5841 u106 106) u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3025 63),(R Z7349 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4590 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u94 94),Z5184,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2358,Z6343,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7795,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4827,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,Z5595,Z1800,Z1800⟩,⟨(R u49 Z2598 49),Z6855,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3814,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1165 88),(R (R Z4982 u38 38) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2022,(R (R Z5770 u106 106) u112 112),Z2022,Z2022⟩,⟨Z2880,(R (R Z7226 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨Z353,(R Z4118 u76 76),Z353,Z353⟩,⟨Z1388,(R Z5106 u38 38),Z1388,Z1388⟩,⟨(R Z2240 u108 108),(R Z5865 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7635 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4666 u106 106) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),(R (R Z5492 u106 106) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2399 u106 106),Z6595,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z766 15),Z4860,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z1827 44),Z5629,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2664,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2664,Z2664⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,(R Z4886 u106 106),Z962,Z962⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5692 u106 106),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2731 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1265,(R (R Z5012 u38 38) u76 76),Z1265,Z1265⟩,⟨Z2083,(R Z5795 u38 38),Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1409 20),Z5145,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u44 Z2262 44),Z6071,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3208,Z7684,Z3208,Z3208⟩⟩,⟨⟨Z694,(R Z4740 u76 76),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R Z4911 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1918,(R (R Z5723 u38 38) u124 124),Z1918,Z1918⟩,⟨(R u86 Z2783 86),Z7133,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3978,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1298,(R (R Z5029 u76 76) u106 106),Z1298,Z1298⟩,⟨(R u44 Z2138 44),(R Z5815 u38 38),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2990,(R (R Z7280 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨Z483,Z4510,Z483,Z483⟩,⟨Z1455,(R Z5168 u112 112),Z1455,Z1455⟩,⟨Z2339,(R (R Z6203 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z7752 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4765,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1761,(R (R Z5568 u106 106) u112 112),Z1761,Z1761⟩,⟨(R u49 Z2546 49),(R Z6811 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,(R Z4966 u76 76),Z1141,Z1141⟩,⟨(R Z1973 u104 104),(R Z5752 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7185 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4070 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,(R Z5050 u76 76),Z1362,Z1362⟩,⟨Z2154,(R (R (R Z5848 u106 106) u112 112) u124 124),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z7427 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4610 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5189 u112 112),Z1501,Z1501⟩,⟨Z2367,(R Z6495 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3263 127),Z7839,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4837,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R Z5601 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R Z6867 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3826,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1181,(R Z4988 u76 76),Z1181,Z1181⟩,⟨(R Z2028 u104 104),Z5776,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),(R (R Z7230 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4154 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1393,Z5114,Z1393,Z1393⟩,⟨(R u44 Z2246 44),(R (R Z5871 u112 112) u124 124),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3162 127),(R Z7642 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4680 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5504 u112 112) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6663,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z787 79),Z4865,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1831,Z5640,Z1831,Z1831⟩,⟨Z2668,(R Z6935 u94 94),Z2668,Z2668⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z4892 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5704 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R Z7096 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,(R Z5016 u76 76),Z1280,Z1280⟩,⟨Z2108,(R (R Z5799 u38 38) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R (R Z7255 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4454 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5149,Z1413,Z1413⟩,⟨(R u44 Z2267 44),Z6095,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3215,(R (R Z7698 u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z702,(R (R Z4744 u76 76) u106 106),Z702,Z702⟩,⟨Z1712,Z5548,Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),(R (R Z4917 u76 76) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1923,Z5731,Z1923,Z1923⟩,⟨(R u86 Z2792 86),Z7159,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z281 86),Z4006,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1307,(R (R Z5036 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2142,(R (R Z5821 u106 106) u124 124),Z2142,Z2142⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7290 u18 18) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z502,(R Z4526 u106 106),Z502,Z502⟩,⟨Z1469,(R Z5173 u106 106),Z1469,Z1469⟩,⟨Z2345,(R (R Z6223 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7763,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4815,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1786,(R Z5573 u112 112),Z1786,Z1786⟩,⟨(R u113 Z2569 113),Z6820,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R (R Z4972 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,(R Z5758 u38 38),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4088 u38 38) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1369,(R (R Z5054 u76 76) u124 124),Z1369,Z1369⟩,⟨(R u44 Z2191 44),(R Z5853 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3086,(R Z7567 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u44 Z569 44),(R Z4634 u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1507,Z5431,Z1507,Z1507⟩,⟨Z2382,Z6547,Z2382,Z2382⟩,(R u63 Z3268 63)⟩,⟨⟨Z758,Z4849,Z758,Z758⟩,⟨Z1818,Z5609,Z1818,Z1818⟩,⟨(R u113 Z2634 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3577⟩⟩,⟨⟨⟨Z180,Z3831,Z180,Z180⟩,⟨(R u88 Z1217 88),(R (R Z4993 u38 38) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2037,(R Z5781 u124 124),Z2037,Z2037⟩,⟨(R u88 Z2892 88),(R (R Z7235 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4174 u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1397,Z5127,Z1397,Z1397⟩,⟨(R u44 Z2250 44),(R (R Z5963 u18 18) u82 82),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3166 127),Z7648,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4698,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5521,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6703,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4872 u38 38) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z1835 44),(R Z5650 u124 124),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7002 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z980 20),(R (R Z4899 u112 112) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1899,Z5709,Z1899,Z1899⟩,⟨Z2750,Z7112,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R Z5020 u76 76),Z1286,Z1286⟩,⟨Z2125,(R Z5804 u38 38),Z2125,Z2125⟩,⟨Z2965,(R (R Z7264 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨(R (R Z1442 u84 84) u124 124),Z5154,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2318,Z6155,Z2318,Z2318⟩,⟨(R Z3226 u94 94),(R (R Z7714 u94 94) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z710,(R (R Z4749 u76 76) u124 124),Z710,Z710⟩,⟨Z1736,(R (R Z5555 u38 38) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2536 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1059 86),(R Z4952 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1958,(R Z5739 u112 112),Z1958,Z1958⟩,⟨(R u86 Z2797 86),(R (R Z7175 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z287 86),Z4030,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1324,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1324,Z1324⟩,⟨Z2146,(R Z5834 u112 112),Z2146,Z2146⟩,⟨(R Z3016 u106 106),Z7299,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4542,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1491,(R Z5177 u106 106),Z1491,Z1491⟩,⟨Z2351,Z6283,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z7776 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4819 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R (R Z5582 u112 112) u124 124),Z1796,Z1796⟩,⟨(R u113 Z2575 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R (R Z4977 u76 76) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2003,(R Z5764 u112 112),Z2003,Z2003⟩,⟨(R u127 Z2852 127),(R (R Z7215 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4108 u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,Z5102,Z1376,Z1376⟩,⟨Z2235,(R Z5860 u124 124),Z2235,Z2235⟩,⟨Z3124,(R (R Z7581 u94 94) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u44 Z585 44),(R Z4654 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1516,(R Z5469 u112 112),Z1516,Z1516⟩,⟨(R (R Z2395 u106 106) u112 112),Z6571,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z762 15),(R Z4855 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1823 44),(R (R Z5618 u38 38) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2647,(R (R Z6904 u18 18) u82 82),Z2647,Z2647⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3847,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5002 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2047,(R Z5786 u124 124),Z2047,Z2047⟩,⟨(R Z2906 u104 104),(R (R (R Z7239 u18 18) u82 82) u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z406,(R Z4342 u106 106),Z406,Z406⟩,⟨Z1401,(R Z5134 u112 112),Z1401,Z1401⟩,⟨(R u44 Z2254 44),Z6007,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3195,(R Z7653 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z669,(R (R Z4716 u112 112) u124 124),Z669,Z669⟩,⟨(R Z1631 u24 24),Z5531,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6724 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1847,(R Z5659 u112 112),Z1847,Z1847⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z7040 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z924 20),Z4882,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5673 u38 38) u106 106),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3859,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1260,(R Z5009 u76 76),Z1260,Z1260⟩,⟨(R Z2052 u38 38),(R (R Z5792 u38 38) u112 112),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2932 49),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4410,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,Z5140,Z1406,Z1406⟩,⟨(R u44 Z2259 44),Z6043,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3200,(R Z7672 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5538 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4907 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1907,(R Z5717 u38 38),Z1907,Z1907⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7121 u94 94) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3931,Z249,Z249⟩,⟨Z1292,(R (R Z5026 u38 38) u76 76),Z1292,Z1292⟩,⟨(R Z2134 u106 106),(R (R (R Z5812 u38 38) u112 112) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,(R (R (R Z7275 u18 18) u82 82) u104 104),Z2987,Z2987⟩⟩,⟨⟨Z480,(R Z4498 u112 112),Z480,Z480⟩,⟨Z1447,(R (R Z5163 u38 38) u124 124),Z1447,Z1447⟩,⟨Z2329,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z7734 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4761 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1757,Z5563,Z1757,Z1757⟩,⟨(R u49 Z2542 49),Z6776,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4960 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1970,(R Z5749 u112 112),Z1970,Z1970⟩,⟨(R u63 Z2814 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4050 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5046 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u44 Z2151 44),(R (R Z5843 u106 106) u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),(R Z7423 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4594 u38 38) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u94 94),Z5186,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2360,Z6439,Z2360,Z2360⟩,⟨(R u127 Z3259 127),(R Z7820 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4831 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5596 u124 124),Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z6856 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3816,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1167,(R Z4983 u76 76),Z1167,Z1167⟩,⟨(R Z2024 u104 104),(R (R Z5772 u106 106) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),(R (R (R Z7227 u18 18) u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,⟨Z1389,(R Z5108 u106 106),Z1389,Z1389⟩,⟨Z2241,Z5867,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z7636 u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4668 u106 106) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5495 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6615,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z767 15),(R Z4861 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,(R Z5630 u124 124),Z1828,Z1828⟩,⟨(R u20 Z2665 20),(R (R Z6914 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z4887 u106 106) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5694 u112 112),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2732 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1268,(R Z5013 u76 76),Z1268,Z1268⟩,⟨Z2084,(R (R Z5796 u38 38) u106 106),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4434 u38 38),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5146 u124 124),Z1410,Z1410⟩,⟨(R u44 Z2263 44),Z6079,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3209,Z7685,Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4741 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5542 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z4912 u38 38) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1919,(R Z5728 u112 112),Z1919,Z1919⟩,⟨(R u86 Z2788 86),Z7136,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3994,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1300,(R (R Z5032 u76 76) u112 112),Z1300,Z1300⟩,⟨(R u44 Z2139 44),(R (R Z5816 u38 38) u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2991,(R (R Z7282 u18 18) u82 82),Z2991,Z2991⟩⟩,⟨⟨Z484,Z4514,Z484,Z484⟩,⟨Z1456,Z5169,Z1456,Z1456⟩,⟨Z2342,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R Z7753 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4766 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u106 106),(R Z5569 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),Z6815,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R Z4968 u76 76),Z1142,Z1142⟩,⟨(R Z1974 u104 104),(R Z5753 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z7186 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4074 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,(R (R Z5051 u76 76) u112 112),Z1363,Z1363⟩,⟨Z2155,(R (R Z5849 u106 106) u112 112),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z7431,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4614 u38 38) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨(R Z2369 u38 38),(R Z6523 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3265 63),Z7850,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4838,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R Z5604 u112 112),Z1814,Z1814⟩,⟨(R u113 Z2624 113),(R Z6868 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3827,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4989 u76 76) u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2029,(R Z5777 u124 124),Z2029,Z2029⟩,⟨(R Z2885 u24 24),(R (R (R Z7231 u18 18) u82 82) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z4158,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R u44 Z2247 44),(R Z5872 u124 124),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4682,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5510,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6667,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u79 Z792 79),(R Z4866 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z1832 44),(R Z5643 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2679,(R Z6960 u94 94),Z2679,Z2679⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z4894 u112 112),Z969,Z969⟩,⟨(R Z1894 u38 38),Z5706,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R Z7107 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,(R (R Z5017 u76 76) u112 112),Z1282,Z1282⟩,⟨Z2109,(R (R (R Z5800 u38 38) u106 106) u124 124),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1414 20),(R Z5150 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2295,(R (R Z6103 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3217,(R Z7702 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z704,(R Z4745 u76 76),Z704,Z704⟩,⟨(R Z1733 u38 38),Z5550,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2533 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),(R Z4918 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1955,(R (R Z5734 u106 106) u112 112),Z1955,Z1955⟩,⟨Z2793,Z7162,Z2793,Z2793⟩⟩,⟨⟨Z282,(R Z4014 u38 38),Z282,Z282⟩,⟨(R Z1310 u18 18),(R (R Z5037 u76 76) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2143,(R Z5828 u112 112),Z2143,Z2143⟩,⟨(R Z3013 u124 124),(R (R Z7291 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4530,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1470,(R (R Z5174 u106 106) u112 112),Z1470,Z1470⟩,⟨Z2347,(R (R Z6227 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7765,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4816,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,Z5576,Z1787,Z1787⟩,⟨(R u113 Z2570 113),(R Z6822 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z4973 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1978,(R (R Z5759 u38 38) u124 124),Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R (R Z7194 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4096 u76 76) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R (R Z5056 u76 76) u124 124),Z1370,Z1370⟩,⟨(R u44 Z2198 44),(R Z5857 u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3087 44),Z7568,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z578 44),Z4638,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨Z2383,Z6555,Z2383,Z2383⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z759 15),(R Z4850 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1819,(R Z5613 u112 112),Z1819,Z1819⟩,⟨(R u113 Z2635 113),(R Z6894 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4995 u76 76) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2038,(R Z5783 u112 112),Z2038,Z2038⟩,⟨(R u88 Z2898 88),(R (R Z7236 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4178,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,Z5128,Z1398,Z1398⟩,⟨(R u44 Z2251 44),Z5991,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3175,Z7649,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),Z4706,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6713,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4873 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z1836 44),Z5653,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2696 u84 84),(R Z7018 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z990 20),(R Z4900 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1900,(R Z5713 u112 112),Z1900,Z1900⟩,⟨Z2753,Z7115,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R (R Z5021 u38 38) u76 76),Z1287,Z1287⟩,⟨Z2128,(R (R Z5805 u38 38) u124 124),Z2128,Z2128⟩,⟨Z2977,(R (R (R Z7265 u18 18) u82 82) u104 104),Z2977,Z2977⟩⟩,⟨⟨Z471,(R Z4478 u38 38),Z471,Z471⟩,⟨(R (R Z1443 u76 76) u124 124),Z5156,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2319,Z6159,Z2319,Z2319⟩,⟨(R Z3227 u94 94),(R (R Z7715 u94 94) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z712,Z4756,Z712,Z712⟩,⟨(R Z1737 u38 38),(R Z5556 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2537 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z4953 u76 76),Z1075,Z1075⟩,⟨Z1959,(R Z5741 u124 124),Z1959,Z1959⟩,⟨(R u86 Z2798 86),(R (R Z7176 u18 18) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z288,(R Z4034 u112 112),Z288,Z288⟩,⟨Z1330,(R (R Z5041 u76 76) u106 106),Z1330,Z1330⟩,⟨(R u44 Z2147 44),(R Z5835 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7325 u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4546 u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1492,(R Z5179 u112 112),Z1492,Z1492⟩,⟨Z2352,Z6301,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z7779 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4822 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5583 u112 112),Z1797,Z1797⟩,⟨(R Z2593 u82 82),(R Z6835 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R Z4978 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,Z5765,Z2015,Z2015⟩,⟨Z2855,(R (R (R Z7216 u18 18) u82 82) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),(R Z4110 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,Z5103,Z1377,Z1377⟩,⟨(R Z2236 u108 108),(R Z5862 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7587 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R (R Z4658 u106 106) u112 112),Z586,Z586⟩,⟨Z1519,(R Z5471 u124 124),Z1519,Z1519⟩,⟨(R (R Z2396 u106 106) u112 112),Z6579,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z763 15),(R Z4857 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1824,(R Z5622 u38 38),Z1824,Z1824⟩,⟨(R u20 Z2654 20),(R (R Z6905 u18 18) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3848,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5003 u38 38) u76 76),Z1235,Z1235⟩,⟨Z2048,Z5787,Z2048,Z2048⟩,⟨Z2912,(R (R (R Z7240 u18 18) u82 82) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),(R Z4362 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1402 20),Z5135,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u44 Z2255 44),Z6015,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3196,Z7657,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4718 u112 112),Z671,Z671⟩,⟨(R u88 Z1649 88),Z5532,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2511 49),Z6727,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4878,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1848,Z5660,Z1848,Z1848⟩,⟨Z2700,(R (R Z7041 u18 18) u82 82),Z2700,Z2700⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,(R Z4884 u106 106),Z960,Z960⟩,⟨(R Z1867 u104 104),(R (R Z5678 u38 38) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2719 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1262,(R (R Z5010 u76 76) u124 124),Z1262,Z1262⟩,⟨(R Z2053 u38 38),(R Z5793 u38 38),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4418,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5141 u106 106),Z1407,Z1407⟩,⟨(R u44 Z2260 44),Z6054,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3201,Z7674,Z3201,Z3201⟩⟩,⟨⟨Z692,(R Z4737 u76 76),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5539,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z4909 u76 76),Z1023,Z1023⟩,⟨Z1911,(R (R Z5718 u38 38) u106 106),Z1911,Z1911⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7127 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3939 u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1294,(R (R (R Z5027 u38 38) u76 76) u124 124),Z1294,Z1294⟩,⟨Z2135,(R (R Z5813 u38 38) u112 112),Z2135,Z2135⟩,⟨Z2988,(R (R (R Z7276 u18 18) u82 82) u104 104),Z2988,Z2988⟩⟩,⟨⟨Z481,Z4502,Z481,Z481⟩,⟨Z1452,(R Z5164 u38 38),Z1452,Z1452⟩,⟨Z2330,(R (R Z6195 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z7738,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4763,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1759 u106 106),(R Z5566 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2543 49),(R Z6786 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4962 u76 76) u112 112),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z1971 u104 104),(R Z5750 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7182 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z295,(R Z4062 u76 76),Z295,Z295⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5047 u76 76) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u44 Z2152 44),(R Z5846 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),Z7424,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4602 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R Z5187 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2361,Z6462,Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R Z7831 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4834 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z5599 u38 38),Z1809,Z1809⟩,⟨(R u113 Z2621 113),(R Z6863 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3817,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1168,(R (R Z4984 u76 76) u106 106),Z1168,Z1168⟩,⟨(R Z2025 u104 104),(R Z5773 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2882 u24 24),(R (R Z7228 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,⟨Z1390,(R Z5111 u112 112),Z1390,Z1390⟩,⟨(R u44 Z2243 44),(R (R Z5869 u112 112) u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3153 127),(R Z7640 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4670 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5497 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,Z6619,Z2401,Z2401⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u15 Z768 15),Z4863,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z1829 44),(R (R Z5634 u106 106) u112 112),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u20 Z2666 20),(R (R Z6915 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R Z4888 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R Z5698 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z7058,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,(R (R Z5014 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2104,(R (R Z5797 u38 38) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4442 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1411 20),Z5147,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u44 Z2264 44),Z6087,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3211,(R Z7693 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z696,(R (R Z4742 u38 38) u76 76),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5543,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R (R Z4914 u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1920,Z5729,Z1920,Z1920⟩,⟨(R u86 Z2789 86),(R Z7154 u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3998,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1301,(R Z5033 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2140 44),(R (R Z5819 u106 106) u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2998,(R (R Z7287 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z485,(R Z4518 u38 38),Z485,Z485⟩,⟨Z1464,Z5171,Z1464,Z1464⟩,⟨Z2343,(R (R Z6211 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u63 Z3244 63),Z7755,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4767,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),(R (R Z5570 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),(R Z6818 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1150 u24 24),(R Z4969 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1975,(R (R Z5754 u38 38) u106 106),Z1975,Z1975⟩,⟨(R u127 Z2840 127),(R (R Z7187 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1364,Z1364⟩,⟨Z2156,(R (R Z5850 u106 106) u124 124),Z2156,Z2156⟩,⟨(R Z3068 u124 124),Z7432,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R Z5192 u124 124),Z1504,Z1504⟩,⟨(R Z2370 u38 38),Z6535,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z754 79),(R Z4842 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,(R Z5606 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z6871,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩⟩,⟨⟨⟨Z163,Z3829,Z163,Z163⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4990 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2035,(R Z5779 u112 112),Z2035,Z2035⟩,⟨Z2886,(R (R Z7232 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u88 Z382 88),(R Z4162 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1395,(R Z5120 u106 106),Z1395,Z1395⟩,⟨(R u44 Z2248 44),(R Z5911 u94 94),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),(R Z7645 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4690,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6691,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3321⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4868 u38 38),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u44 Z1833 44),(R Z5647 u112 112),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2685,(R Z6975 u104 104),Z2685,Z2685⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z978 20),Z4897,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1896 u38 38),(R Z5707 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z7108,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z5018 u76 76),Z1283,Z1283⟩,⟨Z2121,(R (R Z5801 u38 38) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4462 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1421,Z5152,Z1421,Z1421⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨Z3220,(R (R Z7705 u94 94) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z706,(R (R Z4747 u76 76) u112 112),Z706,Z706⟩,⟨(R Z1734 u38 38),(R Z5551 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2534 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R (R Z4919 u76 76) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1956,(R (R Z5736 u106 106) u124 124),Z1956,Z1956⟩,⟨(R u86 Z2794 86),Z7169,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z283 86),Z4018,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1317,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1317,Z1317⟩,⟨Z2144,(R Z5832 u112 112),Z2144,Z2144⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7292 u18 18) u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4534,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1471,(R Z5175 u106 106),Z1471,Z1471⟩,⟨Z2348,(R (R Z6231 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7767,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4817 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1788,(R Z5577 u112 112),Z1788,Z1788⟩,⟨(R u113 Z2572 113),Z6826,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R (R Z4975 u76 76) u112 112),Z1155,Z1155⟩,⟨Z2001,(R Z5760 u38 38),Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4102 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,Z5088,Z1371,Z1371⟩,⟨Z2229,(R (R Z5858 u112 112) u124 124),Z2229,Z2229⟩,⟨(R u44 Z3091 44),(R Z7571 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4646,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1512,Z5451,Z1512,Z1512⟩,⟨Z2384,Z6559,Z2384,Z2384⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z760 15),Z4851,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1820 44),Z5614,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2636 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3842,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5000 u76 76) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2039,(R (R Z5784 u112 112) u124 124),Z2039,Z2039⟩,⟨(R u88 Z2900 88),(R (R Z7237 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4182 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1399 20),(R Z5129 u38 38),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u44 Z2252 44),Z5995,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,Z7650,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4710 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,(R Z5528 u112 112),Z1629,Z1629⟩,⟨(R u44 Z2465 44),(R (R Z6714 u18 18) u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4874 u38 38) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1837,Z5655,Z1837,Z1837⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7019 u104 104),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4901 u124 124),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1901,Z5714,Z1901,Z1901⟩,⟨(R Z2775 u22 22),Z7116,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1288,Z1288⟩,⟨(R Z2130 u106 106),(R (R Z5807 u38 38) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,(R (R Z7269 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z472,Z4482,Z472,Z472⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5158 u38 38) u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2326,Z6163,Z2326,Z2326⟩,⟨(R Z3228 u94 94),(R (R Z7717 u94 94) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z715,Z4757,Z715,Z715⟩,⟨Z1750,(R Z5558 u38 38),Z1750,Z1750⟩,⟨(R u113 Z2538 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4954 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1967,(R Z5743 u112 112),Z1967,Z1967⟩,⟨(R u86 Z2799 86),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z289 86),Z4038,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5043 u76 76) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u44 Z2148 44),Z5836,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3018,Z7333,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4550,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1493,(R Z5181 u124 124),Z1493,Z1493⟩,⟨Z2354,Z6302,Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z7781 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4823,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,Z5585,Z1798,Z1798⟩,⟨Z2594,(R Z6836 u94 94),Z2594,Z2594⟩,Z3542⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨(R u88 Z1161 88),(R Z4979 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,Z5767,Z2016,Z2016⟩,⟨Z2859,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4114 u76 76) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z5104,Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z5863 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7633 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R (R Z4660 u106 106) u112 112),Z618,Z618⟩,⟨(R Z1521 u22 22),(R (R Z5474 u38 38) u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6587,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z764 15),Z4858,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1825,(R (R Z5623 u38 38) u124 124),Z1825,Z1825⟩,⟨(R u20 Z2656 20),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3849,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1236,(R Z5004 u76 76),Z1236,Z1236⟩,⟨Z2049,(R Z5788 u124 124),Z2049,Z2049⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4374,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1403 20),(R Z5136 u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u44 Z2256 44),Z6019,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3197,(R Z7660 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4722 u124 124),Z688,Z688⟩,⟨(R u88 Z1650 88),(R Z5533 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2514 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨Z917,(R Z4879 u112 112),Z917,Z917⟩,⟨Z1854,(R Z5661 u124 124),Z1854,Z1854⟩,⟨(R u49 Z2701 49),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28897 ok28897)
