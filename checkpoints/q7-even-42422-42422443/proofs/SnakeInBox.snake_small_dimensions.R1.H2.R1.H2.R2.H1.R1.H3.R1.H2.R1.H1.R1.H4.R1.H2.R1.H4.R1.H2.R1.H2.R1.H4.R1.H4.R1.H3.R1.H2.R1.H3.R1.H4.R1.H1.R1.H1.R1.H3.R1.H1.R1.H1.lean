import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065759117336) (lf 57349) (lf 57349)) (node (lf 1826971) (lf 7453286321284087955464) (lf 1826971) (lf 1826971)) (lf 13893165199) (lf 16577880279)) (node (node (lf 13490069641) (lf 105564793733166) (lf 13490069641) (lf 13490069641)) (node (lf 102266259726474) (lf 990907376138338316) (lf 102266259726474) (lf 102266259726474)) (lf 138003407855819) (lf 9445872513900345000124)) (node (node (lf 1187981) (lf 1004393986301149204) (lf 1187981) (lf 1187981)) (node (lf 1405189058732695606) (lf 7748479277853414228004) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 16040911047) (lf 3293461)) (node (node (lf 10268876937) (lf 1062972119552196658) (lf 10268876937) (lf 10268876937)) (node (lf 125907571875973) (lf 120959433932860) (lf 125907571875973) (lf 125907571875973)) (lf 16040714415) (lf 3391835))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 532513) (lf 9002920909869565952008) (lf 532513) (lf 532513)) (lf 6107586579) (lf 16712130745)) (node (node (lf 11476885643) (lf 109964048269376) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 9002749779680795328532) (lf 16040452263) (lf 16040452263)) (lf 1827031) (lf 2056415)) (node (node (lf 12013723795) (lf 1044940126843371540) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 9003056033251550101540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136905372803303) (lf 3326245)) (node (node (lf 12550627475) (lf 14967079108) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 1098987173883838534) (lf 118211393151111) (lf 118211393151111)) (lf 141303419347177) (lf 3342697))) (node (node (node (lf 2617319431) (lf 1753174) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 8707529812508821061644) (lf 1368103) (lf 1368103)) (lf 1540295949585891350) (lf 16980599003)) (node (node (lf 85771571798148) (lf 1004379691844468744) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816619585683) (lf 7453331363877431509012) (lf 102816619585683) (lf 102816619585683)) (lf 1925351) (lf 8657969217)) (node (node (lf 83572884127876) (lf 122610311790628) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723839311931) (lf 882806693980209202) (lf 68723839311931) (lf 68723839311931)) (lf 15906726091) (lf 3424567)) (node (node (lf 121506572230805) (lf 1062972121162809418) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638012101) (lf 9003074066341757288518) (lf 15638012101) (lf 15638012101)) (lf 7718199347) (lf 3359103))) (node (node (node (lf 40133315338247) (lf 119859653066816) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368201) (lf 8560117989505461846028) (lf 1368201) (lf 1368201)) (lf 14362935448) (lf 139105067245757)) (node (node (lf 1187857) (lf 1004384090159480844) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 8707773011286746021908) (lf 135802102669491) (lf 135802102669491)) (lf 15906676933) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 122610311807014) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516155) (lf 1044956071775240242) (lf 516155) (lf 516155)) (lf 131957302051044) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 8559919828922833928200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 128657491869899) (lf 1135043461982863588) (lf 136349106503696)))) (node (node (node (node (lf 1161938600137375748) (lf 119856968712216) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1564815) (lf 9002839845076273135624) (lf 1564815) (lf 1564815)) (lf 16174932169) (lf 16577650871)) (node (node (lf 1006739467) (lf 7600896323561772761134) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422538) (lf 1044956069225103372) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 9224371956933029675210) (lf 1056879)) (node (node (lf 1204243) (lf 107764958527508) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 909834887874822180) (lf 136902151184567) (lf 136902151184567)) (lf 15503777959) (lf 3522845)) (node (node (lf 12416393353) (lf 122610311954488) (lf 12416393353) (lf 12416393353)) (node (lf 125357748953220) (lf 8707755018878469062716) (lf 125357748953220) (lf 125357748953220)) (lf 70926084186217) (lf 3408225))) (node (node (node (lf 10000343173) (lf 100067235512366) (lf 10000343173) (lf 10000343173)) (node (lf 10805780625) (lf 8707908112678497615880) (lf 10805780625) (lf 10805780625)) (lf 12470512453668972421138) (lf 16712114361)) (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 882803393432010772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 23623368736) (lf 2023615)) (node (node (lf 14161436819) (lf 1062972117538930708) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 891820489499525158) (lf 103916399583387) (lf 103916399583387)) (lf 16712081641) (lf 3309863)) (node (node (lf 14698373275) (lf 134153573490804) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575462789254) (lf 120960373522514) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17248952557) (lf 3457393))) (node (node (node (lf 4765048839) (lf 2064508) (lf 4765048839) (lf 4765048839)) (node (lf 1324114369164140550) (lf 7748371178268217606156) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 14430134423) (lf 16846250171)) (node (node (lf 5301739535) (lf 860278797419986952) (lf 5301739535) (lf 5301739535)) (node (lf 133053122240658) (lf 909834886801080340) (lf 133053122240658) (lf 133053122240658)) (lf 1876069) (lf 17249050817)) (node (node (lf 5838675991) (lf 860285396503117862) (lf 5838675991) (lf 5838675991)) (node (lf 1423205656265465884) (lf 945863685833375794) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 16846250187) (lf 3391803)) (node (node (lf 88521223348365) (lf 122610312167506) (lf 88521223348365) (lf 88521223348365)) (node (lf 128106595131529) (lf 9002956974950468698186) (lf 128106595131529) (lf 128106595131529)) (lf 16443662515) (lf 3539327))) (node (node (node (lf 9740205138888510980100) (lf 119860189937736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351817) (lf 9002857861673805905932) (lf 1351817) (lf 1351817)) (lf 16644636824) (lf 141304224719085)) (node (node (lf 1224988445433233416) (lf 1004400582834143244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 1062970468271489044) (lf 135801968320663) (lf 135801968320663)) (lf 15369543845) (lf 3260681)) (node (node (lf 18143619751945) (lf 1098983323579875366) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 909834889216999480) (lf 1564859) (lf 1564859)) (lf 1957999) (lf 3359055)) (node (node (lf 270351) (lf 6936642379230459625480) (lf 270351) (lf 270351)) (lf 1053962173398212746) (lf 138554908754148) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (node (lf 2214830097) (lf 909834885995773960) (lf 2214830097) (lf 2214830097)) (lf 131955221397648) (lf 70926621122665)) (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (node (lf 11142112669538808283150) (lf 9003074034455920082956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 9224371956382669815962) (lf 14093889000144529899582)) (node (node (lf 5570207763) (lf 1004411578487455764) (lf 5570207763) (lf 5570207763)) (node (lf 12953526425) (lf 1062957275205697572) (lf 12953526425) (lf 12953526425)) (lf 62129454243913) (lf 3473695)) (node (node (lf 3959660571) (lf 122610311987260) (lf 3959660571) (lf 3959660571)) (node (lf 12027664488512367419398) (lf 8560235109484052758588) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1657395039200723048) (lf 3514795))) (node (node (node (lf 13221601413) (lf 117659421818926) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 6789068428839538032652) (lf 1351717) (lf 1351717)) (lf 133055538421906) (lf 9445854497302812360888)) (node (node (lf 9887580933094851559428) (lf 138552290541646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1581201) (lf 8707664924895688933396) (lf 1581201) (lf 1581201)) (lf 942181) (lf 2105473)) (node (node (lf 1946361877) (lf 1004396186398179364) (lf 1946361877) (lf 1946361877)) (node (lf 138001260044443) (lf 8707809049979369701414) (lf 138001260044443) (lf 138001260044443)) (lf 1925227) (lf 3260715)) (node (node (lf 18143888187405) (lf 122610312069190) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490512069) (lf 134155184144500) (lf 13490512069) (lf 13490512069)) (lf 1974505) (lf 3277173))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 9002758782482003574796) (lf 12282290311) (lf 12282290311)) (lf 135804116164759) (lf 70926889492541)) (node (node (lf 9731956871) (lf 1004411577682149384) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 7453376399873705295892) (lf 31339772796967) (lf 31339772796967)) (lf 7852630117) (lf 3162371)) (node (node (lf 10268893319) (lf 107764958674982) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472861) (lf 1098986073164251186) (lf 139101174472861) (lf 139101174472861)) (lf 1941613) (lf 3375425)) (node (node (lf 121508719763613) (lf 1099008064269221996) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663051) (lf 9003074068540780544074) (lf 1663051) (lf 1663051)) (lf 16846315699) (lf 7084234350616960499728))) (node (node (node (lf 84122371432583) (lf 117661569302606) (lf 84122371432583) (lf 84122371432583)) (node (lf 1908873) (lf 1044942875085570060) (lf 1908873) (lf 1908873)) (lf 1558312547387064346) (lf 141304224653501)) (node (node (lf 79724190736521) (lf 1004411577950584844) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 6936777502612443775012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7986815079) (lf 3195149)) (node (node (lf 10330428900450345598996) (lf 1004411579963850794) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788228421268288241696) (lf 1062957276547874872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175194347) (lf 3490127)) (node (node (lf 1319067) (lf 990873291008933896) (lf 1319067) (lf 1319067)) (lf 22281027596) (lf 8121147495) (lf 95667712540696)))) (node (node (node (node (lf 1089541) (lf 113260167282716) (lf 1089541) (lf 1089541)) (node (lf 4362346521) (lf 1062957273326649352) (lf 4362346521) (lf 4362346521)) (lf 1728595) (lf 13872528070710259417144)) (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 7305649324896429572116) (lf 11745452199) (lf 11745452199)) (lf 138553297944732) (lf 2105567)) (node (node (lf 10134659219) (lf 945860935041040404) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780440) (lf 8560199067492894195748) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 13282160193960349040712) (lf 3195173)) (node (node (lf 10537361555) (lf 122609104093258) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 945864786552963142) (lf 118211393167559) (lf 118211393167559)) (lf 16175194349) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 1523770) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 160535408844804) (lf 7453151215494289850380) (lf 160535408844804) (lf 160535408844804)) (lf 22817964052) (lf 8255332411)) (node (node (lf 702640716170477700) (lf 9298276011418640646208) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 990893083023835156) (lf 1466419) (lf 1466419)) (lf 1594336947366314084) (lf 8658034801)) (node (node (lf 86321931657349) (lf 1004411579561197604) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150619963546) (lf 891820489767960618) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 3506479)) (node (node (lf 10478020865789331144716) (lf 1099000917913403462) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512009) (lf 8560199086184591867974) (lf 13490512009) (lf 13490512009)) (lf 7852679219) (lf 3187075))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (node (lf 1368229) (lf 882803392895139852) (lf 1368229) (lf 1368229)) (lf 14430052505) (lf 14020102025499227553852)) (node (node (lf 11745222791) (lf 1062972116733624328) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 9002902902068126203924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443580645) (lf 3285391)) (node (node (lf 14429642899) (lf 1004413778718703654) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 7748542335944778924082) (lf 138551150198940) (lf 138551150198940)) (lf 139104396091627) (lf 3522881)) (node (node (lf 121508719730829) (lf 6272523563778688778248) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829174300683) (lf 1099008066215379052) (lf 58829174300683) (lf 58829174300683)) (lf 8389599349) (lf 100065222246416))) (node (node (node (lf 9731907717) (lf 136354072559706) (lf 9731907717) (lf 9731907717)) (node (lf 1342130966160039946) (lf 9002902897670079692812) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 121510733439131) (lf 139104664395965)) (node (node (lf 9731940489) (lf 1062972117002059788) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 990889785562644516) (lf 66524816023607) (lf 66524816023607)) (lf 16040927463) (lf 3457297)) (node (node (lf 10268893321) (lf 1004411580500721714) (lf 10268893321) (lf 10268893321)) (node (lf 12953559201) (lf 9003056044246666379320) (lf 12953559201) (lf 12953559201)) (lf 16040943823) (lf 3408215)) (node (node (lf 1826977) (lf 882795696045195272) (lf 1826977) (lf 1826977)) (lf 13893198023) (lf 16712130803) (lf 113259898847256))))) (node (node (node (node (node (lf 90119) (lf 102264782405656) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 7748434226463977652232) (lf 1237135) (lf 1237135)) (lf 16040714383) (lf 16577880247)) (node (node (lf 13490135177) (lf 113261375242286) (lf 13490135177) (lf 13490135177)) (node (lf 128655344124075) (lf 8560235083095773691916) (lf 128655344124075) (lf 128655344124075)) (lf 120410684874907) (lf 9445872513899808129212)) (node (node (lf 10805715081) (lf 1004396185324437524) (lf 10805715081) (lf 10805715081)) (node (lf 1405189058262908952) (lf 990895283120865316) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 16040911015) (lf 3424537)) (node (node (lf 12416393365) (lf 107764958822456) (lf 12416393365) (lf 12416393365)) (node (lf 15302459589) (lf 1044942878306795580) (lf 15302459589) (lf 15302459589)) (lf 8855513644349823500462) (lf 3490139))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (node (lf 10805813401) (lf 990907375869902856) (lf 10805813401) (lf 10805813401)) (lf 63228026216531) (lf 141303956283625)) (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (node (lf 16040452239) (lf 882796796362145812) (lf 16040452239) (lf 16040452239)) (lf 1827023) (lf 2056383)) (node (node (lf 14161207443) (lf 1044957719029415956) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 9003074047650059616292) (lf 103916399648939) (lf 103916399648939)) (lf 16712016103) (lf 3162407)) (node (node (lf 14698111123) (lf 127556503724136) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575865450695) (lf 120959836651594) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16175177961) (lf 3178861))) (node (node (node (lf 4764803079) (lf 1785946) (lf 4764803079) (lf 4764803079)) (node (lf 30239724199943) (lf 9002677717688710758412) (lf 30239724199943) (lf 30239724199943)) (lf 1540295949585793046) (lf 16980598971)) (node (node (lf 1140973579) (lf 860268901815189512) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 8560136008302017871892) (lf 133603213631667) (lf 133603213631667)) (lf 1990887) (lf 1056833)) (node (node (lf 85771907383428) (lf 1062972118612672548) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 882808893003497522) (lf 68723570860061) (lf 68723570860061)) (lf 15906726059) (lf 3506487)) (node (node (lf 103914386186381) (lf 1098989367538040895) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495625) (lf 990907380299087946) (lf 13490495625) (lf 13490495625)) (lf 16577896691) (lf 3383707))) (node (node (node (lf 40133852209159) (lf 131954281152576) (lf 40133852209159) (lf 40133852209159)) (node (lf 1908903) (lf 882808890453360652) (lf 1908903) (lf 1908903)) (lf 16644751512) (lf 139105067180253)) (node (node (lf 9346855575561) (lf 1004392886252634124) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 9002920916466635718676) (lf 100617327796375) (lf 100617327796375)) (lf 15906676901) (lf 3383707)) (node (node (lf 1253401) (lf 1044940128051331110) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 882808893406150712) (lf 516151) (lf 516151)) (lf 138554573168874) (lf 3342663)) (node (node (lf 8117414155484147122316) (lf 9002641686692668473352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119860593516682) (lf 1135043461982863588) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (node (lf 8191210140627507527822) (lf 882808890184925192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 13893181585) (lf 9150697582724241866934)) (node (node (lf 1812045835) (lf 7896134300734210031662) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1098999264753647628) (lf 1433647) (lf 1433647)) (lf 8191345281055680184474) (lf 1007735)) (node (node (lf 1543675923) (lf 122608701046804) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 945863684893851684) (lf 12416639129) (lf 12416639129)) (lf 9076870068535266164902) (lf 3359007)) (node (node (lf 6789122479188201341064) (lf 1062972119954849848) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15302434948) (lf 9002902924058358759484) (lf 15302434948) (lf 15302434948)) (lf 13577380161132323242088) (lf 3440993))) (node (node (node (lf 13221568645) (lf 105564793733166) (lf 13221568645) (lf 13221568645)) (node (lf 12953329817) (lf 9003056017858387312648) (lf 12953329817) (lf 12953329817)) (lf 133055538446547) (lf 17249018089)) (node (node (lf 1140957195) (lf 136352327729216) (lf 1140957195) (lf 1140957195)) (node (lf 1581231) (lf 7305712375291212873748) (lf 1581231) (lf 1581231)) (lf 23623368736) (lf 1958111)) (node (node (lf 7748434236364146507923) (lf 1099000914557960212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 945863685028069414) (lf 102816351084699) (lf 102816351084699)) (lf 16175145161) (lf 3326247)) (node (node (lf 8043618171440365453450) (lf 134155385471092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442438) (lf 1044950575425060946) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974509) (lf 3482023))) (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (node (lf 12282355879) (lf 990882087370522636) (lf 12282355879) (lf 12282355879)) (lf 16577650887) (lf 16846119099)) (node (node (lf 3154239499) (lf 1004393985495842824) (lf 3154239499) (lf 3154239499)) (node (lf 133053390676114) (lf 120959433605140) (lf 133053390676114) (lf 133053390676114)) (lf 7315726437) (lf 17249018097)) (node (node (lf 5838659603) (lf 1004400584578973734) (lf 5838659603) (lf 5838659603)) (node (lf 106115557187741) (lf 120959433850930) (lf 106115557187741) (lf 106115557187741)) (lf 16846250155) (lf 3244349)) (node (node (lf 121506840682645) (lf 1062972121699680338) (lf 121506840682645) (lf 121506840682645)) (node (lf 1908937) (lf 1044956073385853002) (lf 1908937) (lf 1908937)) (lf 16577880275) (lf 5756068777307456864272))) (node (node (node (lf 9740205143286557491204) (lf 131954818023496) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1908901) (lf 891820487754694668) (lf 1908901) (lf 1908901)) (lf 1794139) (lf 141304224719069)) (node (node (lf 1224996691971784716) (lf 1004403881369075724) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 8707908119275567382548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9003074085041038983332) (lf 3293449)) (node (node (lf 31338296188949) (lf 1099000915765919782) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564855) (lf 945863686236028984) (lf 1564855) (lf 1564855)) (lf 7584211023) (lf 3408207)) (node (node (lf 221199) (lf 882786899952041992) (lf 221199) (lf 221199)) (lf 7315480589) (lf 138555110105316) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (node (lf 4362346525) (lf 945863683014803464) (lf 4362346525) (lf 4362346525)) (lf 16107815056) (lf 66528306077753)) (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 6567779561946705330196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 139103053766813) (lf 2105595)) (node (node (lf 5570224147) (lf 909808493555867668) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 1098986072224727076) (lf 16711688377) (lf 16711688377)) (lf 66527500755017) (lf 3490079)) (node (node (lf 6107144219) (lf 108864806051910) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106405347334) (lf 8707809062073997606972) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1657395039200706664) (lf 3539297))) (node (node (node (lf 11074183301) (lf 136351119769646) (lf 11074183301) (lf 11074183301)) (node (lf 19596091396) (lf 6936642381429482881036) (lf 19596091396) (lf 19596091396)) (lf 1089990970954113170) (lf 2056315)) (node (node (lf 86321394720907) (lf 138552827412566) (lf 86321394720907) (lf 86321394720907)) (node (lf 1974465) (lf 882806691966943252) (lf 1974465) (lf 1974465)) (lf 876647) (lf 8658067569)) (node (node (lf 1677893637) (lf 1004400584444756004) (lf 1677893637) (lf 1677893637)) (node (lf 7010609527555859234970) (lf 9003056034351061729318) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7449976939) (lf 3326251)) (node (node (lf 33537050976269) (lf 1062972120894373958) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490512069) (lf 1062977068562481256) (lf 13490512069) (lf 13490512069)) (lf 2105585) (lf 3252619))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 7305676342096147333132) (lf 15503646887) (lf 15503646887)) (lf 135804116066455) (lf 68727329366077)) (node (node (lf 13892722831) (lf 1004413776705437704) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796951) (lf 990900779605344276) (lf 31339772796951) (lf 31339772796951)) (lf 7315693605) (lf 3187075)) (node (node (lf 12282175639) (lf 122608701194278) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365660) (lf 7453376416366379712562) (lf 105565801365660) (lf 105565801365660)) (lf 7584194667) (lf 3408193)) (node (node (lf 103914386137229) (lf 1099008066416705644) (lf 103914386137229) (lf 103914386137229)) (node (lf 6107553867) (lf 1062970472432238674) (lf 6107553867) (lf 6107553867)) (lf 16309182643) (lf 85771570872336))) (node (node (node (lf 9731907719) (lf 119860592590926) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279761125512) (lf 1098986070614114316) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1558312547386998810) (lf 141304224522429)) (node (node (lf 9731956877) (lf 1004413776973873164) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 882803394505752612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274567) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 107764085415986) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705601568) (lf 1098986073566904376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16175194343) (lf 3539279)) (node (node (lf 1319063) (lf 8559955857719852957704) (lf 1319063) (lf 1319063)) (lf 1695823) (lf 8121147479) (lf 1245208)))) (node (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (node (lf 270361) (lf 1098986070345678856) (lf 270361) (lf 270361)) (lf 6107619411) (lf 136905775554793)) (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 7453223277486374420500) (lf 11745452175) (lf 11745452175)) (lf 138553297944732) (lf 2105535)) (node (node (lf 10403094675) (lf 1004418175557320724) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9002920925262728740900) (lf 1531963) (lf 1531963)) (lf 13282196222757368004680) (lf 3227941)) (node (node (lf 10537361547) (lf 115461875818578) (lf 10537361547) (lf 10537361547)) (node (lf 127007486189767) (lf 120959568216134) (lf 127007486189767) (lf 127007486189767)) (lf 16175194345) (lf 3178857))) (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (node (lf 160535408844804) (lf 7748299120674179547148) (lf 160535408844804) (lf 160535408844804)) (lf 1761367) (lf 8255135803)) (node (node (lf 79174300680324) (lf 9298276019115222040654) (lf 79174300680324) (lf 79174300680324)) (node (lf 32439284424723) (lf 8707691946493453205524) (lf 32439284424723) (lf 32439284424723)) (lf 1892581) (lf 1056889)) (node (node (lf 702645114753925252) (lf 1004413778584485924) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 1044942877098836010) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7181262891) (lf 3162419)) (node (node (lf 10478020867438799912972) (lf 1004418179181199434) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15638012103) (lf 9002920943954426413126) (lf 15638012103) (lf 15638012103)) (lf 7986896979) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 109964048269376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 9002812825677532119052) (lf 12416508069) (lf 12416508069)) (lf 16711868569) (lf 14020102025498824900668)) (node (node (lf 13892706439) (lf 1098953083654234120) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 7748542319452104507412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638241477) (lf 3293443)) (node (node (lf 12282159239) (lf 945860936248999974) (lf 12282159239) (lf 12282159239)) (node (lf 138551351550108) (lf 8560199075189475590194) (lf 138551351550108) (lf 138551351550108)) (lf 139104396091621) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 6789032397843495747592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519692063694858) (lf 9003074085033454960744) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 13724936103172250681444) (lf 105562780467216))) (node (node (node (lf 10268778629) (lf 138555109113976) (lf 10268778629) (lf 10268778629)) (node (lf 1342130966965346314) (lf 7748542315054057996300) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 138003542139083) (lf 139104127525053)) (node (node (lf 9731940489) (lf 1099000914021089292) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 882806693040685092) (lf 66524279136281) (lf 66524279136281)) (lf 16577798375) (lf 3490065)) (node (node (lf 12416393367) (lf 945860937054306354) (lf 12416393367) (lf 12416393367)) (node (lf 17248559293) (lf 9003074058645175894072) (lf 17248559293) (lf 17248559293)) (lf 16040943791) (lf 3424599)) (node (node (lf 1269911) (lf 9002749773083725561864) (lf 1269911) (lf 1269911)) (lf 16040714443) (lf 16712130791) (lf 131951596797976))))) (node (node (node (node (node (lf 155655) (lf 105563317338136) (lf 155655) (lf 155655)) (node (lf 1564823) (lf 990889783683596296) (lf 1564823) (lf 1564823)) (lf 131405532717199) (lf 16577781975)) (node (node (lf 7379382255801213173892) (lf 138550143057966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128654538793098) (lf 8707809035685718540300) (lf 128654538793098) (lf 128654538793098)) (lf 138003407855771) (lf 9335178535360133824700)) (node (node (lf 1187977) (lf 1004403881905946644) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 8707709969688055742500) (lf 12953526455) (lf 12953526455)) (lf 16577781959) (lf 3490073)) (node (node (lf 10805780617) (lf 122608701341752) (lf 10805780617) (lf 10805780617)) (node (lf 13423386756) (lf 1062957276816310332) (lf 13423386756) (lf 13423386756)) (lf 1974385) (lf 3318163))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (node (lf 10805813393) (lf 8707809033486695284744) (lf 10805813393) (lf 10805813393)) (lf 50033618214931) (lf 17249018101)) (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 8707610881700160389140) (lf 96218744414351) (lf 96218744414351)) (lf 2883712) (lf 2023663)) (node (node (lf 12013756563) (lf 1062930883168165908) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 882803394639970342) (lf 103916399648923) (lf 103916399648923)) (lf 136905372803301) (lf 3211559)) (node (node (lf 12550627467) (lf 127558315704424) (lf 12550627467) (lf 12550627467)) (node (lf 963883583378350214) (lf 1044946177378549834) (lf 963883583378350214) (lf 963883583378350214)) (lf 16175177961) (lf 3244397))) (node (node (node (lf 4764852231) (lf 1966192) (lf 4764852231) (lf 4764852231)) (node (lf 1324087980348203014) (lf 6789140486433576091660) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14430134471) (lf 16846315739)) (node (node (lf 1140973575) (lf 1004384089891045384) (lf 1140973575) (lf 1140973575)) (node (lf 102266796662930) (lf 8707709960891962720276) (lf 102266796662930) (lf 102266796662930)) (lf 1990891) (lf 17249050873)) (node (node (lf 85772108734596) (lf 1099000915631702052) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723839311901) (lf 891820490304831538) (lf 68723839311901) (lf 68723839311901)) (lf 16040943819) (lf 3522871)) (node (node (lf 121506572230797) (lf 1098989372571549770) (lf 121506572230797) (lf 121506572230797)) (node (lf 15638012101) (lf 8560235117180634153034) (lf 15638012101) (lf 15638012101)) (lf 16846332147) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 136352327729216) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508041) (lf 7748479264659274694668) (lf 12416508041) (lf 12416508041)) (lf 136353804779672) (lf 139105067180221)) (node (node (lf 18143082815497) (lf 860278797688422412) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 8707809040083765051412) (lf 135801968418983) (lf 135801968418983)) (lf 16443547845) (lf 3178761)) (node (node (lf 13745439023113) (lf 1062954526560845862) (lf 13745439023113) (lf 13745439023113)) (node (lf 516143) (lf 8707709980683172020280) (lf 516143) (lf 516143)) (lf 138554371817700) (lf 3162443)) (node (node (lf 8117414157133615890572) (lf 6051198663690790535176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 128656686538890) (lf 138555110105330) (lf 100065222246416)))) (node (node (node (node (lf 1138821) (lf 136349643374616) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 990895281241817096) (lf 1318945) (lf 1318945)) (lf 16107815112) (lf 2039929)) (node (node (lf 2885787659) (lf 8043708253324154880046) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 8707908114877520871436) (lf 25841409253391) (lf 25841409253391)) (lf 9224371956933029675162) (lf 1007727)) (node (node (lf 1812111379) (lf 891794094777950228) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 120959433736228) (lf 16711622839) (lf 16711622839)) (lf 1908841) (lf 3408159)) (node (node (lf 1269787) (lf 107764958855228) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 7748542341442337062972) (lf 47834058006599) (lf 47834058006599)) (lf 1657386792662171752) (lf 3473761))) (node (node (node (lf 10000375941) (lf 109962840309806) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 9003074032256896827400) (lf 12953329809) (lf 12953329809)) (lf 119861130453138) (lf 17249018041)) (node (node (lf 1140957189) (lf 138551351017536) (lf 1140957189) (lf 1140957189)) (node (lf 1433745) (lf 7453286327881157722132) (lf 1433745) (lf 1433745)) (lf 23623368736) (lf 1958079)) (node (node (lf 1220629) (lf 860278799299035172) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1044942876830400550) (lf 138001260109995) (lf 138001260109995)) (lf 16712016073) (lf 3162411)) (node (node (lf 1286173) (lf 1004413780866187334) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 127558114377832) (lf 1646665) (lf 1646665)) (lf 17248952553) (lf 3506545))) (node (node (node (lf 10134560903) (lf 109963377180726) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 8560027917512914272268) (lf 11745419399) (lf 11745419399)) (lf 14430036119) (lf 9298289549712696230074)) (node (node (lf 5301985295) (lf 107764958429192) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 1044942875622440980) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7852597349) (lf 17249018049)) (node (node (lf 5838921751) (lf 860288695038050342) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 1044942877635706930) (lf 139101174472891) (lf 139101174472891)) (lf 15772246187) (lf 3277117)) (node (node (lf 103914654638221) (lf 129757339156588) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646729) (lf 1098999268914397258) (lf 1646729) (lf 1646729)) (lf 16577880243) (lf 83572547584016))) (node (node (node (lf 9740205143287027277830) (lf 136352864600136) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515657) (lf 945863683283238924) (lf 1515657) (lf 1515657)) (lf 67626072694859) (lf 141304224719037)) (node (node (lf 1224996691971784712) (lf 107764958461964) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 9003056024455457079316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892455) (lf 3326217)) (node (node (lf 31337759285257) (lf 107764958707754) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 120959433900088) (lf 1564847) (lf 1564847)) (lf 7584210991) (lf 3440975)) (node (node (lf 188431) (lf 7305577260705321746440) (lf 188431) (lf 188431)) (lf 22280749068) (lf 2023543) (lf 85772107743256)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (node (lf 270365) (lf 120959433506824) (lf 270365) (lf 270365)) (lf 131955221397648) (lf 70926621024313)) (node (node (lf 9597722763) (lf 119858981978166) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 6936714443421567451156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16913244378) (lf 2105591)) (node (node (lf 5570256915) (lf 909832138022010900) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184537) (lf 9002902910864219226148) (lf 136902151184537) (lf 136902151184537)) (lf 66528037642313) (lf 3522847)) (node (node (lf 3959644179) (lf 122608835657798) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504451858438) (lf 1044956072446328892) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132507192107241) (lf 3162467))) (node (node (node (lf 13221666949) (lf 138550143057966) (lf 13221666949) (lf 13221666949)) (node (lf 19596607525) (lf 882786900220477452) (lf 19596607525) (lf 19596607525)) (lf 7852417045) (lf 8389615707)) (node (node (lf 86321394720901) (lf 138553095848026) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974417) (lf 7453313349478921994260) (lf 1974417) (lf 1974417)) (lf 942183) (lf 1056893)) (node (node (lf 10182728842672787832836) (lf 107764958658596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 882803394908405802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8255283307) (lf 3359023)) (node (node (lf 10478020867438799962132) (lf 1098987168514752575) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 110514274869385) (lf 1099005865581510760) (lf 110514274869385) (lf 110514274869385)) (lf 1990771) (lf 3424633))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (node (lf 15503515783) (lf 8560054939110678544396) (lf 15503515783) (lf 15503515783)) (lf 9076798001593970114710) (lf 14020102025499227619436)) (node (node (lf 11745222795) (lf 1004418174752014344) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 8560181044298291658772) (lf 65424767508531) (lf 65424767508531)) (lf 7852564517) (lf 3195139)) (node (node (lf 14429659287) (lf 891817740720455718) (lf 14429659287) (lf 14429659287)) (node (lf 138551351550138) (lf 7748524321546269409330) (lf 138551351550138) (lf 138551351550138)) (lf 8389533805) (lf 3440961)) (node (node (lf 121506572181645) (lf 5460866824533992112136) (lf 121506572181645) (lf 121506572181645)) (node (lf 5302214667) (lf 8707908153360427843666) (lf 5302214667) (lf 5302214667)) (lf 9224480056519836713138) (lf 95667175669776))) (node (node (node (lf 10268778631) (lf 136353267253326) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 990900779068473356) (lf 1400875) (lf 1400875)) (lf 121510733439179) (lf 139104664527069)) (node (node (lf 1187983) (lf 1004418175020449804) (lf 1187983) (lf 1187983)) (node (lf 1515577) (lf 7453286336677250744356) (lf 1515577) (lf 1515577)) (lf 7047274535) (lf 3293453)) (node (node (lf 84122774184073) (lf 107764958773298) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705568800) (lf 9002902921859335503928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16175194319) (lf 3162451)) (node (node (lf 1319055) (lf 8707529810309797806088) (lf 1319055) (lf 1319055)) (lf 1504262753983479822) (lf 8121147447) (lf 105563317338136)))) (node (node (node (node (lf 1409359877) (lf 95667980976156) (lf 1409359877) (lf 1409359877)) (node (lf 4362346513) (lf 9002902895471056437256) (lf 4362346513) (lf 4362346513)) (lf 7718232147) (lf 16712130805)) (node (node (lf 11476787339) (lf 105565599039546) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 8560027921910960783380) (lf 16040452267) (lf 16040452267)) (lf 16913244316) (lf 2056439)) (node (node (lf 12013707411) (lf 122610311659540) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 8707809048879858073636) (lf 33539064487979) (lf 33539064487979)) (lf 13282196226605860044872) (lf 3260709)) (node (node (lf 12550643867) (lf 122609640964178) (lf 12550643867) (lf 12550643867)) (node (lf 113812943986823) (lf 1044943978355294278) (lf 113812943986823) (lf 113812943986823)) (lf 16175194345) (lf 3211625))) (node (node (node (lf 1006706695) (lf 1638472) (lf 1006706695) (lf 1006706695)) (node (lf 15369281669) (lf 990873291277369356) (lf 15369281669) (lf 15369281669)) (lf 65426781003847) (lf 16980599027)) (node (node (lf 85771571798154) (lf 9298276025712291807322) (lf 85771571798154) (lf 85771571798154)) (node (lf 1378164161762451474) (lf 882808890990231572) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1925349) (lf 8658034753)) (node (node (lf 702645114753925252) (lf 945860936114782244) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 8707809052178392956970) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3227955)) (node (node (lf 86322065875085) (lf 122610312101962) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512009) (lf 1098999268645961798) (lf 13490512009) (lf 13490512009)) (lf 7986896947) (lf 3391869))) (node (node (node (lf 1122313) (lf 113262583201856) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 882806691430072332) (lf 11208532105) (lf 11208532105)) (lf 16711753881) (lf 139105067245805)) (node (node (lf 13892968591) (lf 1098983321566609416) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 990902978628632596) (lf 101717107957927) (lf 101717107957927)) (lf 15638241445) (lf 3326211)) (node (node (lf 14429642887) (lf 1004418176765280294) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 8560235103986494619698) (lf 1564735) (lf 1564735)) (lf 1135039063399416036) (lf 3162439)) (node (node (lf 8117288054694580748428) (lf 882782501905465352) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 129207314800843) (lf 139104933028083) (lf 109960827043856))) (node (node (node (lf 10268844169) (lf 100067235512366) (lf 10268844169) (lf 10268844169)) (node (lf 102816082649227) (lf 8560199054298754662412) (lf 102816082649227) (lf 102816082649227)) (lf 121510733373595) (lf 9445872513900345131228)) (node (node (lf 10805715085) (lf 1004392886789505044) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023577) (lf 9002839860469435924516) (lf 66524816023577) (lf 66524816023577)) (lf 15638257863) (lf 3522833)) (node (node (lf 88520954912905) (lf 1004418177570586674) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526433) (lf 891820490975920188) (lf 12953526433) (lf 12953526433)) (lf 16040911055) (lf 3539287)) (node (node (lf 1269903) (lf 882798994580127752) (lf 1269903) (lf 1269903)) (lf 13893197967) (lf 16712130775) (lf 138548666662936))))) (node (node (node (node (node (lf 155659) (lf 117657945423896) (lf 155659) (lf 155659)) (node (lf 1826967) (lf 882806691161636872) (lf 1826967) (lf 1826967)) (lf 8781650092016033906830) (lf 16577781943)) (node (node (lf 1138699) (lf 7600878309163263246382) (lf 1138699) (lf 1138699)) (node (lf 128655344099466) (lf 9002956940865608237068) (lf 128655344099466) (lf 128655344099466)) (lf 138003407790235) (lf 9445872510601273245884)) (node (node (lf 1319057) (lf 1004406080929234964) (lf 1319057) (lf 1319057)) (node (lf 106115288719513) (lf 891820489365307428) (lf 106115288719513) (lf 106115288719513)) (lf 16577781927) (lf 3391773)) (node (node (lf 12416458905) (lf 1004413779926663224) (lf 12416458905) (lf 12416458905)) (node (lf 125357748953220) (lf 990900782289698876) (lf 125357748953220) (lf 125357748953220)) (lf 62129856946281) (lf 3375457))) (node (node (node (lf 9463472261) (lf 1425454) (lf 9463472261) (lf 9463472261)) (node (lf 12953329821) (lf 1098999264485212168) (lf 12953329821) (lf 12953329821)) (lf 63227757748243) (lf 16712114409)) (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 8707628896098669903892) (lf 131403384971407) (lf 131403384971407)) (lf 2883616) (lf 2023647)) (node (node (lf 14161240211) (lf 1062954525352886292) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 882806693174902822) (lf 138001394393267) (lf 138001394393267)) (lf 16712016101) (lf 3260711)) (node (node (lf 14698111115) (lf 129757338959980) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177416278150) (lf 1098989372907094090) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 17248952557) (lf 3285391))) (node (node (node (lf 4764917767) (lf 2031736) (lf 4764917767) (lf 4764917767)) (node (lf 1324114368627269638) (lf 882795696313630732) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 16577650899) (lf 16846250203)) (node (node (lf 3154255887) (lf 1004392885984198664) (lf 3154255887) (lf 3154255887)) (node (lf 133053390700723) (lf 891820488291565588) (lf 133053390700723) (lf 133053390700723)) (lf 133056612319460) (lf 17249050865)) (node (node (lf 3691192343) (lf 860280998456541222) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656064114716) (lf 909834888814346290) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16040943787) (lf 3277113)) (node (node (lf 121508719730843) (lf 1099000918181838922) (lf 121508719730843) (lf 121508719730843)) (node (lf 13490495625) (lf 8707809069770579001418) (lf 13490495625) (lf 13490495625)) (lf 16443662547) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 138551351017536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515685) (lf 990895281510252556) (lf 1515685) (lf 1515685)) (lf 136353804779672) (lf 139105067049149)) (node (node (lf 10035172900632860393480) (lf 1004393985764278284) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 1044956069761974292) (lf 135801968418967) (lf 135801968418967)) (lf 16443547813) (lf 3211529)) (node (node (lf 31337759301653) (lf 1062972118746890278) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 891820490707484728) (lf 1581247) (lf 1581247)) (lf 138554573168868) (lf 3391821)) (node (node (lf 270363) (lf 6789068426640514777096) (lf 270363) (lf 270363)) (lf 128657491845258) (lf 136355885498596) (lf 102264245534736)))) (node (node (node (node (lf 1204357) (lf 8855301930079440338968) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 8707709954294892953608) (lf 2214830105) (lf 2214830105)) (lf 13826064528) (lf 66528440393833)) (node (node (lf 5033271307) (lf 102266795671606) (lf 5033271307) (lf 5033271307)) (node (lf 61026049810471) (lf 9003056020057410568204) (lf 61026049810471) (lf 61026049810471)) (lf 9224371956933029609626) (lf 974959)) (node (node (lf 3422724115) (lf 891817739512496148) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 1044942876696182820) (lf 136901614297241) (lf 136901614297241)) (lf 66528037642343) (lf 3440927)) (node (node (lf 1946378251) (lf 1004413780195098684) (lf 1946378251) (lf 1946378251)) (node (lf 47833655336967) (lf 9002920938456868274236) (lf 47833655336967) (lf 47833655336967)) (lf 1657395039200723052) (lf 3490145))) (node (node (node (lf 11074117765) (lf 113261375242286) (lf 11074117765) (lf 11074117765)) (node (lf 864779649611399312) (lf 6051198665889813790732) (lf 864779649611399312) (lf 864779649611399312)) (lf 133055269986450) (lf 16712016057)) (node (node (lf 1946296333) (lf 138551887888456) (lf 1946296333) (lf 1946296333)) (node (lf 1974447) (lf 8560090972305744085012) (lf 1974447) (lf 1974447)) (lf 843877) (lf 9445859000902036996286)) (node (node (lf 1677893651) (lf 1004393987374891044) (lf 1677893651) (lf 1677893651)) (node (lf 138001260109979) (lf 1098986072358944806) (lf 138001260109979) (lf 138001260109979)) (lf 9150666052579048063176) (lf 3244331)) (node (node (lf 15944730714125) (lf 1004418178912763974) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 129757137633388) (lf 57729259986953) (lf 57729259986953)) (lf 17248952553) (lf 3539313))) (node (node (node (lf 13355786375) (lf 113261912113206) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 9002749775282748817420) (lf 15503581351) (lf 15503581351)) (lf 16577650839) (lf 2072701)) (node (node (lf 9731956875) (lf 122608700948488) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 1062957274131955732) (lf 1499191) (lf 1499191)) (lf 7047258149) (lf 1157563659344281792)) (node (node (lf 10268893331) (lf 860290894061338662) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021021) (lf 1062957276145221682) (lf 139100906021021) (lf 139100906021021)) (lf 9224444023324234301610) (lf 3350935)) (node (node (lf 121506840682637) (lf 134155385667700) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012041) (lf 9003056054142271029322) (lf 15638012041) (lf 15638012041)) (lf 16846315731) (lf 83572547584016))) (node (node (node (lf 9740205143287027277828) (lf 138551887888456) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1908921) (lf 120959433539596) (lf 1908921) (lf 1908921)) (lf 50033349713947) (lf 141304224653533)) (node (node (lf 1224996691971768328) (lf 122608700981260) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 9003074038853966594068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449944167) (lf 3178765)) (node (node (lf 10330320810210796666888) (lf 122608701227050) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581121) (lf 1044942878038360120) (lf 1581121) (lf 1581121)) (lf 7449731119) (lf 3457359)) (node (node (lf 10551816850932691550222) (lf 7453151213295266594824) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 182526178574348) (lf 8121147507) (lf 7084252369413516525592)))) (node (node (node (node (lf 80273610948740) (lf 109961632350236) (lf 80273610948740) (lf 80273610948740)) (node (lf 2214797329) (lf 1044942874817134600) (lf 2214797329) (lf 2214797329)) (lf 16107765904) (lf 13872528070710259515496)) (node (node (lf 10403029131) (lf 131953610063926) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 882795696850501652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14832844956) (lf 2105583)) (node (node (lf 5570453523) (lf 1004413777510744084) (lf 5570453523) (lf 5570453523)) (node (lf 16711622809) (lf 7748542328248197529636) (lf 16711622809) (lf 16711622809)) (lf 13282196226605860044900) (lf 3178789)) (node (node (lf 6107389979) (lf 111063829307466) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511622) (lf 8707908141265799938108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175194349) (lf 3309923))) (node (node (node (lf 13221798021) (lf 1490998) (lf 13221798021) (lf 13221798021)) (node (lf 160535408844804) (lf 7305577262904345001996) (lf 160535408844804) (lf 160535408844804)) (lf 186924762021908) (lf 8389615675)) (node (node (lf 702640716170477700) (lf 9298276005921082507318) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 7748461254658811691028) (lf 131954281660560) (lf 131954281660560)) (lf 942187) (lf 8658067521)) (node (node (lf 86321931657363) (lf 122608701177892) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029082) (lf 882806693443338282) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 3457327)) (node (node (lf 10478020867438799962124) (lf 1098987173548294214) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1646791) (lf 1099008064604766316) (lf 1646791) (lf 1646791)) (lf 7852679251) (lf 3449251))) (node (node (node (lf 13355901063) (lf 109963645616186) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 9002776796880513089548) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16711868617) (lf 14020102025499227619388)) (node (node (lf 13892706443) (lf 122610311561224) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 8707754996888236507156) (lf 31339772698647) (lf 31339772698647)) (lf 15906709733) (lf 3219847)) (node (node (lf 12282159251) (lf 1004411579695415334) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730652) (lf 990900781618610226) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 13429788193594314408036) (lf 3506497)) (node (node (lf 121508719730837) (lf 6051162634893771505672) (lf 121508719730837) (lf 121508719730837)) (node (lf 58829979639883) (lf 1062977070173093992) (lf 58829979639883) (lf 58829979639883)) (lf 2007157) (lf 1179664))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342130966965370923) (lf 8560181039900245147660) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 138003542139091) (lf 139104664527037)) (node (node (lf 88520417976457) (lf 122610311593996) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558553) (lf 7748434241857140441124) (lf 35737953558553) (lf 35737953558553)) (lf 6912794663) (lf 3375377)) (node (node (lf 10268893333) (lf 122608701292594) (lf 10268893333) (lf 10268893333)) (node (lf 12953559225) (lf 8560199078488010473528) (lf 12953559225) (lf 12953559225)) (lf 16175194287) (lf 3424597)) (node (node (lf 1564833) (lf 9002677715489687502856) (lf 1564833) (lf 1564833)) (lf 1504262753983447054) (lf 7986667575) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (node (lf 270353) (lf 8560199052099731406856) (lf 270353) (lf 270353)) (lf 7718264915) (lf 16712130793)) (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 8707601874500905631764) (lf 11745419407) (lf 11745419407)) (lf 1827035) (lf 2056431)) (node (node (lf 14161191059) (lf 1044916484390248468) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1044956070835716132) (lf 32439015923739) (lf 32439015923739)) (lf 13282196226605860028488) (lf 3309861)) (node (node (lf 14698127515) (lf 14765555903) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 1062958376864809030) (lf 127008023109831) (lf 127008023109831)) (lf 1974511) (lf 3309929))) (node (node (node (lf 1543577607) (lf 1687630) (lf 1543577607) (lf 1543577607)) (node (lf 15302172804) (lf 8559955859918876213260) (lf 15302172804) (lf 15302172804)) (lf 47834326425623) (lf 16980599019)) (node (node (lf 85771370446980) (lf 122605479125012) (lf 85771370446980) (lf 85771370446980)) (node (lf 1378164162030886930) (lf 7305757411287486660628) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1990885) (lf 1056881)) (node (node (lf 85772108734610) (lf 1004418176631062564) (lf 85772108734610) (lf 85772108734610)) (node (lf 35738222026781) (lf 9003056036550084984874) (lf 35738222026781) (lf 35738222026781)) (lf 16846266603) (lf 3277107)) (node (node (lf 103914386186389) (lf 1044946177043005514) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646789) (lf 9003056051943247773766) (lf 1646789) (lf 1646789)) (lf 8255332435) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515687) (lf 7305739392490930634764) (lf 1515687) (lf 1515687)) (lf 16644751560) (lf 139105067245789)) (node (node (lf 7600842263877932630150) (lf 1099000913752653832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 8560199058696801173524) (lf 101717107957911) (lf 101717107957911)) (lf 16443613413) (lf 3350935)) (node (node (lf 14429905047) (lf 120959098208294) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 8707809056576439468082) (lf 532543) (lf 532543)) (lf 1135039063399416036) (lf 3211591)) (node (node (lf 8117414157133615939732) (lf 990868892962357256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 120410416439435) (lf 139104933028069) (lf 113259361976336))) (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (node (lf 129204361715851) (lf 9002920912068589207564) (lf 129204361715851) (lf 129204361715851)) (lf 138003542139035) (lf 9445872513900345131196)) (node (node (lf 10805715085) (lf 860278798225293332) (lf 10805715085) (lf 10805715085)) (node (lf 1405158271937331224) (lf 882808892063973412) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 15638257831) (lf 3277077)) (node (node (lf 10805780629) (lf 122610311905330) (lf 10805780629) (lf 10805780629)) (node (lf 9445602264933595545760) (lf 909834889485434940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040911023) (lf 3359067)) (node (node (lf 1564827) (lf 882803392626704392) (lf 1564827) (lf 1564827)) (lf 16040714439) (lf 16712130743) (lf 95667712540696))))))
set_option maxRecDepth 524288 in
private def p23651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c3ac47458eb61d1237ec75b0df907be3c881ee8ee31e443b8474f8f221e0a37dc7910df51c163c8870480131d3c00447218e9e1c82376c74f0dd91b6e3c286da8deb1e1437a47a98f561ea23b7c7ab0edd1cde3d587368eef1edc3bb477b8f6e1dea3d8c7bf0f791e063df87808ecf1efc3b347498f7e1d223cac7c30f291b763e186dc8ed31f0c3b447a78f4e1ec23a6c7a70e991d1e3d387468e971ecc3a546f38f661bca25cc7b909711b463dc86d08eeb1ee43ba46918f8a1a423ccc7c90d211e5e3e386908f2b1f0434844b98f2a12e238ac79909711c4e3cb84b883df1c4c0f747118e2207ba387c71503dd1c2e38781ee8dbb1c2c0f740098dba002236dc6db00111b5636a80088da31b440044cd587f20fa2669c4d10475334601a838a86430d841904cb3893e32ca667c2211959328e1b48ca2828b127c0a24c7d86ce31f263fc36918fd333610f84aa8e0314ec3804c558ba63152665c4d3185530760188c1c8eff124c3bf4cc9806a3012154c36d0551101e25184068913127c24442ed86d60bb2178c36b05e10bce1b582f286770da419d433586d20cd2199c36906651156250845485d70dac17542ef86d60bba1bfc36706fd124624f8490891b127c246448b893e122a247c49f091d32be1878cae984b0dac6124cc7806a2ff2662c1d7027d330e0b88cc18f161c0e3db87028e1b1c340f74cbf837e082a3a0c7b70e8132f6028820a965f06740ed4aa395462cba65dc29b197302741424cb78a0e13fc3184cb58ab2156c2634cb3834e05121d5c0590a120eaa658c0d901aa005a64ccc4f193132be1b585ff02a60bba656c6c3095132ae19f8ca696571904249868095472cac21a8aa2975310d45d44ca9886a2eaa384c1a7019e082a0dac2150f2606d43ad8708994f08846494471832e18ec20d847080ff01fc652c2290315328e3218334994300ac1c44c9f8942117a64ec5730ae2131a64dc36b02a60baa3dac7b70f69326610a84a8992f0a641414c958d2a1a7433e48598ba6325240dc85910353256094842e99271b0c2548c4306e52166432833f10b10cde1b48336992307c40fd818a8e6714e404684b904f21e643a78732991f07e4103818a991b320c11181fb03bd322e08f8430991312842314c87893e12842154c858a0e140c3574c838446062a640c11f085d31fe3218336987f1b1c61f4c7d8d920dfa63dc4f3008631e628d806b0f3f1e7c375c7850dd52f9e35486a717cd31de063829486730da419c4c7586d2190c19c4c73833a0782638c54d014a0a1a637c4e7047d22660468539016222646354c6d8afe15ec2634c6b811a09ea455c3fb07d1226639686ee901b2034455889105fa2262455c2f705f622aa406c80d10020be44024c6986d217142e4833a8e03024c13d45af8f0a1c022cec5af0b3a1aba633c02f047d289e33c85e49447288c21a8a2698cb1304261864c98c71b2434142938ada0d94063829289571afc2554c6189a614e40468c2b04f21cb438b4c5f989a1b143574c5d894612841d54c5b812609e239dc7b90e75316662c84d509a62eda62ccb1109a22c4a62bc4c70bba157262ac12908650b661b182d898a7026c1f14c51833e066c1f147358f861cd2627c7890e0f1efc3834c4d8c7e18f631e84c6818315142c140bd817a00340604c4b81360f92624c64109261a0a623c09b07cd311626b85410ac131061108c410956310e3ab878f8f221e3a620c22106e930fe2b886ae987b127c1b4864b0d5d0e1e01a83869877174c09482c883cb170c26385fb0bcd078e0f181f103c908e62678238987308dc61bc0690f771c64373c7bb0dcd30d60b1806a9867040405d4c318c861aba617c6c70cf930b633d85629857008c11d4c27804e309a614c0b7037a072410547a58f661e92613c0f901753096304815f05dd308604b8c2098471c5c11b4c218022003404a80fb010a307e0be81750415307625f838a8b4316842ca86ae9837174432582ca9833135411d4c17842a07bc254870b0f861e1a60ac71d0dff1e9c37f46238c36188c35741458c82123209fc145001e04fa609c099016d30461e5852f181f187c31586ae981b153405283e49817026414c82848e57046c08c820a8e47302c39146878946160420346858d0a1a4c34346df8dbe1caa3b2c7290ec31e143b0475d8f721d92369c6d30eb9302e3dc879a8e5b1ee43964c09802a050a603c4e1071530161df838498070554105479d89e60e4a39fc01918011b5e36b879c8db31b6439f475f8dae1d7a600c4e9047d1c963dd872497ff136c1e0838697fb13941c54bfb823a050a5fcc3b707111cf63dc87228e5f1cf43d9872e97ef13d428d4bf581de1be63c685678f561be20acc15902ba005a2b1c567097a158a0adc15b02ae005a5f9c151029e005a3bfc641033e1232371c0c701d90dce1af83728dc315b435f80c7043e12ac3c3878d0dc61b843bf86f90f5211cc07583eb0b1d17ae04e829b051101e608e82c880e701cc03c80168bcb17ac25f85e497e304745f7c5c905912fb60f981fb03c12fae0cd819f07cd2da65b483eb16e12fa634d869917cf07040e5820a97cb07d40fe81e097c7130c161825697c3014402a820a97bf00c41c54bdd805a050a4ebc9d717ba006c00f8a2e97bb275c4f2802313a9275e00e8021004a275a1b8c22106e1) (q (ReplayFast.packedGroup 6 0xcc351869b06da0d9c11f84bd09c60a0c4b289470dee075c33e83548def15444b486a306d21a6c4a7867f0ca60c7444f46f380c624b42dec03318dd0626379871a80c7018c137895100c616f40c483ad12c6133c031836b06ce007c11c871f0e321bac36b86f70c1a0c640b187108def0eb428d84f30ded1c4603580430def0ec44aa463981320a020c4c063031216f613688c886af12cc28b418980c60d9c1b581890632258c2678d6f1292007c11c87170e3a1b4c3d3860d06ae256c4b185bd08c10d5e1b483670b820e0c27284e112d225942ed8653086a193c4a788ff06ae257a0c4c96300c6058c18b81891192007c11c87170e3e1b4c2d7863912d213942f285e70712171c01a803112b623fc4728111026a06cc4a7867912bd18e64b18317031223240c188ff086a256c22f85bd887611144aa8231875e13cc021839480c708c44a6806312a216f4423863912c609cc309808312d213946504639878a18e22dec5bd0a5a18e626d820503ee35aa2dec69b0d5218c41e3c2d304e50d862c2841686bb0db41b382b682d713f41d44063929a0dac1b3880d00c6189c0b5431f823e05020b5c94d00c61d446b789490462258c13984cf04721c5c38f87190e7616bc36b836102d623fa169c4e505230f1c650416b9ada01741b58367101a18341b4835d06da04140b588051002200c3ff87cf026a0b4c063821d01da0644388416b86d20d741b5836d02ce05ac14882f7111e21f415e87e5096a18e42de80c701da145c37b856d0d821e52148c36906ba0db41b38881113a1fa406380ed0dee1cd436e831f05210d861b089509ad30414042436180520d823a8c019003e23244a8836189ca0b561e3838880c70dac1b3894d101a1a6c354863100c600645ff895080c725344b4836b06ce203434d86a90c620d8429685291ade25242dc84d50c1a08ec38b871d0f4e176c0318d6912a1018e327894d1ade25241b4836b06ce2324031888f11220d041aa894e80c70da41ae836d06ce0b5417b8881113a228445482bb0c6e018c2b686b30d221b4439b80cb05290d861b58367101a14a46b789490b721354306836906ba0db4402880110061ffc40582d50ada1b0413888c9003e08ec38e87a70bb618dc1a083610d221d4439b837303d20a526b7c36906d60b1c61d87990b92256c47f843512d10f261e48d689adb0da41b58109021e0b144a4435783ae0d5a6b5c3891ad200d40c54d6989b632826b3c5c7191535962b6858e86c30d8431b87948b9b17442e646598c6e19626b1c0cd1a1534e610f80c91a7212b26b0c06b1abf1eec11d46578352192c24640cf8d6a195a03bc0cf01a2005a038c19b033201dc03880168643064431b83209a331b0c3b48d189abb1b0c3704d1b843e346a30cc78b0f1a1ed43d486190d1e162a5d1c2fb1745356e17d81470bea0b6a6acc15f08a921460a3814910a12e8e0a38cf694df06640ed47ab94de1eac5d14123824e048c1054d57880e10326aac3c31a6133de35d821b19ed354e1b4819d0415344e0ce833897c72f8c689475384960aa23a4c7490ea5354604c8d4f8a860a12688c34f1a21335e1108cd69a9b067463f4d4b8b92179a6a4c1fd19760ce26a3c6f901d5351601380b69a7f34fc0d182c49a8701041244d3f987634fc1634d41842a1f2269fc5d10919306e34e8c1b05dd34f601480849a77055c1754d3987ea34de3b7878c8f3304741624657895230a432b47458e8a1e6261cc6b5187133ee009813a8edb33ec3b647738e1e1dca69ac031180d34ce61484a89a6300ac1c24d2f8a0a0ea2696c19f041534ae25e84c50bcd34a631983389a4f0ad42b14d2589c608fa620cc4107e9348e13a83389a430acc2b14d1f89b2179a68ec7810f11346e06480ea9a331e1c25640738332066c0394d178332066c00b4d158b8e3202689c2e305911c462b387108ed71e043b54d11833a31d2370c21f095918ee0cb863b0dc1343e34a869d0d05180630086ae9a1b0f4c685c56f07e917362e686ae9a1300cc11f4d078a36341636b871897d72fac2034d038a960a2237ec0c70ada1bf266ec34519b9310662080ea9a03031c0754ceb868a33aa67fc5430505300e2508c0299fb04e409b801699f71dec2214cf984420cf46494c5b98b6163a67bc4ad198205ca67ac031070933ce03280ef0df212b2678c203031533be31d83d308e533b606683f699d7084c6494ce98c961242673c15305dd339625f82c88df7031c37d4ce3805a02e237dc3730df603aa670c15305e1337e270838299bb1adc1b94cdb833e123a344c5090751164e0d4864b091d16362c986890b191bee37d875699b31e3c2564cd78d860dca63dc78f0e71313e2b380ec836f06dc62784a898ef1d643d74c5b8952315e3c787ac98831da437b4c3f8ade0a5261cc4a90cb230a63d8878898331be40764bf58096013410547138db61c4a5d7cbf5199927ee0f787968dfb03ac2c786fd0f5d1f2635a84a88f8f279421a89fa8f8b04a42e982ca8f87002c00981428f8300b461447bf89be315a3dec3af18f51ee600f8c388f6f1aec25447b386be3102384c49f0e111eae1f58bae8f2318fc61f436586ca31da3c2c53b18b51e0e0128c1886eb0d7c1ba475b843a1b8a16dc36305b50a561b2829485230d94148429786ca0a5a1b8c35f06e11c3e3ad870e8eb3) (ReplayFast.packedGroup 6 0x63625e84c90976063454d83e507e613c41f9879b0da6373c1fc8a9889e313246e18a99075e010c6e78dcb0ec618343768c3508d1063611b87170e3e1c6c38c86eb0dea1e9436b84f115ba245448b87750da616dc36e8ad1074e0ea41ff8401087611342258513031a161420b8107041611fc4868497035a02c42a9800309721444034490d88d6190421486af000e0014210447f892a067c24e418d95ba245448b841908fe1abc358818d0aae193c307c495093a12ce0cf8490831b245448b89130b6e12cc29985350a2e1834309818c88ff2b7448a8917122616dc319847f0aae12cc29985170c1a184c308818d8c1e11a455a879702c6061c3a78067041600140c684730851144e56e8915122e038407180e5082e16142d986af0c6611fc2ab84b30a2e1464030851288ff245448b864f0ca6125424e8ac108fe1d160e8820a8a27245448b89130b6e183430986110c1e144c2348ab50972061c29980ab04161e5c368818d022607ba36ec3af0086373c03483f301c2103a278c2370e321b5c38e87a70e3e1bd438b87750da616dc1f383e508d60fcc6e784f100060014214843b07522b4c22f860d0dba12740d680b101c2018420b85850a3d1b76306864f0bb513c611b871708d61dd42db84f10da210a421d82370e3e1bac23081630156019a278c2370e2e1b4c1f98dcf093e1c7c37a86eb000e044c08a83f915a6243c23d83fb09e2019c210816308da1aba278c90d01c60394237c6dd0f0e129a236c4690bfa1182210c0b100ce06b40b1849d0d8a11a216eca9f15c208dc1f2871707e61b4c6e783f915ad0b6e04783eb15de2a7c2db82370e2e1cec16d84b30a762a9c16e8ab1022e0afc368831b00820a2414c8aa485bb2bbc54f82370e321b5c38e87a70e2e1cf457485b705ba350c16782c885bb2bbc4948927154a108416e8dcb0a2e2b5c2c283a7075211342008495082e12741128d2c85bb0b74552442195de193c2ed82dd8c260b7216dc2370e3a1d343d3871f0dea1c5c3ae873b15d216dc492808f097213c427784f309ea2b5c1d383f307b611ac210846f08da1b4401f803d092a125c32781ad05b62ac46e88ac50692176c058821d0d7a27ea16dc2bd0bb6184c308874505b51e7626484bb148228bc52185b71ba61c5c38e871b147a1e9c3d28a39146e13cc25c85370f3928e61d383a90876375c1fc8a389bb3058c2344dd787e61dd43ae85b70a6e12e46eb846b07b6001c2144dd7892a193c2ab850f0bb5375627a8041048d374e264823685bb0b2416e8aba9ba3125424b834f0595373e27983af00860e4a6e6c53918d5350e27a8d429b9713cc1d7851a8e4b041c10546d58e4a1b526e4c2dd0591371e0b1843b0c1a11926e2c43b08bd35663048d589b8712f425d83f9074e1d2e00883e4868f08ec1a3874b0e351cc6011801f13b912c6012831d021e09ec398872d0db21c5c15f84b1047525b623a8c8a8e231c444b6499f89aa16e411d82bd0e761c5a388c8ed133e0764388498d820202f24b6c96d1319370633a8dbb89be17a24b6c8ed0f3225d41b488031b7625b26dfc341107536f631485e49b770c7441c4db9897e08fa6dbc011017536d60d680bc92c7009c4b14db3801e005405c4db1802a003c05d4da389ae368a6d7c04102da019a6c8c4bf1b2136b62d8852e9b5701040354d7f842e1ae437e499b8a1a090402e8272925b003c00a810101711e66496899b05720da41b587991afe10d4484479f80d21e7c28c4da9919a006c4764da789e614626d2c5c7085d264e17b87d880c7018c13189929af3189c2974997811a023c4b68d79132d368e2d1852e9327018c12c899292d30da41b5836d050625a41404d778dd6362a4c9cd771326268c2678934932735dc4c980629b431d043854d9f898215726cec1170da1178e26f85e29b3712ec26085609b3303ec6cbc02903020f340424d958b0a14626c9c5411895364626285649b1f11d42154993932624d26c6c5ab0825362e021806a9b13058c2314d7d8c26211a4c9cd6b1326268c6be84f306d60d9c00f83af008608ec38f87190dd61b5c035851b02c6183440683191305178e2ae84c50bc5361e00580130281361668285169b07010c0b6806a9b03004c12b4d7f86d20dac4d4879512e935f613088cc9af7130412b4c4181c21614209479d89e60ebc02187170e3e1c6436986eb0dae1e7403580690a32085c0648587188135e61b4836d0a9a02941444d77877e018c4a8836d06d612ec12b800b070935d629c84b89ae7002c1c44d71801e0e2a6b7c4c107c9336666c87429a0f133c68382388ebf1d7c36a4d6d8db61c7a6b5c36b06da2ffe284805904ad25a6260801104ad25962a08c4692c7021400880b892bf16c4206495b87f230324aac475188d25461df8382929f013c1d4470589ca2f7a0b8c70502e1253638e87a70bb525261e2894789b60e0a496c36906d604a42e982cc91ff15042ae48e5806a2ffa464c7a50aad20962d882b690070da41b686388de70da41b68cfe80c71bcc47f8063125a08140fb826904ce23240c5894d02da1fca3cac5c9058d1d462718c668def0cfc41c46f380c624b401986f31a4a2592379c6f70de625a41b486a30d360d9c2a88751129e19fc32988ad104a0cfc44f47518dee1c461b4836706a51bde379836b06d21e644a48063125a))) (q (ReplayFast.packedGroup 6 0x1afc62d490f98ae163a486c29904ad1d3e169874f0ee923c62678c2a91bb047416548db893e128c62943618e0a07e4100849f198e0d82461c04909ee0e4a3e3c4a108c11e7625083ad08c11e5e0188c070ead1e1625183bf0202103a3bac4a10ee91df620782b508191dd61df84608eaf1a8434c849f092a125c0ec867e8e9f323c314874d877e327a1dac4a10946013c1da83a48a6b19d429a474589c23342387c1f90402127c24b81b103b51b76250849f09460f8c1f08015098a10ca345c1d7092d1a2624f84a3014a15341f4465b823a17ce2e482ca8be319e424c45ef893e125a29ac49f092914ce24f84a307c60f8400684bd0715144e2738c668a23183464444f18942127c62a44b78942127c25183a3074a130400883e8896b0c8c1a944738b7a19f2237c11d028106be1de81ae887b1a8434c8cd103ae331c270867e885310f415a8428887f075405e4429894610a4207443d89461034214c3bf1349107e35f8ccd071f315c2c84381801612ec1c4411f8942127c2da85b711ea047c21943578942127c1ab43738b8e321a1b0c1db092d0d5e08f842c869323c41d588e6865b138c68442dd893e128c0f7c54107c106c624f867b092906be02783a4831b1ad432d41698c9606a419c416580b21a2208ac6c71861044e18582f08117048c2174089898a0a1a030c5430ac1011e14c8d4e807f16ac2b0402b8a820f92001c031005600dc01a8019001e00340058419099212f427284e10702136c08984350222045401e8a2d14461f1c46f89e311b6237466587170e3e1c6c36985af0dea1e9401f84b7096a16ec20e85bf07d628841f383e508f60fe41fd83f3143a0e5c0018047008a01840d681b1035e12740f7864f05b9018609a80b102c603842108416807f332c38c86d70e3e16bc38b877511b604441f58a2107ce0f941fc846b143a10a4279843f087a10ec25c845f08c214cc29a860d02c604d40d881af0a36145c1c785890da21e5c04481ee807b002c006800f0032044c21a8115007a2a4420c84350992293c25e82370e2e1b4c38f86eb0dba29e425d83a70eba12fc01f84b7083e170452d83f3097a370c53f83db0126295c143832d06561244421403f951608dc38b86d30e3e1bac36e8a79075210ec38d87a50e3a1d342d78775022210a423583e714fe14dc01f8a5b1ba2125424b8a690c9e06b41a48557026a16240b687b2807f04443ba873b0e5a0afc15e831b059e0a1c52b8539097213cc27a8a7914a20ea412b843b051610a43c2846b07ce29fa01ec00b001a003c00c8113086a045401e8b23097a0fac58d83e507e613246e18b1509e60ebc0218dcf0ec61b4c376879b00d214640708360807b002c006800f0032044c21a8115097a132425d803d007e2f441f283f3046e1c5c3698dcf07f22f0201fc08f086a2f640888019001608dc38b871f0eba1dd436885af0dd61bd40218bc1074e0ea421d844b011600fc1f980431782023c4e889d300c202c41ff81ad092e1274235890d096e0f6a01fc03f00dd022e098805f016100f6005800d001e00640898435022a132425d82370e2e1c7c38c86d30dd61b5c01e808b09e60ebc0218dcb1b16371c1ca408b803208dc38f85af0222002c1f589c7138627145e68bbb074e0ea4200843b089a06340458b8f038e1d12045c1ad046e1c6436b871b0f4a1c743a6871f0dea16bc38b8775022204d40b1816502da05a4234860d06e61254327834901160d5c2ab408b8b0a162420b837501c21d5c0588089011607ba1b9c46b033e10a410584b5020e0d8428b418d979a0064005818d092e127419e81b30c8219fc09a86c51bb106364e389c5179a2eec5c783a707520ffc24b849d089619cc32086ae807b006426482370e361e9438f86eb0b5e1c5c3ba86d3022210d425e800d07ce0f941f98dcf007a063401fc0af026900f625e800d07ca0f9c08884350032063409a8067035a06cc0d881af008200fc01e8063093e11ac2648dc307f626d45de8b8b0e1e07bc23d877d093a193c33986af0bda110c21484b70b7e0b762ab85890b0e1e5a0c6c49f02c605b46e183fb136e2ef45ba847b08d211b40c64115897a132425d8bdb16422a3c08a8a2a831b18b435741158016332c38b87750e7a044400c800d022a2ccc02086d1011a023c59f8bcf07ce11ac0c6828b048e12d427b8429177e10ec1d4418d801a0a1208ac00b19961c743a3871f0b5e1c5c3ba81110032045412b82cf04be2de40b682ff026a0c0c10986bd036606bc1b987550eae1ed43a786170d1617cc2f785f1085212e429b8472822b0a2c14c8c61167d044e25e818d15d62bb454e89f3147e332c57387170e3e1bac37a83eb15be0f9c1f2847b08d628fc57383eb15be1dd42db89211246370c1fd82dd15aa010c210816300ce038c0728115022602ac3684113923e044c2374115822a022c368442188d211b436586ae85bb248449184171b860fec0708ad50086019c0b1846108da10ec3578429000e10820c6c18d13ea27944fb89d50b6e27c466587170e321b5c16e83eb09e227ba16ec4bd07d627bc1f383e508fa0b72278c4c91b8627b4279855309710b7646288c30992370c1fe89ed09e6145c306861308d2279c16dc18702f6082a0c6c4bf097a132425d879d05b60b740c68aa115c60f9411b83f30e2e1b4c6e783f915b1) (q (ReplayFast.packedGroup 6 0x2386298853708462562468c8790a1a17bc66388cb8942128c4da4879835e1e8c00f84a1094621e4439843512d6232c1d58953076613944e248cb932a27544d848799196128424f8c5506e610b4643887912d6003c00984c3133e3174167899512ae307412b8c0706920a2c14c89b318c225c2465c111021e232c43985d310f121de00f8238835f06bc43b48cb8942127c0848111086621ca45fc6770abd14ee29d8c0b12e122f6682823a90f312842518878917704b43a7476f89e613d427689b7116e255c12f876e916f128425183b3074521e64bc83ab129521ce25084a312ba0eac4d7476f8ede21cc2508461077e26da43bc26112ad21ce35386990a1a323c0418c9f0c620b4c4db487183a602f23d1c4a1094623441d588ca8edf13d4279850d025a01141a48785136d1cfe31884628693128425183488ddf00b40a046dd81320a12350c6290ee516fe376876285bb17bc02285bf05b91a461db845e8d17007c0208d608b7f128c2d585be8bdf242c022878511c1108e24f84a301360fa208fc11f0a26099c21145bf8202104a211c4290b76047c21186990d4e18c449589050c26127c2518c53122e1d442df81d9092d16fe494892b0d421a6424f84a3120e19fc32988bb07a622f22ddc423023e161e0ea85ee823f01144708267040e1a9c475825905e2239c08f835711ea128424f8bf111d20b4444a841b1125047e475842904b2239c27a858711f2132c47d8613023e248c1d688ef0a3614cc3cd88f30a6e12e22c4c21f175d161e3a288ee88e7132c6ba44238d421a64211891d08e6247421180450b12099c47b82070d4e096417880330d3207e46378d09097e16ec01985868b770dfc4e788f7139a194c4c881d306b5162648e803308521a643538c6f04ce18c44e789890c2609644c482070d4e0bc44b088b705a225fc08e8ce51a11161e350820103a60d6c1ac82b119c6304c00a842585920cea211c045065a1d4447042dd998e23ba0d8c5ab0ac501160d882dd008a06c4299890a808b10a402281b10a66108c1ab84cb0d12127c251896f136e267404685390d161bbc3d1891f092a125c467864f035a006c2ab8c410161108e29989a0808b06c449480451286127c25183e106c312f46844045836210a41b08425008a24a42c3842306ae272a2c3c4a1094613d427989ee8847127c25184cf0b0e108c29883e08b0f008c25bc4cf184504ee00a813a88471cb425c8c6b0b8216dc18d89810cb6274a022c425036210a439f86dd008a0eb425b890b13a22442022c4a309420f4445f89b91236108c48083ab122202340118539099e08dc38b87190e5a1b4c25c86d704f216fc2dd85190b0e162434887370ede0a546b180450725108e29c808d0046133c250849f094608dc38b87190e5a12e436b82790b7e16ec28c828d051e1624348876f1a1621cc21188708f7301043dc46dd8dba06c239fc425036210a424f84a30dba0f8425e8cd10046133c4db899d18461a2e29c872d097237342e085b7063625dc32d89aa884b06c434489030d12127c25183e1097a33444b743d7856e097c154436185ba06c649281b107ae262c21283eb06c117c60d6849686c31cfc4c5893b0d1617c41b089988d1710a424f89c710ee1a2c4c7487786ae26ec2db84cb0ca6334c38e87a70bb618344c34425836227044f281b107ae2704019873f13160d5c4cc808f0a6e26746378429136e132c34c84a10d4e127c4d585b704ce2614318861310ee21e421282590e2a00240208952938300cc600473f8046006c39f89371aaa231a39fc73f13c9262e4c5801b004623641348942931727b446c89c1085227c404782070d4e279c39e89f3128600cc133825913160bc44b38d430da20b4408489811b720b224f9c9f1011e133c368823702121c7c37586f513ee00d44d349e78e2e27cc4f8803304ce09644c5896713f6042408e86db13021ca44f349fb8dde1b944fbc9f10946050c0a081ad02c602c403589f581c20eb420749ed885227b438b826913e708e44a149ed8e7a1cec4f98429040e1a9c136826113160bc44b389ed17e213d412482d1130127ce1ab89cb040e1a9c002826d13160984178896713da2fc44c085c105a20af24f8c4a10946010c02089ef93660eac4b345f183ae127c2f849ed931610a434c86a713a618c46be49e785a2350a4f2c269119d0f5e49281b107ae0cb43a2893691e3150c14343d786ae008c21484cf07ae1d144cc899d136e25dc04781170b8223c438b873b0da212e415f82bd0a6214ec18d896f192e254c1688041130a09b446749a5820a103a497c92f075624e21ebc745134a27943a283d693cb17246e043d7885226642678023046e1c5c278849f094626ac4ce89b70b6e12e442183d7107d278e11086c306ea310c66749d5893e0d8433c849493a30ebc6aa88c48363245c0d88924938b35cc1d249c389d200dc5fc41b183f2080405485ef03b606c41f58928924b249448e49b98942128c27a84f312020eac488438187020e92491c69909421a9c64f892308c1261e30989870ee7060c64443f58ee60fd20d7c4a1094606ba4dbc4a1094613d427989b592a60eac4ca49a5865a24da4b5c4a1094625ac1d589b8924f041420a42d589d20b52492ccc91341248e0c18630924325841d589b0923f12840c083cd08c124562a1855e9227) (ReplayFast.packedGroup 6 0x163e360858e960f1da46b144038806037a577c1fb0406029c5f94aed8a8a0fec1f04ae7843e2b9a067c5d9019d2b9e05781b695c71f146ac47b18092092232ac7b10ca929e635686ab14f232f412b40e781ce12a2570c12908612b7642387e905fa1f3a3f2c7e9108e0be43f24a999532115256cc15314f12b5e013808495ab1fac1a287d295a70e8402d439d873a016a4fbc69f0d4a27da568c5e70cf92ac62aa8c3881a3034402d4a7980aa29e23f7c221042a086c3f74aa78a020e8a550c4bb15412a96008800b04a2056c02d4aa1897a160a53cc6ad0d3e1aac34b8a78953f15141f24a9d812e02541054a9b8016003406f4a9980a60e9a548c547050929fe050820a94f3321412b4a69805e304a4b7c50112dd0e361c684ad1a6e33b252dc169092d295e063882e94ab130c262858287a720fc1e988428def1bdc4094917866a245c19b4741834a0a12385c7410e15294e1db845494a3151c36e4a4f8a7a1582521c01f186e21da382c57d0e0905be660816e9483093402d4a3d805a04f251cc85b05ee213205fc1c5017d28de4e887f2945f171c2f34a2d8016095a515c19f0861288e35a84a49443067c0ee4a1d81be082a4fdc34f0cfd1dae2178490832f065c3b588fa93ef12440fd845493cf04c440e43f78436051c4f3414d819a05341c685f707ed1c260af870893e720ec17e87f293e304c40dc49ef8926336a4f6c0af102d279e66184a693cb057c179418d9a6606324ecc14d0881274e098882293a304c440941b5836a12a2184c3090c6116fe02182310b7e01a23b6c34d05950fde3b683f6939b106c22049cb844a21ca45dc015033622ea4e3c1fb05e50b660a382d88913123c24481a3085d162e28a82210b15270e35d821b1385271635f84a4938733646ad49c1875e2c1a4ddcd5f00cd26e635686ab0d4a0bcc4dbc32b0415162e35f858b095926d617b883693672da452e49af8352068421849ad803e21dc1d78043186d269e0af82f0933f276452983af14a92666009808493231a7c34b8987869e1a0a464c8c90e35039e37c80e683cf04944c341bb824610c20dcc1b903ce06ea3a0c74105b1263e3188466931706a419d472389ea375439185189313015c22683a8930f0c9416549798d7625c610d84ac92df0ffc02c83a692570034495496b803a27e24b3c555109125860ec80bc92bb0ebc5cf4371999e310c1b8495984960bc24abc24b0225254e31484688b171e343d4858a92972c241f58a46925f026405d492b80220212494c1210591249e19c8d13034a02fa492c22503b5247e1fd8c4a9237043c1e3491781420a12095c1990255022e1b9808a9223085c67948ab8a8a22aa483c2191a31240e02a8be28df7087437d48d189f2234229dc21f0a752406012823a822b0da408a48fb819a34320cbc19719dd23e610e8d008687087c649411382a6044a190c343064123d61098cdc86e31b0c1b845bb825a16ea3bfc49f0efd23ce1aa835b033a0cea13cc08d0a7209e2474c47507cd239e01981d70285238639581428beb13e427d86ae85b317d416c40ff802a003c07f81cf0171237e0cf848c91b7015c1d248d583f607cc0ee48d18a7a135c26348cb8a020e9a45fc053041522ee0a081dc90f3173416548738946034c10547a38a1231323cbc8210eaf04c4402473f8a9a029424983e68e0b15e4263453b818e351c6664535814611f41f3451781320a1a288c6970d3e19f225bc22706fd10762388d1d094d0f1e2dc82bc872b128c080841485bb143425b8395134e096c16e4395878e12dc49b81af04b6133c1b9899d0a1a01142f788ef11b6247c4cc88cf003e08e402183af0a6e1dbc38b86d3097210741ca44b7917613942868cd10bdd0f1e12c83c68847137c2a188be878f254c2868423023e17bc02288e7078e254c3cb8960878f1a841e3442392a604b43a7869909421a9c2868775077e117c18b863084bb1c143cb425b84ba096c01284cf084606bc2508511119e0ebc11d89a10e3e12dc37586291b12362a288c25b004a133c11d85170c1a144228bc7190dae133c3b784a30a36145c1d68585124d144625083d988c60996041845e84bb096c0128423035e1dbc250849f0946254c4d58435133a10b46438109002a16d426283e913320974467826513561a64353850d0c6235f44c2425d899e010c11d87170da61b4425c83d91b9d096e211850d0a2224dc12e825b12a50976096895304ba0d22288c51108460dcc4ce4511884606bc21a893712a626ac4d0825d04b612de25b84cb0a6a269a25bc8cf003a04b46478985191205b430687bc884706bc21184e9097e321c27284b709c21d5c6aa851088470a440d784a1093e0d5c5ef84230a2304b428888d5086a1d3c46f4511825a275c288893f086a1d3c4a24511875e133c2888d5f1b151446267876f02c608ec38c86d70a22146a25bc9cf086a2722211cd7108590eae00e8d8286af00dc60043498d3212843538c8f0e7d06be1ab8957035e09641a44357835e0d244e188ca86931284251892e835f143443c85ef035e0d5c43941af8a1a21e40228349035e1e8c00f84cf0ede23444b585b70756255c21184b91845108e29884230a7626b21d5c8790a1a17bc25084a3075612dc3a288ca896f23444b585b70a1a21e40228349035e1e8c00f84cf0ede259c47084b9096d)))) (q (q (ReplayFast.packedGroup 6 0x2f4449ac3f9164513ee2a8869d09f619fc26c8dac924300f45a5849703ae12542a886c512421a7430d867e924300f41f58b47169625dc1218aed092a1b143d986ae923b31544b648f7807a098c5a648ed88f62f4242ac47d0382125a01ec3bf17b200f41df8855128e2aba42ac3bf07d6215401e83bf076a23b45ec8a93135a1ce40708dcf07e6103a476c03d07d60efc47688d717b22aaa476cbd91559235e6e183f90712002c0068d6f074d00f601e800f180900f647b88d707d6247446b812d07d615440548949007a254425e8357077e324c1c2800d00060f945ae83f311d900f602e835716b20efc1c18cdd007a0e1248ec357085e111448e8921119a25245ad492192922d8248ec42f08762474466892115f1247657a891d16a524865ab891d8e7208c2484cd770e3d23de25f895091db2bdc5aa87391b9d235e1f583bf10a9233623a843090ab0e0c6988385097a2814500800d000623a450147b58bfe1ed237ec1471b420b62108c211015e1bf23fdc2f70b1d1e663668ce88f0b2b8c612474f897a13142f44729813630ca2e0c5410b821582036c36903ee07fc1b3835300da0d52393c10908611806250860083d3057c304824b05e503be3958141028605dc65f40e981d207a407746d9876e101a36ac64318c514c625d84c30bd1136e140809d14fd107e2b6841e89732ccc55942bd95c2356208bc11705790f262a083e6878f148c29384c68313008c11d818901610aee26084bd0a5d092668b81da848f1b541234243849224d41e38711132e008c121879912e9090e031836b079220dc15d824304650f261b68826878f0da441c42498972018c13589a309ea1e644ba826713060b4413488cd0082092439386d90792144c1e389a88973018c13589a309ea1e644ba826713060b4413488cd0082092439488ed1b52265c36d83c980c609ac4d1879912ea099c4c182d10d360dac354810f121216f44d486310c2621521e0c2f70ff500a6395802911c205040e08c1e829b15bc0a642918522268216ac08d0da10a461488941006e0b5421483c118550ed601b8c2a85ab0a444a08037076a0b5446b43b580ba0a444a0850d0b761a6425086a7077e1d3c1338c8f131d0a46148878513410a4625c88d7093e128c4d083b5137a0f8425e8290876b12e446b89a1076a133c1e443b591ee023c25c88d713420ed44d88023046e1c7c26d897f0db6012412d83c9879210a226dc3c9008912e647b8d15139e13544e484db137a268401182370e2e127c25183e107c614c425e800d071212e41e0876f0851136e68a89cf09aa23dc04789210046128c11b87170e3e268436886eb12fe247402284db1a3203846854d1980d20eb41c349218942128c0208043124134564d08d0d998e1d3a685c5b107821052682c4d70b4a157a4bfc111021e25fa4e4c5b90b6e25fe4bf84f11391063635a818c8f03133c43b8d051b951de63c0877899e70db42bf86ae836f08540db41a789fa0e8a0d1c1a7034533be1d98cdc8abb137c2ae4ced9986131c1ee848e99d30c54115837e99cb13942634cdd89ca0e0a0d1c1a3002d336e101845499b307f42484cd1835233a2661c6450c8e131a09dc00d0275330615a80bc816f00bc05b4cbd8b321aba2e0c09b0b8102160148181010932ce01680ba994b026c05d4ca191d211d400a84308b830ad405d41958e5a024413d81950da10af62e082bc992f006c0344c938762370a63bc71710ed1ce63b1872110ed1c2e32984d10aad0336066873882170434085810f0e1531ae2ee85df0e0931861b585ff0d5d317602c8c5c97c317f43184b3997c2095a4fecb3916760ebc4fe49c193f227045874c5d8a120e9a62dc5cd058d315e45785d98bb2211a62ac5cf0b961aba629c5c50b861aba621c4e70bd13106321833a987f033461f4c398bf617e42634c378d9632d42fc85dd0c611ed61878ce08d1f0abc20b461787be101a2c8c6b90dc21e2c3c687b50f52185c347859080df0894492806d8cf60772000c06f000201b261ac3a3154e141628286ae986317d42974ad1897a13145684c2b89d20e22611c77f0c82345433e4c1d8b022a9a60ac139026e0db4658820b033633f2568c63f15a1304e63882a8979f097c5e74a4180ea2902029c05307491ce62b78d630e720a52605c1530315301e012823b1803305409a4bf984e209bc0c54bf189b214bc2618d1e97c712ec6cf4bdb907236fc4244bd9806a0e125e8c54907c12f3e130818a8f67149c2918c4c8ee31af43d945258a4a148462647398ee21ce25e6c2dd085108ce6b68232978304440878b4889f313e46bc4bbf88fe249424e4bbd87f630325ddc01d1b5d240e090890285b30bec16c49ef8c8227ba4d3c609134d247e2a2891e975f0d3c6a6438f871e12aa465c3ff119505be10d816e971f13846504a6d886a29b2487c6bf121e27122c7c58f06e92e2e5508a4e8b1f31dc2c74b79996600aa5b5c4e1149d1c4e024871296d32fcc6524b3f899e134c5d94b3396e610d45b54a1393d6286c21a8a1296172c2c54b843516252c8e234845f02aa1152570c5d315c12c8601289ea9637134c11d433f867e216a1c7c6bf071d2c561e582728d8334dc6b1433f902e0cfc42b46ab8316055422f442d824610b20ddc6ad0d5606ea1bac6c106e92c264e28c570b191d06651874118fd) (q (ReplayFast.packedGroup 6 0x14042824a0184c60aa2238c47108351cbe0ff872e884f1adc213406d8ea201b227cc0d914810c1e26c84f880930c1c02448d7899e24022e3c3b111ad022e2e3808a8a07140c53c439d81b60e724ffcb4f001229624f6c2fd13c527961158c7c8ef331041a943758442244a10ec21d06e911c63bc847093a715ec154459d8a4a16724c7c98f1ab9273e222816493930cdc19986dd8a961b724dec61d0c4a1aba3e0cd9901f63084026804b0f8126de27a84cf0a3526c63c1802518011c4e2fd850a89ef13dc38940e7842a02bc07349ad8922122c320849c9353282c1d78b8293470ebc5b3441b8bee106a3b2c6cb0ec926865f08460852b15b414a49978d3e1a024c7c6f90eb5260e19e8cd6852b090414a497f8bfe0bc24bac34b096d25ce296846092db1a743404427884e30a4667495b976e2e9c1f58a72819f18dc11080ce929708641ba49418d4a115220dc41b13b11d261f984128cab08fc1394443875e110a1c6c56f071906d632a87888327064c0da43218e920c82397c2010d5d0c762ff82ec857f0c7415f872f0e0124d60ce83329243044460342ff86c60d7c17f491d893a1eaa3d8c4f70f61236e31887b78d3a19fa075c21f01d51d9629486308ec7087c6a384a88ec315b448747438ada244a39cc46108da1152399c22706a231f2392c56b1225162605785888e4707ec0f981de8e2b189c68f46fd975a28541d78b9a8d0f037434346df8be61f1409281448db71554489468f8446354a32cc94b162119261118a20819f0d0406745bf89be1582240c6af09021bc22a9c66f0cc61aba24dc49b0f5513ee2008a9a836b08540da4427868219621fac53d0a7e1aba1d5ca9d14390e5e17189b685b3274c405428f912e202c17b88a8851b2cfc58884cb161d06562ee85df098d05c614282810a960cda086c38500060e0a055c21f0f6d01a630489e4809308ac605403d8c920cea004c03d00d200243908ccb15e600cc55486ed051a27fc02483ad076e2d141d5839680d300f414689ff0036043402483ad048625dc5a583eb168e1d8c3d083cb076e2d345a284cb09e6010c6e78da707e616142a98c0d08262cd407080f50e2a023403482790dca05c45a44009807a01240ca803d0e42332c57986ed051a27fc00d8049075a010c6c5806902c6099c0558b4100120eac084814115510a361e6804884f3048c23a842d119a1124262873282e3010c36986d1084e08c20a5c3fb0181051e23e81aa821b012401e810d079a27fa086c03d07d62d1c083814b08260fe45a2804307e6006c1068049075a25cc13c84f711861d8c36986df0dda1e6c1e58b4d0996350c0358c970a36051c05580e305f60b6437e80090e8604340b84279807a0fac5a381070296104c1fc8b45007a2c941318259169a09e4579414b809200f40a58195876e2d120a5c03d07d62d1c0248409181a2cd429c808d0b622d342658585003608341d6897309e6010c27d87230a320a34147879b0da61b440ca82311b9e052c1fa44fb807a16c45a68b2504f20964579447393da1f7213cc73918ee373c396827882070fe446d4049807a0fac5a384fb0b7e012404f80a300220034121897708e627fc081820b02f235a2081c103030a24aa2dfc4f509e62c942f88b4488e7006c01e83eb168e012400884fb099611cc230845f02c618343de8b4507f20e92239c03d09f6132c00d843b0b7e00f41f58b470092027c051824312ee0fe42268725081d012627d84cb007a090c4bb8b4b07d62d1c47b86db164a13d402489ff00360104239843b0d1e16fe5a283af046216fc36980e10f36365420b468f91ee0fe42258a9f081a16cc3574473848625dc23983af168a0fe461a85b3081911ce230845f02c6183463c439784ce2d02024c105081e00f41f58b47169613ec36d8b250d1e2cd404684f507e60fe45a28049072e11ca393c61d08bd0e5e23a88e9098a322c5548021072e1d8c3938008872f0e5c21d842a88e700f436d8b2507d62d1c1fc8b4500920fcc27d868f166a023427a8b4904d22bcc0118ccb0e2e1b4c3688473084e0e5a347cc0d12b60fcc5a2854d05161d844ff81050d1d1d866e787651ba91b6e01e83eb168e17c45a2824109f609641308af313fe332c36d871e8e6714d410546db8ec213cc265803d16960fac5a3801b0086373c11883f3019a30341f18b3508ea02343998b49084e1b6a13cc3eb007a2d1c1f980cd181a09e459a44fb807a2d3427d8263164923de2a4847b07cd17c61fc8c5c89f700f45a683eb168e13ec59a85b10a9a0ab420b454d814a153414244fb807a2d342d8803d16962d3427d8aa9004223dc5a2808d07d62d1c2f880490da21b9413889ff04de105c5a080e1177517c65e0847504e217c420b46f198aa10c22f8c9ff004203842f880b10de21b9c5dd826f168123de01e8b4d07d62d1c1fc895e89f700f45a688f709f516b604f83fd07c5166e25e8dac89f700f4121897716960fac5a384fb08f6166c607803d16960fac5a38b2509f611d423d824312ee16b44af83f307f22d1427b80491b8a0e5c3b187210b6230c426e8ccb15e5166e2cd83fb081916b634a85ad126a103227dc03d16960fac5a3892109f61a542d6840d07f224745a4896d098612fc297491d88322c8a27dc921007a0fac5a38b4b092e075c24a8aed048625dc48e84fb0d5e) (ReplayFast.packedGroup 6 0xf3a3cec40708251e461e784c68eeb010427a879e8ee705e40c2818e8edf10a405d474d84ba095a103c6cb0c86156c61c81a7040e15cc61b472b9a2e063a387c11d002d03f607e80f3031d04c63e781310fa51bfe626867c8de320dc41d82f9108d15be2b78d388dd7229440382f711251ba616e82c8890b1214397448f9986123a350c1a5002d114e0d281a1002d05f62298d2e82eb00b40ba817d08521a8405c81bd05a51b9e05183e68d831b046a046af83ea33c2353c36b02a6063a323c22505ad0f761ee864719b2101a350c429005a33f405c469999620aa2347c2990a991a2602a8051031d01ae5628a0f171201ac373871911ae2c141ab8b8480d7010c1d7806a8c5f13345fb406b82da007403546238656063a30ac015028117d61c085ef837a063a2edc643069a1a022e6c0a1031d0c262ff83088b8b21ac2aa886e891b0f941f18549091916ee26f8dbb0e9e170c2e285b70abd011602288be8a03011428045b7808a29e22d0c0450f811676022859c8b0f01144de4553808a316a1d5c04507550fd602283f4890301142404533808a1bc228dc0450d1d13de0228552872f01141cb40ef808a03ba278c045181d0b6e02282da89b7011426d4279808a09e2251c04519e500a60228028885b011421644a1808a21e224fc045186110f60228c148853011454e4421808a31521e7c04518a50f160228c348777011459c4395808a31821c0c04511c10dce02285f4822b011408a4349808a108216ec0450b990b5e0228d528247011409142d3808a2fd2148c0450f2109760228c8484b7011462f420b808a188a103c0450b4107e60228c10835f011439541a7808a1aba0c7c045041506261888732823f06cc0c44045808a0f3402284a3134901160d388cf008a069c0c782f50522128412e845f191223041e28aab191d0116022811f0c1a06bc3138429179a133c4db87a10e4208d20d7c1af034e063c17a86990d4e18c41e288ce835f128423081a7031e0bd464781af11ca233a0d7c1a7031e0bd434c86a70c620b4c4674045834e063c17a84a1075a06bc3ce845f191e189c096804505ba23020d7c3ad094606bc4af8922835f0eb40c782f5040e12840fc818b08c1069e0d383ad035e063c08f801f05ea1a6425086a708be1184306863102c6323c47289ab09aa08ec38e87a70e8e0c0c167811f09aa063c17a8c8f0522127c24a84970c9e04dc2ed85b5059225f20d3c1af031e0bd4148849f092a125c0d38949087a0d220d3c49f0522125432781af031e047c00f84a1135625dc26a823b0e3e1c7437587a70bb6183430984630852058c0d38d8b132908060028c06835f06bc686812d072a2b8c02288ee835f063c17a8291040e07e40c5879d13aa047c0c782f512160f3c0b682d6823f047c0c782f5040e07e40d7812d03161dd449b41af823e23f40d7842911ca24da0d7c11f0a1a04b4022839511c5063e08f8201126e1d3408f8201031e24dc45b8429070224e40d788e3118e011409683bb1286132c34485331276023c00d860d0c522514278825b09ee04bc3de420186e6007c0c782010b0e10a42f7876f0d42060c644851b1245161e31788b70ee6242a100c1af025a0a440fc8201093e125424b81db06e30cf41a8837110750dce0d788c106e604b4467853311a60eec1f588d887771c3c1484373835e23040c788c5008a060c1b941af835e0b76148825d119d06be08f82dd08521dbc148825d094206bc1ca83bb126e1184231851b875a183468343958b0e0a420d7c429035e063c08f84a302c6060c1dd893710ee1c7c375806b13ea019a16ec3cb05b90dce3178c8885ff1c6436b8da685bb16c41ca418f83f2081c0c7812d03161f1c1df898485af10a45e687bb10ed063e482893f05220114475825d1309047e5578267040e12840fc818b023e25cc644411f823e099c1a4411f823e09ac214411f84ce24cc0fc820704ce14342dd818b0f3a2bdc1b9811f06ae267208fc2dd0a1a047c0b681af003a01ac372873d1a860b4437486ff04820a4424f8111026a063c0d684cb093219d42db8980831f04440b682dd035e00743b7806b0dca1ba4376873d0da21bfc3a387a11a863754065813505fe146c16b818f0c2a305a57bc357119d2bd626185e6916f128431783c508bd0e0625084a3116e0ecc1c047bb8f76007c6d5493f91ca2612499c357130924c60058cfa8b6f139c353820705e21724164800f047d0eee485801d119d069e25084a30776069a278c5b70b7213c449f46898a6e14e449d8689126113c6278893295e70edc28542d385a6139410384a103f20e2422f8461006a18a40c543cf840e07e43138c89193e0f3c0c5497d8b6a16dc2dc8c8712f92b8e31383cb193d2abe68484dd0b752ab61598354955704b40224aa9898a12fc2b04a9b89c225420d7c041008606ba549c00b1b6d25de2db85b9133a13c44bb4a7f870a0e0c00584bb074d27662fb89d894f316a465e4a598352192c0b483370a9a30ec66846b38d6615546b2406980d20c62520c3cd04e52886159835a943b13642f448bf80ae22fa505cd1703b925964b283e70a921a0a502c2231922076a501c0db002d228605980b517e513fe27f84fd00b6005a28fc6410cfd053644088a1114622440a688a48a3b1e1462e89a68a0b1a9434b8630895f147c257851c8a03))) (q (ReplayFast.packedGroup 6 0xf442048b6f067a0d6c33c8b7316fa1844653856e89370acc600849a90c3217441588fb10c12f460f185bd0d09205640a80af0fb5126e1598d410b6610244e489b3055e126c5e88d4d1892278c60f4d4d9366126c5e88d4797b62d8a5e8cd1302d22f4224dc9b307a22d8c15a849b0d82206c4f186bb0adf21743ed856f10551b0663a81691799126e4d983d10d810ce60b4849b067128362de86850b7a28326a0c409139230341598d3b980226ca69cc9a708c51b064f1881510ba219c360882a93930acc4e48d39056a25845b649c98566272469ccd3908c5333e3c68cce94af03ac68d8a569a73269c40649c988c614ac139802f05660abc15a89a70b66167c05e8db101762d8c12189c9189214cc28981410971272604b8bdb06d21ba44e44d33845e34ca3e5c21f042a1f2a69bc54d16a934ce21480b69a5f10842154d2d87fa037a68ec00b07512326009849713ea26b211bc8c9046d346633a85628357004c0d5445188a224ea68ac10112c1343609082c897c719844dbc9b7034d26f63628be289fb13f44de427f84fe0aa2609c5810d0e03746094c0f981e063a685c061149e0aa267dc58119f5283e1d48011141d33ee06e82a8941f0ad450783a899e7069c280860a835700440d5868899e3040420b454b8a8e152c105413b947a04ec08d811901fa338a674c4df1552179a548c29d15211b8e2b386e299b3049419c4cbf82420b2a366c6cd096d32f64f188628bc324142f04c9f98da0aa264bc4971605324e47882a885d307ec1744c8f83a2071c0c74c89839a070c0c74c8786d6048469d40f18d4a03c260bc2cb14aa12821dec159077a1152090c121182d3216611856298f30ef46ac4c77835e0502567c6a90d3618c2564ca35159e0fac56443e18a8a0f82631c9af1ab1233647484c51199303e2428c0e98c32fbc2e48b4f824a04845a782c698bf15141f34c5b8d8a18c224cc19509312e6e3648b9a920b29541e745458a8a241262ac74f0ab9314e2ef825a98a30dac2ff83f498831b144674b899712216a61ac6c50d0126561b589949863124c0f140238046009451a4c2b8a16096a144c19d051130a64f187f49847137c3348b8f87ea1582174c1f303b5015602a82e88b430f342d0436384320d8a21ec22308792aae1028aaa9403160450043dd8af20f722edc6c90bb501b6196806c89f3054427c43c387862e3a3fdc475097a0f9c00a84bf08610976120825c8c331ae430c43638ada1fea085c36302150dd62b58374872f0dac1cb4c218926308a45cc6bb0d6a22e20adc15b05dd26be2e989af0f89307e440889d114e065c4514c17824a063a212c015034a109260ac6cb0c6130463428a0d8a3e125a3c0c78114192ec640283f711212ea664e8af8970f1494599428981420a22581cbb117522b2a3c0cb9516061e045c34c0f824614ca0dac6b5036a12a2426c86d10b60be44264c0193e6211a300c601034d2eee4248bbb10752fde363868297eb278c42d4bcd81460f8a323c35b0c8e0d525e0c47709292eee1a28812974f190c5994b9b8c82069a43dc69f0d051af635e86b710f52e264378345102d2dfe653883a8ef31de41ad4b7d994e21925b2cca710b50976031825c96c3278c41d4b5d8a0226f24c0cc511301226644c89fc8b5311ec24a41a38346122a053c1fb014e056a19ac55b0ab216a42d28c39119e19742db41a18672068437483348c97192c3b5402b802a00aa5adc5bb119d2d5e6c2823896ab0b244794b539a6a1c42302c6050a152d3e1b4818e9697065433f49bb803e26ea5a4c1a9092d2d1e3048462968b152c0d3449b97a2126a59fcb3f14c52d064358be107892cfe1f58b7e9673125c28f849c8c470dac0af862318492cd602d8d1696671b1c33f4b258ab2156c626899495f3153c2634af783ee08140c54aaf81420a1a4f3c4d70ac1242e4f387fe893f1364330849e89bb026c20340f789ba3422078c69d155d01c607880f7004e01c4059890a91d723ac26d4ae38ee624aa563ccb70c6217fc12b4aaf8a9e248a555c1210dd1262e325898a953b057c0c74a79892a1eaa477c01111dd29ae0e184290756283e00580ba93eb108421749eb85020a0c00684bd047d0c26366830893ab05946ab49bd808a0ea24dbc3cf0bce12ec30549ab844a07724d4c25d077526966c082c89273199c49c499d891210aa4cac923034d261634e832705dd26060e387aa92fb1b141ca497794d629c41d789dc8c03180430284c68f9f1fa44c987ce92e72684234495f805e24ba3e8c21b0fa125760ca8504928b11843628be0928729cc3098a70927f108449dc123085d24e633981a6926f074411743a78a020e9a499cacd13d60ebc56349238c0e180c263490b97e6063a482c549034d05be0b7897091fb190c31048ef802a0582194c329014223c2475c329031d238e22781608c5b199433881a68c43188431681a682fb015c0be48e1813a037a46cc22303b5234e5d9895d143118f631e856480d701ac5b248cf987218c2463c17702fe063a462c9a916f9230663a82cb05d5157e3d3855e817f025c05f406b80d62e5a45fc445116f26b424b48938d8a19fa43cc1fd03ea077a435c69d0d2618c2403c1cf038a063a174c44f0a0e0ba40b087d388ba182a3e3c115187a12523e0c031125d1eee1118c028f4f30e412d479f8cd2) (q (ReplayFast.packedGroup 6 0xce41d287b5055e09cc1b486cb056a02f42cf8a2310d61af40d04883959e0fe45a047bd97122d923a5c6cb0c6217ec5678b4107520fe4464452992ee234c499849b0042134421a8a1319521ef45cc449b94362e841d78bb48923330c24843a783ae32521d2c52906730ce424d85b111050ce619c83a5003a16c424d8137074e09cc2de874b11ce30bc0df86a30c82231c4d1c5ad0f551d2e24d85b1003a0e9436389a304e616f433f869d19c21d2a4d1c339093628342d88339074a126c1d389a317a209ca4d1c339074a1b1c624801d0b62126c1d381c104e616f433f86a3118e16b44d943a783aa074c1d3868489370e9419c801d044632443578af71816300c24d8a0503ba289c249842d0e9612e224dc9a3003a0ce4641814f15ee088c64886af1806126c6338513097e2d121d2c3a5075a117c50389a70e9528360eb8b6c9347007419c822318161d2a322c2230d550e962d5883d067200744d18139026e19141118459081228341598a35037e0d541b483a519c2054c34a86a511e61eaa1d2c3690b6209cc11f85b30b3e12ec25f89f50c160e943d54a3584462fb40f08be51a2e0edc02d4a0d9346281c19c801d044604e415a81bd01760254353874a940f19145b649a3803a0ce464182230c8a32440a78af70d5e300c2f285b30b3e27d45814883865a09ca322c2b30b62007413988830c8a342425e84bf02ee0ce40e081d7003a04dc11184950de2326c3538c1b1a920b2a322c59f0b66191415782b3003a0ce41118c910d5e2bdc6418a051816300c0a78355155627d42198494926f28d45368a729107007419c82230b66167c44181d7038e1abc57b8c831806053c4fa85e50971220e00e85b10c8a0abc13982b30672088c50281c11a122d8c25e849513460a0c65c86a714b11916159801d0672088c0ea8c0b0c8a1aac05482af056a10243f2821f094e1e342b38d1b1a02220a416c4c30ed5191600e833903aa320c2d88273005e2fcc04d814f15ee088c0e286af180616cc2cf849513ea12cc32285e51689206e09b81390382206665888c68acb07f41048b5c81c7038c4bb43398aca269c22f85ab067120465488c6886730ce43b4c33d05662dfa2b2c2b30de2159219cc5b104e60ce436387691a1e1a1434184e70d3e2bcc62647698b6209cc19c8409003a1b1c506849719222bdc28f84e7047e179c006800f079e2a7c49b456599820ad41598a5d13c6205219cc5ab06710f861f0856486730ce466085b1056a0acc3b48815194e281c3eec0af10251da61d68977081e1bee1fc891c8d7b153448e4339856a0acc157833908e62e2441687dd10b61af437d433986b616c41398cc1003a0ad424e87ab08120edc1e8854d14f20ce45c08a07103602ac3c3878d0ed2159c52b80af1032358c4084a7983f607f4648811b0146016c0198016940f2b543ed49a382d22f6a4c5c6f9015524de22c849d092e1b1c28f86411b4a1242479c18f13ea027c246415782ae0782477c09d118d217e626867e90a3248c670474b85661bc2295c09d0b9912066d98bdc885305dc2148ce28867262c2a68cd087c3138c13943a586d2195c1f043a387460e94260874a874f144c1394335888e12020abcbe5166902de23083a708a90076159801d007b0cf45bf401d803a00f42ff86cb063a268c0ab403d8b56268c00e859f007a264c121801d0bbe268c15a80b7081e187412d839b0e2502de2ef83b70c3a30aa01ec01d134600f450382b3055e02dc365833517c218c4567886b0bda25cc2cf86cb081210cc0d08bdb194e2144433443393d6153452c8a78866b281c121801d0b3e1b2c51140b78d960ad4633802f0a2612fc5f08acf10d602dc6d880bb012e026c477876b085210cc0e481cf160500f64d1801d007a17fc18e86cb02af18c44bf81570be601b42e48c4304e501b62b88114807b268c00e86cb15a6281c295859900da138c19a823f055e0acc1ad8355001a003c0ce8d4f0dd200f45ad452b95a6281c19e89a3003a1b2c15a852b13662db42cf8937055e0acc5b88be10c622b3c43585f9084a217c24981c70b5a25cc0c7840911de0f8a42fc2b510bd10962a6835511e62d5421280131a5a04825b8c6cb0cf218743e3835496cf0ff40c7493786f224da5a2c42f09712cde330858695a7268c00e8ad30b5615c4365899316da187432f8243034d2b4e5b182b3055e2db45ed8a59092914ae05e8db1005e144c05d8be1159e00440b0852b16d9288e1e78c42940f268c13945718ae215cc4ae499390d62cca430cc8f09390e6e1cd839f08c1217e0718a5c842f085c03280c71832288a428c2b5140e21444c98a23194e1e2c3c3878d10ba20ac42f877b0ed2159c06484411ac62184075841907a212cc40a4a3993c6219a05bcd3311de02da503cca70fe9264e4c987da939328e43fb479f8a8a311a0aec15d0f3d268e294801c91f7269c23044dd812a13723cfc0db15a51dd64018b450a2d007600e84688c23278c3ed456f96de268c503452b839e10a224dc5b104e500762d5801c814f080c053410b813e063a072c79f0cba140465a40e3994e205200ec01d0566300200ecd410566126c4e4852b055e2db42c283b716de0cf41d6856f03ae281c5b88b2716ce2cdc52e8ab3003a132c02087751b4e02345be80e301ca1e6c368873d02161ec22b7c2b51366) (ReplayFast.packedGroup 6 0x2aa42b1810b06ce1b240f8820c85e7150c67f8cb91a1a1d02106c563021609242a8820d05e60bd415582fb0eae21f442283f70e86242a106c305055631f410688450e86209a0f5c1eb0ec50bee10d87ca85e7211c63e820d05561aec3ab84ad108a21f417d86191746266c4e141f189c608fc2b08061189a003c2a083f50d020bcc133860b09c631f40f88497088e1242179c30518fa07c40f982591181042e1df810a854f09cc108c24b056d042e124810a83d31bdc41d410b8aa208bc0f4880d06320d8c25c836d08c61124222841301ba1a1c0c78483021507a61178aa90ac60dac108860516060adc12582a703d20bcc101893a854f0dac1e28859135e0a6c54e42118fde154410882a705ea202c1258926854f30942314211845e158c5548211054e34e2108c36b0fde1544172824b09ee08442b4894c854f0b8416f836b092e19bc27b89c7054e0f140b482cb197e005409289ad080a0f92153c36b054e26e465f42a7854e32e2151c2a3056d042e19d810b079109262b182490a3200b4652892f13de34443ce8459037a072401680bb012a1a9c238479d84921464345c02d1b62050228cc2491b622aa42b185190446020c22c862f05922ebc217877f08e118be1858c0a8a3309246d8875101522aa42b18551108e0e7439986c904de097c1368b2b1a6a0eb421885651616284c1f08aa3003e08ec27a868b0f721c5c38c873d0dae37546bf85188493092431781370272088c554856303120adc6588761175e1e745f6888303c210f40cd824d19251e76124862f06da206a3b0c8dd00f2054c28d462f91ce0924174851b11b2066c47882230ac606245e78425056d09262b1839d0e660c14155824888e320e4420884308e220da124c56304921ccc17a812d0aa225b43b08992873b211c3f989ed10750a7612589a68493239c12484e30ac6099c12c87331a160ada124c5631862239c14e862f0632089c0ed825f04da0cec12484e1149e1e72124c2e9007209241ce84128c5f0a742b181e311ce1ccc40682b70c5e342c26b8a408c5f0db45548563049e0a8427b860b0c5e13842b085410f3918be22384b8853b18bc182836b0ac6078c15b825f084a0a7427b82e100d118be2b18733056e092c69c46138c2618ba4ecc8c90825225e50788469017278c4ec888086b31a541ac47ff843e1fa23abc80b0e861ffa300c3bf14b908461088adc86c720341b189e30eae180243ec87d0e86225a506c25704e5281e51682728d7300cc1c04211908e281c35c8a0d0422283e44082fd0ffd283641082fd0fd9281e45482fd1015280e09082c4938f0dac17083f49333344c52d479d8f3a105a4a6c913197922360f381dc91172274453889108e222923cec3b10f39222600789988acb159458984cd161d208e2248447181d0c9e1708327034d207e1b482c486c70d8c411481d8b7208d64a68234805300a40ed4363903a20843f68363103d221e4438889111a11c4445492392460b0c4e38c7e8493089c12449d98e8622a24cbc9d91121241648285e69327202c1fb889692db1ffc1fb887c924f0c2c186806980d2118a36cc6d90825239e0fe81f503b51ab635681a69193035c50148838d2e265a302c69512d907be5bc81ee88570e7c302402b885610bc0158488902314d45b3474b83062362373c1cb0382063a35eca1307c2350c5514615801a1852356c25d0b051aa63458aa28ba31744689460193c62ec22ddc1b31511159626a84cf176910862108c808a53067c245442599f6104a1e2cae102d21f121d2c0af01d10d6634e86a50d52180219dc5410dcd0ce65a782c8840f31ec61f41a18a92312a072ccfd1905038e0e4876e81b7073c0e283aa803b007419c86cb074a038c2b880db186e156c2ac8713119e039457b817d8b7a09ca06dc2b3074a0ce407186cb01b600743068163056a116c22e817d159e18c44358993192a17e419e835312c2071c0eb82230d5e2d7449d852916c905f61d283390d96038c2b88273003a18742ef85bd0a2608fc57b800d0b0e190432f8c5f0f55038e2d5801d06720e9406d820701c6141455682730b7a144c50240e381b62ab419c83a50d96038c31885fb01b6007443582070446117422d879906760684441817d141e15946418be70f550cee19c801d08ba20f2103c3a506721b2c00e845d08b6036c1ac8799040e1a7c3568575078a06843de42078672007406d83590f320e94365845d01c633043de81a1110624720d0cbdb1189038e19c801d074a1b2c1398a230b7a2bda06dc369074a0ce4365801d0f6a068406d8207144225d4139832d09c616ec64188cf10d6053c262854316a9036e0d0833d003a0ce41d2845d08b60da43da82b501b615c459b834f069a04543218c950bf2258413982af067632443a580e316c90cee1b4817f1a1200cc4738079097a03bc08d8cb90675036e0d0801d06720e9422e845b06d21b2c3da82b5056609cc157835b0446067435e86310a0a21ac2fc8b5d084a103c20386af01ae036c67e46bd86d2288c6378c43001a20421f0cbb519522b320d0c36906721af40d082078ab2081a0d0c6bd067200741d283690d961ed46c88dbb0a0a21ac0d0854307c11af619c83a50d7a15c44c9861d02291af600e8339074a1ed415a8273055e296424a86bd044631cc289802f12be21ac49346bd803a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae03f845908ba00d41888229056a302c57b85e300fe00d411483110796102c1df82ad05622bdc6488c0b08ba206c0b483bb04e6139c11f85e7001a13141f2416989762bd203fc035055a0c4415a807f02d216f426f8c550f8619a432e816b0c4e09cc12e861d0482065403183f482d7117c6a585e7184a14ba0b4c2b509be08a457b86ab0c4a18745c7407f862203d415882ad006a01fc0b48bbb0a62179422d862702d61f0c66383a9118a1ef20b5c5e50c4e14c411482b51816062c6488af713120eec035827306ae23142e24169862203d415882ad006a01fc15a816b0b7a10340b4845b0c4a18743138c6b04e609040b28063080e231c0d38545014619041f34169881a16f466387c308be05a432d855f184a0fe429786f1065e1c542b7416982d231d465181a5092e352c25e83e70f5505ae18880f505620ab401a807f04520ad4605818b19222bdc3558c6102aa103463585870c820ccc238407f84520ad4206835b06a60da403f817702d6127c0c9416b98d62cda03fcc0b192231843bc4035856200d403f82b50aa2102c0b5437593320b4641c883b1956204a0b5c83f10760dd4422407f806a0ab415880f5062201fa0a1c2f910b9000655184b914260f8400086e50dda1cf43d086bd0c260b445a8407f88ba0edc1e5840b077e08a415a807f02d60f8c0198d090702050c25e836b002a0f9440d43e398160f8c5dd806b12ce220a1f1c685092e206c23a86f1097105ae22e83bf05de0904031816b118e0b7434288f085bb215424b855f08f233420b5cc0b041901fe22c840b077e08a415a835306d201fc35c835306d20d6c6058c910ef221643748673160501fe1a9836908160efc177807f118e06940d483e3092e1eaa03fc35300fe32444818778806b03d416e80350b1618ac22d82b50f8605ac26b840d188a293c203462b806a0b74196858b062209cc01a82dd055a1f0c56386c51a4d162e01a82ad0562154415a8847107620f441388450ada162a192cc63184900d616e8177056203d419280350a4e148c315890504520d6c1a986430cfa0da45a4818e806b0c9422d82dd055a0ac407a831104522b3c3e18381006600d41398ac702ca1b141ad8bbb0d3723145b2432585620c4422f832504c6269c106432586220b7415682b101ea0c92197c84d17e90c9622f81770452064c19282730482018c0c78381006a13ac1068c250c12094c4d78b230be225bc2af82c3065e2be22afc1e90f950c96114835700660e0434d86a30cfe2eec24e8b808327117c096833d06a60da4077818f006600d40d4832504e630945ff819285bb0c44114818b02a21aac57b8c9118160ab407a82b505ba207c2af84d70c3e18ac5c7455f8a0a23f4139871309c6157c2a08d5691fb2b1c4de83ba85bb0c4411486ab055a0ac407a82b505ba23f429385230c56241642f88f091fb08a4355886b112623c65dd8b7e85bb2bdc648818b18161de41ad83390d8a131425f82dd0dd2233c4a883fb04d600e457748c1856a33a2044c0a10656022465f4883994e22a21acc35908a921f6336890486230c4443646e982421ba2436c2f516c121a60ec8c890c8e1a6c351867c899b13345da84d11765133626584cd176d20de0c38914903f0ad46cd89888dd3343452a86e890371bc44d948178a9a0a1454884c11312101a0c9c1930de215ba23ec47d1799202e1f58ba48327205c43688690d76064a3e8c165055233ec55347cb967e2e123dcc65311a5178e2f18aa90f9514be26184bf0a5e28323abc6a30cfd09266868cb904910d7611087b88653286450883eb13b907be05e81cf0edd042e01581ee80d301a431480690b5633a2034c5ab00d206c418982b706ba0edc209858111fa042a034c5ab0eae01246c683b7056e0d7412f810b19f60374191832905b601a23e5cd9b0c16308a3dcc21f0fa11ba640f86e8832f20fc4138843032e20e2071c0bd005a038a3cec58108251d5e1bb80488e83025406f46078cf60122251c60709451c960ca8c3909451bde12e8256863f11742f2411d82820c7c08e42a5854a2382360cc3918291aa609f8b02814f029c4bf455d8bc61574312861d07e917d61b585f48c973034360442b8afa10aa13fc3671735035606a827e8c33037450045f58d8e2c922e8c1c31301127e336849e8a3300b42fa442581362592202c6c516950fde0d4864a87931d0c392882e878b278c41543639a2e078219dc24f05510bbe1e68b14854f097c67d82b684930b2466c82c6823b046422a4079823a01e42e882c483e3029c17741878a861d0467f410b856e097c60940498ac6042c0f8810b030e060c0244187830e08363788b60830f042c0418049065a061a0f8c31113c9061e1e582a682170124124813e8093012413383bf021611640248311030e020c0b183ad15520adc137825f06da15940f8893b053610920f8cb0b0d52284a024c10b08b2020c6cd8aa90ac62bdc024860b13ca07c4271823f06ae293c00784f7085e2c0a0f8c0490216020c57b8c910d5e11645548d9b0c16158c15b820d04e60a641508c7509ee11c43208145005633b427081f0841b135c1318d0a83e309cc15084f70de22db2024c10b01063244357824908b2366c5548563009207c4271823f06ae1584626800f0a8210bc3b58c9683e30adc125827309ae342a085c2491b36) (q (ReplayFast.packedGroup 6 0x80610d8221100907fe17484db05d20b5a0bec2b102f9022616f8089031d05f6000839c82af0ac44364103800211a203fc9e310c901f6224893a806b13dc24b84471359000601a800100e32524121403580fa00d40008063048201c40c1827280e30004033c357048500d601a800103fe019c46c80a907021c42033c07d000200d40388001040a00d464181ff1356019c104836b06ce06b4114816304ce191c249807f12a20e1408684c9097e003c19c843112f6246449e80e5821e301a03fc243000101c605480b500fe0004102820906ce00d4038886880ff2ff4388407181522d4a033c00100770efc1214001806a08a401d80b500ce000401a803b016602d40388b68800309bc000403b80020ad403f803b00ef189c5f8403b80ee000401d82630f6a116c072803504520784639819f08e101de03b80f5020600d201dc0e500fe01dc00080f5006a09ac03e8103006a239409b81390452058c070836317da00ec00884ff1b46316415d410382ee1b9a072c229006a03d403b813901dd01fe1e5800080ef000403e822917f200d41378c911356281415a8155067a18bc158850d0a02220c4b38b08800301f40004067826e01fa000c1010002019c5ec803500ce04e409b807701ea03940c188c7033608d40be4077806a019c09c813702ee01dc0728001045203d446380ef033e359c08185e51182117c6878454820700d40cf819b056a189430e8c5f081a0f8c3d5407780ee1b9a072c06702ee060c01a800104520ad4081845b081a034c439851b033603941d0878505620832081c06702ee060c01a8137027200041148077118e1b9c077819f1a2e00d428d82b508be10344358c351a4e040c1fc87aa82072a94238406782ae00d421682b100cd022e10089ba80cf0c4411482ad00ce0d5c4a8827309760c7a033c31104520ab401a8c911356302c357815708b6019c0458679092a3184219835480cf0c440ab886b04520ab40c58151029e302c35782b500ce09cc18f8ac7065e130c3628d3680cf0ad40008157062200d43578c91135630b4114845b0316103428284fd10d60ab41f98c0b04b2140424a83550c1e0c6c081854d07be2fcc00c8035035a058c15a80e107c2284c55189370082019c37286d31b9e141c44c88d28a0f17145cf4501869e124c23844fd84f224ec20384c3131110b618b8a0486230c5c0abc00104520c4435540d18d2e1a7c33f400188ba000203fc8a100ee1462000c0d108b200d407a800100fe09cc09c8177118e146c0cf8d1704a211c203fc035027203d4080822904b20edc07781770dce055a000c0d1055a0ac4080840b045211641d68035056a32443178a0513560efc00082ef063e140c28389390d9e125461e8354800300d40808a05192226ac114862f055a0ac407a8259006a08a415a800114061ba41a786ce8003289c114818b029e00d40b182b501c201fc216800080ff124c367835500fe10ca068c035076e0efc0c1817b020203d412f826705b6034401c8d16893f14041d4448789d6217a1f1c6250c3a0fd43df855d0afa19742c3438787f6069605181a50e5d00d603e8034857b0af46124381877e33d2198c5d9109100d60808034865719ac32f872e857728544dd8b0c846b016400b404789ca0e1a01ac047006a0ad411a82838a86279a11ac0f5006a011c1e58235050608a415682bb06d20a040068c08857705dc46384db01420cc454884f085070ad415d82ad05060a141b480a1118d08d602383cb006a03d41888229056a062c6488af70d56055427e862704d6251c206803916d202942038547128e18343d583c7093a16d4327865912b6135411a4047806a03d41888229056a0ab402383370656117420683810b7a139c0c583e3102d0e061ab854d159e141443584070d72116c2a68c9116ba1b1448e433789c60182195c04704b200d415682b101ea0c4411482b50656102c1c085bd09ce2bdc19b86cf0bc10cde2de8af7192208a460582b5090e139c0b48c6113d6313419b448789ce21f21c0c2b504520c4407a8035055a011c12c832b08b20edc20583ad06ae153448e804704b20ab401a80f50452121c0bb80330701121e0238259006a0ab415880f5062208a460583570a9a27ac24384b514b2125c34244878c8608a40c5814f15ee32440b182b501c20cdc000842d00fe19cc2c9432b881a1aac22f803302ba0caa1f1c00d047d0e06068832b83520da44f541a982ee06bc46386a109b5011e01a82ad0a9a03d41888229056a09cc4b4804708b611740b2840d080e2b642e68a90808f0c4407a8035055a09cc15a8229008e06a4139896904520cac139822902d20c7a0d4c54d056a0cbc0d44047808e366c00880a10d4e095a197c45b08ba14144ea41a98a9a08a419783bf123a11644b4854d0702125c32081a90316324418f814f10590e062a687aa865705dc46384db11d60cac1988d2b122d06a60bb88c70352136a197c9690d56117c0bb88c709b623ac19586230662245c3e18d7a863f09040318c0b19220eea0c9c24100c60fd40c942dd89c615820d2c48707cd064e33886650c5a0a84356416b934e1ed422f407f927629544fa403581ea0c4415882ad006a01fc1df816b0b7a0bbc1208063118e1174205831f0f8623040b4825703260b746878ce70cb6192c3d54193944e0d4c0d48bcd0f55) (ReplayFast.packedGroup 6 0x1f64c681cf03b22e0c0808ca9048624bc03e8b3b0ba60afc5a640bb8702090c05d81a887ef0b3c12b41a982360fac5d68381151101160228bad06ae2c7a022c11b07d606a45878a7107ee2b34080804487ef046c1f58a710a26046c1f58a711a2a2e0c1fb895f167600bc5da82bf169a02f40e78243086a2eac2e9807c8847124c57042bf821e16e415f43f787d6040453841a982360fac1c083571499046e08d8a7d101606a41ab8b18835306a45bb811b14fa2f2c40589bf09a633241df89511aaa2b7c3be8385021a12fc50f816d001e2f14218842f08ee11142238bb9008626ec07084170aea0fda0d4c423023629f45e5880b137e11445e283bf12a21df41c284bf001e10c423b81a90a43055c20b4451877e0432211c001023629f45e5880b137e0efc4a88385021a1df420b84bf001e2f142ba842f0862111c23b83f78b66069a1cbc59f082d04f60b687ec82370e045d240f7879a03da08cc119093a125c234846d0d8a24e428f4119893a19ac32f846d034d02ee0ea80bb027a046c08c8db281770754372407d817607bc04a807c86c7117428d419383e6064a0bac52102e9053e29085a08257053c0954335869a1b5206bc0d70c2d0a9602882a481ab15ec06a4011856a0042144c1c90a4217ba05bc46d016d00a601481e085070cd44fa420d89aa20720c9c20308a1061e2238d8e814307b467b406f84460d8a008c2ad00210186489828e8023158c082854300de0284030815713ce33fc2118643186a150c14280110de600340c340618142150c142801102060f2c0308d9b09c6095c0ab8272830f190c338874d02ff349413940a188460a0c00081570dd22d1c2118cff0a860a14050815705061ba40068d2504e632e40bf8107072d05fe0008c7f184a19c4106819280df055c2a18289050a19ec0c380a119fe0b0c00a854d06d601bc392810702fe0fdc24b47258cc6125c45f876a8513150c14280150cf6061c55482c880df00042a18563055a354414482850c2a01ba211c42309be150c3928d050de619743348373098e172415681868e4b0ab421184df122a1c946a588368e4b137c36285430cba1c940ca825d020a20dc142800d002a08fc5f7830d04e5181e68c86068e1f088c5054235846a1842377c02701f2329207fc95508ea13142d6843101fe048a36cc3b707f21df2366c02f0e51169e62681f8896f0ad454944b3804e3292240c5ab0202105c03482728463150423a88e915da00542188533097e19bc2d388fe835f010c3af8230835315d41a4411d93ee12cc203869d19b503de56b89630096013440340e383fa07d40ee40df83c6204a029c16519f6014c3e840d982b20d6203cc6cb158d011668484bd008a29a40e4852100f232ec0d74079808a29a468484bd0dde14840d440458a4201140bb80e2808b12040e980450556072413386cd096e1a54290802d0c2a31dc6c3846308d2037c1cc811c808b099c1348481037a0d5c290802d04b2007415b80450db22062022c5bd06ae1d4407b848104d2096400e82b703aa074c34281c9037a1484016870f0026011406c8699154a141403c880d1a8d1c3e01685bd06ae1d44240876103aa074c342870f126a2f6c5c04761839206f4290802d012a231c63b475783aa1a12207c5d9081d1cbe687843304b51c560ea898c8a43332412143c1856a0f02207c84711360be44564333898e0c561298850845b000415b4079833a01e4199403d8002117401e8137033a0da446381391192103a01ec31706d2067422e8001082e1df4365822d062a1dcc06b8c27007a236218ac45d0002105c18a801d06ae251c139431588ba000420b8223062a1b2c29085fb196e01b42984709853209ca18fc01d06ae09ca18ac2af063d0af605480e8845b0c544ba42138d9208b41bf420f841e084c3fa417f8e120af209dc17f027518f626f805f0b0d036e54980db0179017e29f863c800b001402f8c068ddb0adc1bb827287630ec467a44298b56105a0bfc17f08510bfe2678877075e0bfa374c5ff18b51b9600080bc8db3000409b8db288530004214431184d2099c18846cf84ce09a412c83570039028e0518ae28d7b317c00a853283cb069c2c38d2b03c91ae636c84168d5b17243b0846e8d431a143738be90ead19fe36285230a4e217a095c137025519ce2ee83c68ccb1a543db4657913a1ffc453841d1149192e012823789a608da323c00f002636c4505462b9b620b2a311c643130d184e44681e28bc70e0c1c284bb1a3905a60b484e70f211786127850a8b9b0adc14f82728b8b19f43d9855e8b7f0adc12c8c9e8b6b31b415b459380fa063a2c5c8c9118d15f612f87128233046407e455f90d619f2232c2ef08c9157615b83130e65151e02484168a5f30ec32b8d3e8a37000420b45198482018c62945078b46279a0f6c78d03da313a280cbe30bc903ae4c580ea89ff15042df427b8a7209ea190c32111e90f064318001056a0f0442944fd909e358c41444338d2e21ea216c1a705c2154a206c01f1ac10cbe5f9832e867304e409b80171a2e23ba0d4c177027204dc111832f0022027421e81a8865f0a1c1428cb10a350c4612c801c80af113402b42bb9052212c4c787d8846b0194614422988d2294c231421b93be2a241d78a74841b102c2334209800204fa102c4bb097e269202bc05702c1))) (q (ReplayFast.packedGroup 6 0xd21f1c03b07c5168601d89b68b3b00ec501432780760c9a124c03b04910bce01d82f28b2700ec4114029807600a2210c03b0841162e01d88608b0f00ec373428380760a0a2bdc03b102115de01d8b368aaf00ec697455380761e7a2a6c03b11e5152e01d8806816f00ec05b454580761dba0c9c03b0325150e01d8cf28a6700ec4fa4519807632fa0d5c03b035513ee01d854a89ef00ec62f412180760482278c03b182d136e01d8c88898f00ec2a244b180763212250c03b0c59126601d8938892300ec463447580761dca235c03b1351114e01d862088a300ec3dd443580761e9a1fac03b0d1103f601d80fc87e700ec2db43db807616721eac03b0b0d0f3e01d8552875700ec1d543bb80760fd21d7c03b0a650e8e01d84f681df00ec0774393807613c216dc03b05b50e4601d84da84f300ec13c438b807612821b9c03b079d0db601d83ba86d700ec439434980760dca199c03b0691048e01d8122852300ec148425b8076096a105c03b041507e601d81f8834f00ec0d3418f8076063a190c03b127d0c3e01d85928613080c54c428786fe18a4342422d845a0c5c62d422d862e00ec2ef86c50002117422d822d061e069c12d8b370c8618fc3898799056e014c1438aaf0bd600345718654845b117400083090076146459b8799049e08b2187c45d00020c26635841485730c243cc836d00760ae418785ff0726316c2ef8caf0b920a4419942b9995e0dac2e48a1d00760dac65783910be6003c09280130cb61724184879917b6116c15c81530f6a11740b285310e9e33941c58773068e231442b881310b60c84437439187220dae184879906d50e4665782c30bd20e4413087b487230e4426c84e7097a12ec1848799007a2eec3da85ff0002183410886cb08ba30f422d849902ca1e021c8c3090f321ed4000859f04210c260a98caf061e000418485c908ba18941c883a3130a0e5c1ca43a38456054c3da8caf11ba2f3a1c8ccaf0b9200041c886270f6a0c3c2ff8001007a0d6c036821087230d541a982cb11ba19e41c8430987260c3c374830906b60e7e01e83548727098c3da43918446191a1c5c1f5179d0db63da800104210dae2ff87b5061e00043b2821086d3126c3dc88c486cf00ec09b81390382162a1a3c03b04461caa195c3f907450b4e1cb8406857f00941a34245957a09144a48ac2848b09142c2832b057d09161228ac505a62b041b383eb14650d9e1c08abc85a70d9c4f482d3152a2af42e382ff157d0d9e6aa8abc85a70b4c195c3bf15790b4e1da8abc857f105c0708245158a041408089e914660fac55e8ac10b8e2afc1698ac3075e010c52182be85a7252455e42cd87f61df215fc3571529091654d8abc848711cc00087f6831701d40c5423b91a214120ffc07500f6114a038c5770f39019e25787a10e4221dc50a4063808a2eca01dc063048201c40ff806704e6090c01d8d3083ff0bd41b38b6082e306040b841f780ea01ec00b41719b0e365a042ccef076e1df41ff8401010a1c9c22f846102ca07fc3148363003a090c3b94085876e1df420083ff0db233bc222844d08960e7c0ff88b7010a11a43128171031e323c40389cb0b0e089c20b865f0f8e125424884df17b61f2a0b8c469116e0db41b581f706d21a8c30786750cf210143ca854f100605c430a81da810b1b6422283b70efa0ffc22581ff116e0e842008cef0002105c3dd86a31ad6183c33c8085003a08ec3a540858002021446c823b81521c420ffc32b08fd07be26f8c9d0b0d06a61fc8c4a826b16ec5ca411b844e076a01fc541007d03de23a8aed0d7902fe05f80fd03dd02ee47381fe817326cc194816d1591024e2638c4d07ea1a0a043c7fb0716003400788cc80fb01141df810d07062a0c3fd8a88808b046c1f5804114e2011429b807d199228fa03ec3bf12a2355466e8385021a1df425e84bf13c22a3c006800f15060fcc218842f0f0611ac21d84450e2e29dc34386d30eba010c1ed839101260a144cf4041820201f400c804509a6046c1c0802d159a08ec38d87a50e2e1cec3698041176a009c50b800b0a6e021c5c184350e162eac2c2841708260eb41db83f3173a1a1c02188c307220e4c596843b09da216412b8b4d059e246a043c96103510106080811b008a0e0403e8019005a2b340138a1709a608ec38b871f0b5e01045a6810f017636d409a404180fa06a41c0800f005a2b340138a170b922fbc0208b6f02da02f43f981cf181501061c0807d0032011426981a9001e08ec38b82cf0e7a009c50b82431b920b7c59680410f6209145ce828b09f6201c05e407d823601141c0807d176a090c0d484d30a6e021c07d80b91676024c4b08b83057e06b40ea81c5039e2b341698025096203dc11d8b4d02c61c5c38f85c90e5a16bc13d8135063604241668017012a1a9a15fc0fb0486351404b80950ee603de07d824301ed02e607d892e810f0f5402284d302360e0450b801f04761c6c3d287170eba06a408080b9010e0afa1eac04509a6046c1c08a17003e08ec38f85af0e2e1cb403e8bb5035214dc0d681d503b22b345c18101125e2cec04984b104f62d3418d80bb026a04242f940bb8da6058c0b6812f16de18a44a98463075a0edc21d8b9d00861b441ea839080fb046c1c081a9017601f456642bf8a6e127424b864f08d6155c1ed85850e91) (q (ReplayFast.packedGroup 6 0x56c1ec801c82b70adc34c807b04e504ce352859f05423382097c32705b6167c15140f9891a2be2064c5c905920324079c10701ea0482064c6770b920b2400a86790a5e031405b86790cda19843d583e715da12f40f240c58b92031406482ca818b0314064c00f17f903161a684e50b9203142da80c50b920b241a6832309ca079c33c866d0cc20e5432a8995145e0b9407881450b5a274c15b40c58b920b2427286790cda198464e839515a2265205bc0bd012b172404a834f059636c404a834f016e172416580150cf21b7c336806f018a2b441f440c5812a0d441a7865b0b9219e430981f50dbe0b2c00a80b7115631c4163865505ca0aa415b866d0cc210b400780130e1e31bc03784091112352c26c82728187167c1538412816f172404a834f059636c405b40bb85360a0205bc095069e19e42e482cb001e2ff43d5409580de172404a84bd09ca02ec3e282cb0efe005406180c5016e0f9c6d88d3a816f02ec064865f0d2602dc2e4862a8193025405d80c50cb612f4064843317ee078c43c851707ad032605d80c50b920b1c170866b034e167c03882b6818b172416382270d920c141bf40c38b9202ec16581990cb636c446c40bb812a12f42e48d110c86067407980c50176030a062c22705560c1412440c3818601bc23140c381e601bc04a831905c20b0412f82f50c8613942e485d701f210c4211864b187a2fdc358815b051610641ae89e3095a22a43c58777086e0d74256878d0ace278c4028847087604b461880a90fd216443b18133025e244428780c50192030c5fa80e9048e228c1cc81af1651056e321842317ee0ada07cc0f300de0c6417082df045103ce0ce86431a22025427384e509b212f403785c90e6602ec6a480f304c203e413e8d3912520b2461d880d001e222423183bd1a1e1cfc2a589b281f31ccc3218d11056e0a145fb80151256108c1648c7908c503ce399870904e60adc10286c705ca03562cf81a68177088c65d86a718c102de311865b03c502660638762812b01bc6a5404d8cd2197426f804d00e7170c26f85e700df177c036865d00de156461c83f280df1b14036865d00de177c0f2406f80da177c527406d80da19841a785dd0bbe1b14314861d0c4e0f542b88c6d0aba01bc11280b5016603cc07c851303861464139815b08d501be036866107aa187431386290ae208b433c855d044a01bc0398c6b198e2a7c3d540738c4e18a4036866107aa15c42ae82250ce2177433c89ab033e06ec295861d045a01bc3628c6b00e6002c04a80b680e719e44d58073033214ac637801704e6016422a8461012b0efc2e8406f801a22ea036c5dd0bbe1b1403786431a2200f4314861d0c4e07940368c6d152229442ae8615044a02ea037c6c50bbe177404a806f03c6197c624809903c901be2de80950c5217742ef86c50c3a0354000813900de197c0d38c6d193a1572037c5b900de01d4291825504e5035630e80950d8a312406a86150d8a331c0cac4f70f5503562ef861d0d8a31242ee865f034e02666358c6d032d025628980950c52040439985df0d8a098c04b82b70542093c62681e4812b02643148733012a04042ee85df0d8a09cc30d83db056e19cc636863f098e153a04ac0990c5217742ef80d5032a03e43998c27012a19cc04b833a81ab03e4260863f184e12cc06a8ba90ab9026631485130c72145c14c809909f6309c139467183fa239c33c81dc8cab19b433081a68c97108c4c887c48a570ba433c88d4865f088c295832e8c1f088c0ee88d503fa183a2e2c6c50b89142e32189fa874f0e9c33244d382720d1a1dcc153068d094e0e98756829f10040c74079855e01e204bc629009f0ee432f8661056a177c62685dd193a094c0a783cd012e351439188790afe0984027871284a7177c1dc8bdf189a007412985df077231342d586cb0bba32745ef801d0a12190c34e877518ce190432f86610c9e330439984d308ae11c2269c2b50b0a1df426984dd196632344e489fd138224cc46985390c95134e2b78bf48773177c2ee86cb193a069c2fd83950b560ee45d48bdf056a12cc54984d300390ee62fd82b50f8202645498c27121a00720f7c65d03dd03ee43787e300ca1ff2013c09701f6013c1dc802717e63514285877c809f0ee40278ad68097012c69e45bb879a168e6138097812a025c2dd445188a204e446445978d5a2fea144c3ad0ef905c60828170809b0f7c0d3404b809a012c144453f88c2117c16d886a861f11e418743df8b2e293a0fcc5a309ae141c6cd8a4f0a7e07e206cc3df01b1191e2d58cf08147027c051463d8ac612c462d462d92ce2112310c2d70a31185e00082b5071e0a3a307c57f192117ce01e8bda8aff01ec03a83468a171004027834689a70abc12b443592ba10d2049cd0f0a16024a150c2a1056d0cee19d82b689a3134c268433b8afe0cea268c4d115f917be10a881285a721dc00f890881ef1df429a82d2807700ec07b41198076046205fc03b017d024e01d809283df00ec0f740ff807603fa118c03b046117ae01d89ca8b7700ec57145b980761cba2d3c03b0b4d04ee01d813a814700ec05140db8076036a295c03b0a5516de01d8a6a82d300ec0b44501807614020f2c03b03c916be01d863c817700ec05d442d807610b224fc03b093d022601d8088867300ec19c40358076) (ReplayFast.packedGroup 6 0x43c09d414582c611a4306820d02770b2c5ac41339492171c1f58b16825f2a041f585c71785042e2b084130a821a1a04dc6070ac5025e559809715362aea04bcab3012e2ae455983bf07d62ad4043810d156d01de2d880768063026c0188c32817f056405f40f38cd2069a06dc4590fa5032e25d84c10629025e1c08a30812321d43fc82fd10b9022e04885b105ea022c0378091012e1b143748c5b00ae17ec2e282af038e07444b9836d079a01aa04bc09718b6015c33240978b4a2e1a048c0970116010417a873306ba01bc0488c5b0bda1b145f086e9051e1afc254878b0ef6032c37580db100222540a489cc81b70bdc20d880881971bac448841b114d025e17a873300820d74045806f01221b145f086e90efe2cac20c833d051e12ac653878b0ef6265c375404181160bd4037809118b617e443586c517c20104249877f13de067c2e281930bd6042a020c08b0d8a01bc17a80910dd2316c2fc8225055a032c0208be10e66102c04b40cb869e3444179850a812f0a3c04b85510cca0cf4653888a812f243c2b6856b110d0246020852d0115010620b82ad0196024404b826b0116148c13880e100de036c333804102960e4a06dc2f50b89010617a808b00de06b40ec81d70081032e04880970a1a0cf404586c505ea1ccc2a889e718a20a3c35f858d0f5a1ebc3c7875912e2335c4024097811601bc36282f51341024604582f500de1b1404885270c3e19fc1dd8560812301bc4a240739a1e01cc302408b85ea1ccc600406d8cbe19ac0d3406b8b620c7a033c27309d2007202bcc370ab2156c26181ef1881013e0a4821905ee17dc4a587550e061dec221817280971a5c35283bb13cd01064a38c590cb20ca456480b90115009e01382b100020802013c041004e1df42bc826f056a0c1c15882630a0e034445485690d4a14340008ca713c6185c5ed89a705da0b0c1e38466808315a4286838e804f15a4286838f067a329c15882b50002203c3be83fb0af209bc0808507004e09c40008949198a02e2013c9470f55001e15a85b1055e12dc2dd8381000e0ae418b801d00ae025c12b4007808220f401382b5070216c42dd80070d1624ca003c2b5004e0e042dd85b10b56234c15786cb096e167c18881170dba27f429c89c10096231414682b3017a06b42c280a9004a08dc329849b0c5215bc328835d000e1fd448887da800f240438b872d0a720d7c1a0827704f61c0400380cb0122301c0b3870d0ece0fb2025c2b5004e0e042dd80bd0b62074c027804b1265013e02082b3067a2d92025c33d0b560abc36585b1096e0ad42dd859f004e0e0418881170dba0acc2c280a91382234c4fe80250a7208dc653882b009e1f6a020c2b5004e0e042dd86cb0b5616c46d880bd096e0abc3068585075a102422b87410b3e0c4408b81a10096074c0ec84db02c20b3c186828d15962c345b689010e3a1c643a386d7060612bc020404b856a02f436585b1055e0c4408b869d00d606841d6860d0b0a012c61e87c7161a019c1e98bca80d70c442d885ab0d9601b43b2857d090d012e36585b10b560abc188811703421a7422b82b51b620acc1d6860d0b0a03cc38a80db00960c340b0404b8b560abc15a85850c1a16c436583ad1b6214cc07980db0eca09cc02582e317b601aa079c0f3161901060b680411451045e1ca84530dee09ca035c245056a36c42d582af0b6218342c28b8101b60584167830d00d60114257879b0f421cec39088d715e2045c58040f380ce01045eb4057856a2a4c03c85bb0039013e35a8098809714c412b4027876e0ad40138cc90096013c0e481bd00ae00740b28c5d089a053a02bc2b503061a2a027c13b004f009c15a8db0804f12dc36583b7119604bc2d8804f004e0ad405e82af061a0c5c0e681c300ae053c1d540278b561b2c25b83b7119616c4097804f0c52069c0138b390efa07140e784010a7e11340c74027896e0edc46586cb025e0ec415a80270b62013c31480bd10f21c8c0a2814d088a2c0a027c5ab0d9604cc0d382b5076e009c1d880a9003a18c402781650a120acc12c89cf010a1d3c1b9845b089a03cc05e828d0a5219340d684db06362c345c08acb107a0afc3f987d710761adc488414d876e11820a2c54b19060e041db862908b60e5c2998b02812f025c2984133898e06a2097c69d0bfa127a025c1750096258a00fc01f16410486653814c820f0a0c29983af091e111c24240f99776344c5ed40f388aa100418440c9849a10f2062c77d07ba125a061c5df0bba31b44be40898112318205dc10706d5004e00980c90b92079c33c867701e6040408380f5031e057c1738da50caa051405d83bf15da1eaa05dc15f00021182053c49108ea00e2009c0a7019219dc04a801306a60b0425a80c50b92079c33c866d0cc202ec273823f04b20c4400689a7056e36942518c6d19f603e205dc0a7002604bc064866d0cc202ec1ca86550c120b9423240bb8b3e0adc108858105de1042053c677012a004c1a984b5019219b4061832680270ddc2e4876d002600540078679069a1b7c0978677016e03241bc81210b5a02ec05382e5053e100c32a40a798de029c4d38464825f19dc06280b70b9219e4097834d0eda08ac36f89a3024104be06482b90cee031404a85c903ce19b425a83530582352c26c84e7025e04cc32a860905ca)))) (q (q (ReplayFast.packedGroup 6 0x18cc34686350c6e1cd4453889d052e067c691405193c6088412081370272000417c805903fa232402888e102321764067818d036a1f9c19e8d28823308842ec80cf0f9206340da8787067a18cc34687351a260d9443f405982ee04e4111834705ae0944213888e8033032c0ae8155009e01640c080190bca15440b185d916ea2824021825902322bf20aec019115a278c0aac0010032032c12086f1049604dc09c8251077223240aa816711621fac0ae888482ab00640b385d9025a05520aec2070dc1055621c87770f161292065c04f030205c413986cf026e04e400082b7196205d40fd8490809f01640c080190bca05c4348815508b2112c62b804f05e209cc42683b516e501660c08171075a016402782730d9e146a027c16502aa013a02cc3ad17b206040b883ad0032179409b856f0936117c207832508a21df2027c1370272016462e88c909a500660c0801902a6032c128804f09a5032e0b88139000205fc64d8ce1012a0e9a027c001026e04e44648cb10032057422c80cb054a0adc68886c7009e30840cb415d826e04e40b5845f04a2345c19c84511a22147200cc171026e04e4000818b08be006413986cf02ba114420a415d88be345c0ae84148033117c0bb80c917fe064c0e081bf033e01cc5918d6700321a120c9cbff02ee088c24883f506da33f425d84c10986027c1ac89ef1915062e22c8171000205dc0c5827301920adc2d582b70d8e03d46108470831705dc1118171026e04e400086cf04b205fc15b85bd196203bc3504171879605c20bac4f9087905ce464841482e300042d884168033000400c85cf0b960fcc20b41678d8622e201ac30d0069019e2d8806682a305440c54161898e0692099c4c5026503d61a780f4812b013404a4041856a0102025c5950095032e18580ca82b707342db41598d8a157a0a7c4c7070d05362c98320826712fc491412f87aa1b0208fc94f0203059400e40fd8fba1f5a07acbaf056a02545d340f3818e107c666850d0f0e1cd414a827281e3326c30188dc80af1cc44fc801b148d00860b880208047015c2ae402193ae35540118a4700422a5a05fc5ab017e364c3778c450ac62aa43238101131a120448f83fd1b62136c02a84a0817f138c08f40b590c60ad43ed401782b2005c46483a11282101a059c0f103e1018632e80f2809f16642fa40358a5a1ba2008c001056a009c020867b0426004433186750aa21fbc1db83cb0816266401a86e9051e0ab4030856b0ada20ba01ac001004e19ec10984630f0a2032013c5ab004e19bc33a812f01fa16ac01a804f029e03d405a80b3017d03d633d85ab155200d407e804f029e19d407a404f809e00d601a85ab1552009c33d866f0cea01245f086011b6234d421f8b4481fb00d407e802714c204cc0a6874507860d5c002809713b6291452f89d105a5053601a8a5d01fb16ac55480bd125a0534217843108f2112407e414d8cea02f4000892d147a34d425c412f829a105a01ac0350cf619d409985ab0cde009c0978be102c2056c0a6c00112e500d633d8675026616ac3378027025e2f840b0815b042600042a884970fde082404b83bf097208c423c80350ad205342c782d882c319d43378027025e2f8405485ab155219ec0b0800112e603d6156816701ea102c2c38b8b089e0e8a0b3c925077e006425c41618b5619ec33a8546825f04bc3998b60825f0584099812f02c6117412141618b56053a0adc04908e5053e33d867508be118c0008048829b04fc3cb8096804f0f2c33786630692135c0138dac826716ac1d68417000211a41d68133075a198c013c393004e0e5a099c67518b6015c1b1846c809f013c33a82b5155208ec1d185fd0d8a198c1ca867b0426198c00889990266052e249813b93c6222a099c001025d013e33a867b056a2aa411d83a30bfa1b143318395042600042a8804110260ab410783c100021afc254878d0f52013c20583c8809f27242c68743105620a43f8804f106104be51b813f012d049e09f8a371802025a08fc02f0b81046620684d509a22dea012c02512d50386260859a8163209c3eb841f1089023e46a8c828033049c5154005876633d41d98bd9026604bc1da814b070a3554005800f00320e0c0868a7f19be12ec26484bf150a2c745728a2513120ea422580b10aea171c200813b178e2e4c04781b3023e001411985b3021e1f1c1658b5e816304cc097814b0766337c086894917aa355451283b5163a21dc38f86f5150a0e1400c800b029a2cf4046841701c2000405881ad119604620a6c3b3076a04bc09989491aaa0e14006810d19be0e0c25e8bd5144a2c7443b87170e7a0a1414582991baa2cc20a5c3b319be04cc09783b3021a2f4a099c3b3088a178a097c3b31a6204cc1d98cf5021a29fc1c184bb070a002c1d484450896262420083ff025e04ee24c858a82670ecc1c184bb070a002c1d48445021a33d46778133150e171c1f58bc882670ecc67a810d070612ec1c2800b075211140998a650b8e0fac5c64133876633d40868bd9070612ec1c2800b075211140998a3b07d6171c56d413387660ed467a810d17b20e0c25d838500160ea4222813313ae334c38d87a5001e12fc2648a7f0aa2171c1ff813b0a6e0fac3858a810b0a105c00082b1177e04640a2c08b16c104ee3298a7b03660afc18d81451362) (q (ReplayFast.packedGroup 6 0x34ac5994135813a11a208fc2f5011604ac6464095975e0d3c04a868481bf01dc13940c38b520f52001c003170501ce05c84168007000c54d8b9680070e041df8073070a25440018b91010e0112039c0c3048a04d406f404d84da01d2008c5ab0082004405e804d00e6316c02440e7817210a2061ccc9170502d615785ef10260ad405a87e110ca20cc36180c701cd02d615a85850d7612a43c68567074a02d43f2877080eb04dc04180750ef901ee15a811e80eb053c09b8075056a01ec68b8083056616c411180190b56031437881530d4e151407188e7144e34c41fe80c2829f053c09b8083056a168a0a7c5ab026e020c3be8d5500ea01ec68b89b307fa11d209bc3cd01d902ae10f8159057602ac17c878d0dc620aa08fc09d073d03b623480c58b620082061c0631afa256a010cd5501da1b2c15a83970efa06040bc845b030a00841fe8475018605340a7861d1605030e3be83fd07f209e42bd80c5013a11fa010c0070c1a16ac2c2806304d2008432c80c309da047c130813681db057415982af04c2017447d82b506ba0ad43e780ed0ace1e3425340ed81da031c413415d800e09a401082610c1a16145b78b2715f613d406140e9816a219c074821f0df21f220acc8650fc2263c4194115822a055e6958168811f006404741558032192209bc4f309ea2ca2082c0190c89040e5d68b0d117a12ba061c4cf16ad01e6095860f0115000618b845d12920ed40008d55180a3374005841700f209ca05dc695088e14ca05cc1570172055409b82b102060004045817d194e0cf40528892817305544f182b1000204dc0be8155020602ec082806f05ea04fc3628ca7067a07a405287f30d0626644da839501862ef452880b882af278c0aac2b1107505165dd8ca682872eec0ce8bda826f0ac40008201056a211442486db0ada0ab441341039a4e07e408180110d8a1df4008804100020ad41f1897282070044081412986561eaa05dc3bf02ae02ea069c30f086102ee0008461055a02ec1da8105129204da05dccdd000a1df40698949000230940af8d590252174c23484310a0a101c24180ba8273225c0668090826f0e0c1c284bb140d033e227818e80cb0194067412b8032022a064c0c908dd03661ee80d8824331ac12d41198bba31b412d41158cd61792012c025152d01de1e5807681e7136c2a5868481e3149410540ef98d61952067c21f12e207b40b740cb8032320a020c5ab0081032600c8bfa80830104290404d8ac6013405e40b386fa08ba052c1e90c862eea04ec09d082d027e362867f11b502762d5806f013a1a142d8815905ea0dc204ec2b3013a088c0a2409d8d8a0abc3be859f00de16ac28586cf0566124c0a285b100de1b1418b845b00320ae40a8886b0aae045c1e7807b02f215fc09588c881030274052840680fb07f45f54069909e050c43a404180d200460ab8001056a00441df8d190ac612c433b82130c3a118c304802b901a2db2008c2b50ac6055c0088aa9079602cc362850517c221ac0158541133a0324020807d056a158c36283cb01020004498809e80fb055c00883bf1605010615a856302ae0044000804100f9032615a8563155200ac1e58157016621ac00886c517c215044ce832d06ae2c0a04fc2ad022d00ae15a8d9b0796158c0ab80b3086a1384008809f07960ad42b180b30d8a055c5f0801110d62aa4205802b1b3610d427080010d5102ce15a856302ae004400082b1077e049c15a8563013f00040208b6c80fb0efc5b6406780fa2a3202dc379056d016600c822303bd014e1488643022a15cc202405190be076437f404f8c2201fc1e280c701d5011e003846280470b5c2ce4019830600641558001030205c40238273004604e400c817704460dfc68484bd0d2e0acc09b804f13b21242027c1fd0336067c68b805b19aa1ae2023c01903020acc0008259108a1f5c0798826804705dc00c834b008e008c07882f08047011c09b8139044603bc464801902ee0d2c1c881bf03a60624011817107ea33f404f804f04b20acc2f2837b09e202cc61284eb077e117a027c01903123482023c0190696000409b8139044603bc4648177037e075c0c480230566105422c80471a1212ec25e84bf154210bc305837b034e19342a6848a808f04e411180ef00320d2c0df81d7030206240b8827306f60db41fa850308d633f42108c65013e068a011c019056604dc09c822300021e6422e817301dd006600c803d02e20004023804f08ba116c028806f18b6008c1d34051826e04e4456889f110a22bc45986c304420e3420e88b1116a23240cf8490809f00640b88137027206040bb845d08b603240ba804f00a5011e0b88137027206040bb8051008e032434c804f84e60d841974047809e006401e8001008e329c3ff889d115218dc558404780a2013c00c845b08ba0604327803d02e204dc09c822300021b2c1c58caf008e12ec2608531119d011e02384bd0712047c1aa869a808f1b2c02388cf00ce0db4653819f0cad011e36583d5008e0dcc00e864d033e0db2028c04f0032116c22e81770c9e00f40b881370a0a1d3c32d85311b4a32bc02c80510aea048202ccc1d02e9014634f80010b06329c1b388df0cad013e32785f30033013c065801902ee05d4423815d0482000402887e90ffe22042ec87c9018e06340da8787067a) (ReplayFast.packedGroup 6 0x3bc01bc05301e900be00886c501ee003401b802f0c3a1a0c320819480a717742ef8c9d07aa00fc31480f100de0acc04c8383003a1e8c2bb861d01ee1bf40298b80807f01bc314803f0566028404c877c807f177c30e810704b615dc03b83cd020603cc01f8261085503ce08383d50c82190c085845b01e60602085c103020e177c30e825b0aee018403b80f70bba1b141cd82610049041e2ee85df0e0a3274081c3cd017903de2ee85df01ee327438280f481ef197c1ea40f380de0dbc0f48ca680f30e4c03c40e78bbe0482072c01101e5038e00c8a0481c3006464640bb8d4a02ea06dc0110a1503560088252817f006446c409b8022312204ac011012901f600883510d92312203dc393022d01e6229812e80bf07f407b40598d8a0a1a02bc0111821013e0ad898c802f1da418b817b009e015c3be80170802152a02bc059002e013c00c88d9000a14d4042801904462cbc53781ad02c616c418582c500ad0166111801911ce0ba4262862101c2013c002877d002e06b40b1808507f2015e00884cd159227fc0878c070d9e1962027c77d0aea0064027805711b201f425e895080af33d4027c77d0aea0acc2d8883d009e011c26e8c2705ea00446de83691471013e2d8857500320acc11188d914de239c0cd807d03ee101c2a488c5026e050a00bc0170032078c023804e804716cc06a40178b620acc011807b008e1b1c3be85750032088c0ee819b033223540aa80e30022099c2bf845f15a205341f3807d002e001401c404f8b62008e1598023067a050c02c40238046006411182b306aa067402781dc804700640f186cf0022000c0a7872310f200641228223035a058c185802307022bfc0728b42809709b407640498922118a01fc4610f32117a015cc010c5e1bc2013c619031900462d58073079a06c42d58d9b0096004426b85a68023039c0d880110cee012c2d58d9b0b5e0124020802703ea31f402f817c804f00442d5804b09fe05e2008c1b101ce012c024869d0d2a16ac6cd8a9b00561174013816502ee00fc02b86811536012c00885ab027e03f449b823102f1015e2d5867b00b60534354403f80821ba40fe81f506da31f4139817f0cf604fc271800f020e2c0a013c5ab15520aac01384e3066e05d406e80f4804f0aac0d880410056039c22e8a9b0096012434e86950e12009c01f83750d0100fe0d8867b01ce0eb40088a9b005618342b280570aa22c345d68d07020613bc48740278082022c0138b6c80572a6c0d880e7002216ac020809b005601e45b6402b8b56039c04d8a9b0362012c0248d9b1552010401584e3065a00fc05f816504b2176c692800f059605e410182eb0c16111c58140bf8556017e2d5833709c61a5402f402b8056010454d801114ba00ac00888471536250a015c0410b56039c04d8a9b0362012c0248d9b155200ac2d585511026211410a8743015e047a015c2730556092c06d802a809316ac020863d09621284024404b8362012c2d5853d05ba1a942588d9b0082257405f8b6b002203f452e8943108d02fe2d580410e6602fa008c1b10b5601044c687330ea2004402580bf831609ca008c0e70362263408582630232150405f8c470926004208cc5ab036201044c6873302ca042c14f81788217039c020875105dd0296502808a80bf16ac0398d9b00be0f7c55480f502ca042c06e87530732150a04cc099093a187431483cb00da31ac2b880f48133187431283b70796029404c81190bd201c41b941198bba046463685e08133117409f83bf1596080409887971216129c361878d194e278c04c8567036604f43ad40a588ba04fc31284df0bbe117405281450f2d02961ad80a50489067e653879681732c346838bac8127125462380b9092d00962198092803f007c0124197908a05740c9c53b104d02e60378d2a809f01cc00382af06ee02a417a804e80ff02e403f4095817202520c7c0b9067502ce05c80b2813b02e404e405b8172016a027c0b9009d03f605c80fc816302e4058410b8172042a0c6c0b91049026e05c809a81f702e407d40f7817203da0c5c0b9054101c605c8070831302e41084187817208d20c1c0b90dd9028e05c80a282b702e40ad41818172195a0bec0b90b9905e605c86b882ef02e42ae4175817216fa0b9c0b907ad05c605c82a6809302e4024416f81720bea0b5c0b9102905a605c8a92826302e40984167817236c20b2c0b9056d057e05c87e282bb02e43eb415981721f3209ac0b90fb5048e05c87e0823f02e43ea410181721f7a07ac0b9082502965dd80a50d05034e35f8c9913e103265b684b90246034a055c0b900ba02ac3f240338066032201dc187007502f605c8410816f031408040a188120312023ccc101420134023800703aa073c15a80b70d5604d205bc0470b5603d436382af03b2001c1598c49015202dc0a9845908e102de15a808b009d011e159886d056a011c05e8075023e0e045b6404787021b3c05085b1056a02f403a82730b5603d443882b30d8e0abc19e8047185e325428884eb0c82154c3d180b70812101c41e86af011615ba05bcca7183d011e36780a10b620ad405e807504e62a4c2d586c7055e02dc33086f702a6309402340a1856621b203fc35d00fe18446148235014225e2029c5ab067a014c19f415382a601d4065414f899e132c58241378b56))) (q (q (ReplayFast.packedGroup 6 0x333c2b38001055e295c36182210016000415782b3015202b44f182f500d6090400383eb09521e1c39a8003112e30fc04840038b0a001441e86cf000616ac30684af0f421c8411c83bf1621001e00582f500d60904003881301161614002883d00020abc367859f0b660acc00185b10b5604e400e860d05ee241c25784fd0f4217fc3908631077e08e458680c30cb1001e1108001055e001c0078567015e295a007c78d1959002e00283cd1079001e0ac8ca719d627b419e815f003e048a002c28900030abc1598409107a00040028867105604d401280c710ca03ac0b5804d000e022c03f4007808e0abc2d980170032088c0a980e3011e01ac0a886670ded001600580050002278c6538007008e057a003c33d0002204c0af804d000d002e67c8005102601343618001081220f415782b3001620d406389e305ea263c07d87630152038a005c047013a001c03f801701c5001e17a812b0149001615782150d8612a43c6856702ba02bc47c88268003193c20485b1055e0acc2d58001000a001c136804d04c200844c6802314ba0614055891d07fa028c64381f6800f0004204883d0b620acc2d58007131a003a003c64f00020014003800b08120412007c64f00461bec4bb400b800a000432784090566005c4c6802317760d6c5314007881220f42d886cf0b3e16ac003845b062e00dc05b8495093a035c00c800f00722fca002c0010c9e102441e85b10b3e0acc2d5804b00160cf400d8369000a0f5437e849d018612542308bc10239006e204804b000220f42d885b3056616ac1fc8005000e0ca43d58187010a0bd45f080b6800b300403f4001800a013400d833d08122f640058001002e1912005c409107a0abc1598ca7105604d410b87f4800b002c3278409107a16c41598023000a1274698821a8037002c36782b30006161400d8023000a193c24e88130c9e29d45338a4b05fe0d140744023902633ac0b5401b88122f64026800b0812167c17488e703c6003c0028407010e1ce2007c0170195002e2048cf480070acc43680028013007c5dd40038b6216ac0048003151a0e045d940038012000c41e803f00d616c4022800b0be200b44bb400b801216c42d5803100cd00262d8803f0b560024001883d17ae002c00185b10b560e0c1c2810d097e003c5ea8431017611dc011400b80c61b6446940098d9e16c40228585007e000c03585f10012002c1c4883d0dfa1df45ce8a170086006c1668b0f0b661a3c6658b3b0e2e14e416a82370212193c141849507ba11ec06c807908bd002e001803f00d616c402285f1015220f4006800b0dfa0b343be88f707fa0ccc367803910aa029a005c00900060e0a004c003007e01ac2d880450be220f425e84bf0012002c1c2800f0b66167c141400b8b62328437e40098b62011400180a900160e1405485b1008a002c001803f00d617c441e8bab0efa0ff42d88b9d142e010c00d85ab008a1b3c3478b0f09d62cec665808d0e2e1b446ce81110012165c499400b897a12ec001803f00d617c441e85b10b56002c006823d07ca0abc2ba83fd04ae16cc6ac803b0dfa13ac01c805f11ee0f54024403b8976002c12b8d5909ca2b1c22f4003877e000a00ec7f9019a1fc2001c409007e16c42d5801d0482013c159800316de018c01d83d102a611740718069067a03341578ca7105500ee02782b3007e007420485b10b562eb45b7806308fa23b42cf83d104021b3c15785b30046010403d83d50bf20fd401d81cb07c1013e01f801d048210242d885ab00c60f4402787dd02021f7406682af023d013e4c685b114e10106048880d094e092c3c38b07112d00fe1e685b10b5600fc6988062807f34c43be83fd01da0acc062807500ba16c45d68261016a326c23a80a3024a07fc0a3402d800620f4367898d00ea06b40b385b10b560e0414689c111a615bc02285b30b3e1ca40168933142e05b449082831755000e36785b1131a01d413982af056616ac1c080630812059c02381a1181a312c01184c500aa013c07c8002806f04a437e4035815e07ac573402f89260552012c025013a007c19e8b7f1026007c19e82b3069a211441c86bf032203f40db40258a5a1b140098025062618c42f6801f06a2117422b88410fe611740b784a70f161dec09f80130292110420c898d01fa0efc49b402588ba007c19e8025033e08042538ca70f1204d44108707015e06e2012c45d08ae004c36280db0116004401a814b0cfa190409d401f80261b1400f82f500820c4c186851f1126190c012845702750096009809d0d8a015a00fc0130022027a009c07700a601cc0178013007e187436285df004a007c2bb879904b600dc1cd806101ee01640fa827f080e154c4eb84ed0c1a0eb41df80b8803f014c2ef85dd0e0a31b4362869f004a03dc0088433005e00fc03780130c3a08b40c1825d0182016c19a8a37017a18a41b7860d08ae12240d583f7012e004418087470e3a026404089d70702007a04cc3bf1619020611c8b1b15d5009602980f5002200bc01f80f70bba177c3628c6b0c5215dc1ea86430132028401280810532340a050c7a301bd0266017803f00a618a430e80e702fa063a009c06f027e014c009869d0459004e017803f00de04fc18b80df01ee00443e185dd0bbe1b143418013195e1bdc63683d4805f177c11f861d005e) (ReplayFast.packedGroup 5 0x16001815d003633343c687a9003600143598848800b007c1a888128007006c0d680030516057407e819280070024423801b0d7e000c0028799067a00d40ae4005835a006c008813f000e1274002890b110a155457440078012211c0d6801b003e0cf407e80d30fe500160ae8215003612ac3c48767109202bc2aa83ef000a01c41e88006800720ec0048847035a000c41d8009108e085400d84ab0f261d64006815f1306007a006cceb1075000e00183428013008c41d89e305ea008c41d80250c1a085400d84ab0f261d640d6801119ae0cf41ce815d0de20b44004800f0b12255c099805d0cca347c0064025835a183424e8024804706b401140258bca03f44c683311515008e00d815d01fa0aac0c94017803620f428a80168043007c01e8bdb194d000600089ee802725fc18e827300660ba2006c11304e61a5435281570cc9002e155883a800f037400640018046008400480250dde247c00283fd00161d4c016845d08b2000401380070025009e33685008003009448f80210012008c00283fd0ea6059c68882c5004e1b340188011000100b60118021004a00140138031123e00241fe875302ce05a43668d11002200b426d82c511c61954000c4eb000100b600f839c804b008c6888025010611640178019044618bc2384025804200941ce40218042001c016402186a201f4364822700221994068802102c213dc0ed80bf0c2900b600883511a1e10cc03e86c9044e10940b081e080471cfc04a8c708027004c070846280032ebc6388011000a0ff40108001189a014441d869519f2247c010800507fa2ebc63880090ea6002c07281f301aa0044018868501fe124c23885d508b2022c064402180220d44364807d0cca154a00ec28b00110006000818e803700044224017800202c200ac0010c59003e0008188801b00040bc400b800205c2004c00102c9001e000800d001603d41fe80730012001c0368013079a003c06f82db06fa033c231400f8002003400580f507fa0fe40398009000e19e40b28c1305520bbc63f873f01120b6c059400d800e004c08a400b800e19ac1b98535097a004c2f34009800219ac33c8009013603d41fe80730026001c32f868f00160aac0ae87dd032d002e00081730312049c22c85a08013004c69585350cf2024c1f38497001a005405f81410116046c5b0400780020fec07a4005800203d2001c33d00110006159883b0016001441e8001055e0acc00189e305ea01ac120845d000e088c00c802a800f0884003811f020230fc39b800e800f088400785670fba295a001c00b00020abc66787370006047c0808c3f048201ac17a89e28007)) (q (ReplayFast.packedGroup 2 0x50c3f989b50bfe092c4ac81f30406001c00481db002604b429680651079002600d815d199a1e243b380a9002a0fc2003c05d057a00a2002c2f50c1a27cc378801904460a74132802a80030074145800300361afc0028847138a1e1c3c687350f52204c0ae80170526359413a80151a22000441c863b1085) (ReplayFast.packedGroup 1 0x882702ba000c19e83430015000e00088270016006c0ae8ccd0f261d643c685670002209c00188130d7e0dbc1a1821d05ea0014423801f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23651 : (runProg 6 (evenMask 217) (s23651,get4 s23651 0) p23651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h34 h44 h84 h86 h88 h90 h102 h104 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u38 := (R (R (R (R (R Z5331 u22 22) u26 26) u86 86) u90 90) u102 102)
  have u42 := (R (R (R (R (R Z5333 u22 22) u26 26) u86 86) u90 90) u106 106)
  have u48 := (R (R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90) u112 112)
  have u46 := (R u48 (R u42 (R u38 Z2359 38) 42) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4966 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z6810,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u104 Z2010 104),(R u127 Z3056 127)⟩,⟨⟨(R u84 Z186 84),(R (R Z5420 u26 26) u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z7023 u46 46),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2338,Z3226⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z6108,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1416 u20 20) u26 26),Z7242,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,(R u113 Z2632 113),Z3418⟩,⟨⟨(R u108 Z606 108),Z6444,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1754,(R (R Z7693 u34 34) u46 46),Z1754,Z1754⟩,(R u127 Z2852 127),Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5104 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z6862,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u42 Z2090 42),(R u108 Z3107 108)⟩,⟨⟨(R u65 Z237 65),(R (R Z5532 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z7052,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3255 127)⟩,⟨⟨(R u65 Z446 65),Z6158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z7291,Z1470,Z1470⟩,Z2678,Z3496⟩,⟨⟨(R u79 Z656 79),(R (R Z6556 u34 34) u46 46),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,(R Z7740 u34 34),Z1809,Z1809⟩,Z2896,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,Z6899,Z917,Z917⟩,(R (R Z2212 u44 44) u47 47),(R u127 Z3153 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5956,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,Z7120,Z1273,Z1273⟩,(R u113 Z2530 113),(R u63 Z3273 63)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6220 u46 46),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1504,(R Z7568 u34 34),Z1504,Z1504⟩,(R u113 Z2732 113),Z3575⟩,⟨⟨Z704,Z6624,Z704,Z704⟩,⟨(R u104 Z1856 104),Z7796,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u49 Z2932 49),Z3880⟩⟩,⟨⟨⟨Z148,(R (R Z5368 u22 22) u86 86),Z148,Z148⟩,⟨(R u88 (R u84 Z1002 84) 88),Z6979,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R (R u108 (R Z2290 u106 106) 108) u112 112),Z3210⟩,⟨⟨Z353,Z6032,Z353,Z353⟩,⟨Z1371,Z7150,Z1371,Z1371⟩,(R u113 Z2573 113),Z3335⟩,⟨⟨Z562,(R Z6280 u46 46),Z562,Z562⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7627 u46 46),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2802 u86 86) u102 102),Z3649⟩,⟨⟨Z721,Z6728,Z721,Z721⟩,(R (R Z1918 u97 97) u102 102),(R Z3012 u106 106),(R (R Z4797 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4974 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z754 79),Z6828,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u104 Z2062 104),(R u127 Z3063 127)⟩,⟨⟨(R u1 Z195 1),Z5446,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),(R Z7031 u46 46),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2342,(R u63 Z3234 63)⟩,⟨⟨Z406,(R Z6130 u34 34),Z406,Z406⟩,⟨Z1427,(R Z7249 u34 34),Z1427,Z1427⟩,(R u113 Z2636 113),Z3458⟩,⟨⟨(R u108 Z611 108),(R Z6480 u46 46),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1762 u97 97) u106 106),Z7703,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2870,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5314 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),Z6881,(R u79 Z789 79),(R u79 Z789 79)⟩,(R Z2109 u33 33),(R u108 Z3113 108)⟩,⟨⟨Z247,(R (R Z5539 u26 26) u90 90),Z247,Z247⟩,⟨Z1181,(R Z7097 u34 34),Z1181,Z1181⟩,(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R u127 Z3259 127)⟩,⟨⟨(R u65 Z452 65),Z6164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R Z7353 u34 34),Z1481,Z1481⟩,(R u84 Z2691 84),Z3505⟩,⟨⟨(R u79 Z660 79),(R Z6566 u34 34),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1815 u97 97),(R (R Z7755 u34 34) u46 46),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u88 Z2900 88),Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z941 u17 17) u20 20),Z6911,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u108 Z2219 108),(R u127 Z3165 127)⟩,⟨⟨(R u15 Z309 15),Z5966,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7129 u34 34),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2541,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z519 15),Z6242,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z7591 u34 34),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u113 Z2743 113),Z3591⟩,⟨⟨Z708,(R Z6660 u46 46),Z708,Z708⟩,⟨Z1860,Z7807,Z1860,Z1860⟩,(R u113 Z2947 113),Z3886⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5377 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z6991,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R (R u108 (R Z2294 u106 106) 108) u112 112),Z3214⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6052,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,(R Z7168 u46 46),Z1387,Z1387⟩,(R u113 Z2577 113),Z3355⟩,⟨⟨Z576,Z6290,Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7644 u34 34),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2806,Z3680⟩,⟨⟨(R u15 Z728 15),Z6737,(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z1923 u97 97),(R (R Z3016 u90 90) u106 106),(R (R Z4815 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5073 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z6840 u34 34),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u104 (R Z2079 u102 102) 104),Z3082⟩,⟨⟨(R u1 Z211 1),(R (R Z5510 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1150 u24 24),Z7036,(R Z1150 u24 24),(R Z1150 u24 24)⟩,Z2347,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u1 Z415 1),Z6136,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1437 84),(R Z7255 u34 34),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2653,Z3464⟩,⟨⟨(R u15 Z621 15),(R Z6520 u46 46),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1787 u33 33),Z7720,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R (R Z2884 u24 24) u40 40),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5321 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z6889,Z864,Z864⟩,(R (R Z2134 u97 97) u106 106),Z3119⟩,⟨⟨(R Z268 u22 22),(R (R Z5565 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z7105,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u49 Z2511 49),Z3264⟩,⟨⟨(R u42 Z472 42),Z6176,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1493,Z7386,Z1493,Z1493⟩,Z2700,Z3522⟩,⟨⟨Z682,(R Z6588 u46 46),Z682,Z682⟩,⟨(R u104 Z1845 104),(R (R Z7765 u34 34) u46 46),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u104 (R u88 Z2904 88) 104),Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5346 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),Z6931,(R u84 Z951 84),(R u84 Z951 84)⟩,Z2231,Z3192⟩,⟨⟨(R u79 Z331 79),Z5996,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,Z7137,Z1343,Z1343⟩,(R u49 Z2546 49),Z3317⟩,⟨⟨(R u79 Z543 79),(R Z6254 u34 34),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1542,(R Z7596 u34 34),Z1542,Z1542⟩,Z2753,Z3614⟩,⟨⟨Z713,Z6710,Z713,Z713⟩,⟨Z1871,Z7817,Z1871,Z1871⟩,(R u113 Z2956 113),Z4740⟩⟩,⟨⟨⟨Z172,(R (R Z5391 u22 22) u86 86),Z172,Z172⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z6998 u34 34),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R (R Z2318 u46 46) u47 47),Z3218⟩,⟨⟨Z380,Z6068,Z380,Z380⟩,⟨Z1392,Z7216,Z1392,Z1392⟩,(R u49 Z2596 49),Z3373⟩,⟨⟨(R Z588 u44 44),Z6316,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1629,(R Z7650 u34 34),Z1629,Z1629⟩,(R u127 Z2834 127),Z3686⟩,⟨⟨(R u79 Z742 79),(R Z6744 u46 46),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R (R u38 (R Z1950 u34 34) 38) u40 40) u46 46),(R u63 Z3023 63),(R (R Z4937 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5080 u22 22) u86 86),Z35,Z35⟩,⟨(R u15 Z764 15),(R Z6846 u34 34),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2083,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z226 65),(R (R Z5519 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),Z7044,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2397 u106 106) u112 112),(R u127 Z3251 127)⟩,⟨⟨(R u65 Z434 65),Z6146,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1443 u90 90),Z7269,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R Z2670 u20 20),Z3489⟩,⟨⟨(R u79 Z645 79),(R Z6540 u34 34),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1796,(R Z7735 u34 34),Z1796,Z1796⟩,(R u88 Z2889 88),Z3774⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),Z87,Z87⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z6893,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,(R (R (R u42 (R Z2162 u34 34) 42) u44 44) u46 46),(R u63 Z3137 63)⟩,⟨⟨(R Z295 u102 102),Z5752,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R Z7114 u46 46),Z1235,Z1235⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u63 Z3269 63)⟩,⟨⟨Z496,Z6200,Z496,Z496⟩,⟨Z1497,(R Z7444 u34 34),Z1497,Z1497⟩,(R u49 Z2707 49),Z3542⟩,⟨⟨(R Z696 u46 46),Z6600,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u104 Z1851 104),Z7773,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u49 Z2921 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5361 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z6961 u34 34),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u108 Z2277 108),(R Z3201 u46 46)⟩,⟨⟨(R u79 Z343 79),Z6024,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z7144,Z1364,Z1364⟩,(R u113 Z2569 113),Z3324⟩,⟨⟨(R u79 Z551 79),Z6264,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z7606,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z2781,Z3619⟩,⟨⟨Z717,Z6716,Z717,Z717⟩,⟨Z1887,(R Z7851 u46 46),Z1887,Z1887⟩,(R u42 Z2977 42),(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5410 u22 22) u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1046 u17 17) u22 22),Z7008,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2328,Z3222⟩,⟨⟨(R u88 Z391 88),Z6096,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R Z7223 u46 46),Z1401,Z1401⟩,(R u113 Z2621 113),Z3395⟩,⟨⟨(R u108 Z600 108),Z6416,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u88 Z1646 88),Z7686,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u127 Z2846 127),Z3718⟩,⟨⟨(R u79 Z746 79),(R Z6754 u34 34),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u104 Z2004 104),(R u127 Z3045 127),(R (R Z4944 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4967 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z6812,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u104 Z2013 104),(R u127 Z3057 127)⟩,⟨⟨(R u84 Z187 84),(R (R Z5423 u26 26) u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1071 u81 81) u86 86),Z7024,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2339,Z3227⟩,⟨⟨(R u104 Z397 104),Z6112,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z7244 u46 46),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,(R u113 Z2633 113),Z3434⟩,⟨⟨(R u108 Z607 108),(R Z6454 u34 34),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R Z7694 u34 34),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,Z2855,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5112 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z785 79),(R Z6870 u46 46),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2095,Z3108⟩,⟨⟨(R u65 Z238 65),(R (R Z5534 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),(R Z7058 u34 34),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3256 127)⟩,⟨⟨(R u65 Z447 65),Z6160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z7292,Z1478,Z1478⟩,(R u84 Z2682 84),Z3498⟩,⟨⟨(R u79 Z657 79),(R Z6558 u34 34),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1812 u97 97),(R (R Z7744 u34 34) u46 46),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u104 Z2897 104),Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,Z6900,Z934,Z934⟩,(R (R Z2214 u44 44) u47 47),(R u127 Z3154 127)⟩,⟨⟨(R u15 Z302 15),Z5958,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,Z7125,Z1274,Z1274⟩,(R u113 Z2531 113),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6228,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1510,(R Z7578 u34 34),Z1510,Z1510⟩,(R u113 Z2733 113),Z3578⟩,⟨⟨Z705,Z6625,Z705,Z705⟩,⟨(R u104 Z1857 104),(R Z7804 u46 46),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2940 113),Z3881⟩⟩,⟨⟨⟨Z150,(R (R Z5370 u22 22) u86 86),Z150,Z150⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z6982 u34 34),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3211⟩,⟨⟨Z354,Z6036,Z354,Z354⟩,⟨Z1381,Z7151,Z1381,Z1381⟩,(R u113 Z2574 113),Z3341⟩,⟨⟨Z565,Z6282,Z565,Z565⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7633 u34 34),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2803 u86 86) u102 102),Z3651⟩,⟨⟨Z722,Z6730,Z722,Z722⟩,(R (R Z1919 u97 97) u102 102),(R Z3013 u90 90),(R (R Z4798 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4976 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z6829 u34 34),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u104 Z2063 104),Z3068⟩,⟨⟨(R u1 Z199 1),Z5482,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1129,(R Z7033 u46 46),Z1129,Z1129⟩,Z2343,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z408 1),(R Z6132 u34 34),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1428 84),(R Z7251 u34 34),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2645,Z3460⟩,⟨⟨Z612,Z6488,Z612,Z612⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z7704,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,(R Z2880 u40 40),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5316 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z790 79),Z6882,(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z2130 u97 97) u106 106),(R u108 Z3114 108)⟩,⟨⟨(R u38 Z251 38),(R (R Z5540 u26 26) u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z7098,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u127 Z3260 127)⟩,⟨⟨Z455,Z6168,Z455,Z455⟩,⟨Z1490,(R Z7356 u34 34),Z1490,Z1490⟩,(R u84 Z2692 84),Z3506⟩,⟨⟨Z669,(R Z6568 u34 34),Z669,Z669⟩,⟨(R Z1817 u97 97),(R Z7756 u34 34),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u104 (R u88 Z2901 88) 104),Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5341 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z948 84),(R Z6913 u46 46),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u108 Z2223 108),(R u127 Z3166 127)⟩,⟨⟨(R u15 Z314 15),Z5968,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7133 u34 34) u46 46),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 Z2542 49),(R u127 Z3295 127)⟩,⟨⟨(R u15 Z525 15),Z6244,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1529,(R (R Z7593 u34 34) u46 46),Z1529,Z1529⟩,(R u113 Z2744 113),Z3601⟩,⟨⟨Z710,Z6668,Z710,Z710⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z7812 u46 46),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,(R u113 Z2952 113),Z4733⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5379 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z6992 u34 34),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,Z2295,Z3215⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6056,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,Z7170,Z1388,Z1388⟩,Z2593,Z3357⟩,⟨⟨Z577,Z6292,Z577,Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7646 u34 34),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2814 63),Z3682⟩,⟨⟨(R u15 Z732 15),(R Z6738 u34 34),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u38 Z1934 38),(R (R Z3017 u90 90) u106 106),(R (R Z4825 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R Z6842 u34 34),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R u104 (R Z2080 u102 102) 104) u112 112),Z3086⟩,⟨⟨(R u1 Z213 1),(R (R Z5515 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z7040,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2384,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z421 1),Z6137,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u84 Z1438 84),(R Z7256 u34 34),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2655,Z3465⟩,⟨⟨(R u15 Z622 15),(R Z6534 u34 34),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u33 33),Z7721,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R (R Z2885 u24 24) u40 40),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5325 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z6890,(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,(R Z2135 u97 97),Z3124⟩,⟨⟨Z275,(R (R Z5576 u26 26) u90 90),Z275,Z275⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z7108 u34 34),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R u49 Z2514 49),(R u63 Z3266 63)⟩,⟨⟨(R u42 Z474 42),Z6184,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1494,Z7396,Z1494,Z1494⟩,(R u49 Z2701 49),Z3525⟩,⟨⟨Z688,Z6596,Z688,Z688⟩,⟨(R u108 Z1846 108),(R Z7766 u34 34),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u104 (R u88 Z2905 88) 104),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5349 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z952 84),Z6937,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2235,Z3195⟩,⟨⟨(R u79 Z335 79),Z6000,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1344,(R Z7141 u46 46),Z1344,Z1344⟩,(R u49 Z2548 49),Z3318⟩,⟨⟨(R u79 Z544 79),(R Z6256 u34 34),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z7597,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u38 Z2756 38),Z3615⟩,⟨⟨Z714,Z6712,Z714,Z714⟩,⟨(R u38 Z1873 38),(R Z7838 u46 46),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2958 113),(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5392 u22 22) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1020 84),(R Z7000 u34 34),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R (R Z2319 u46 46) u47 47),Z3219⟩,⟨⟨(R u88 Z382 88),Z6072,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,(R Z7217 u34 34),Z1393,Z1393⟩,(R u49 Z2597 49),Z3375⟩,⟨⟨(R Z590 u44 44),(R Z6409 u34 34),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1630 u24 24),(R Z7651 u34 34),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2837 127),Z3688⟩,⟨⟨(R u79 Z743 79),Z6745,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1977,(R u63 Z3024 63),(R (R (R (R Z4938 u22 22) u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5086 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z6847 u34 34),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R u42 Z2084 42),Z3099⟩,⟨⟨(R u65 Z227 65),(R (R Z5520 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),Z7045,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R (R Z2398 u102 102) u112 112),(R u127 Z3252 127)⟩,⟨⟨(R u65 Z437 65),Z6148,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z7271,Z1447,Z1447⟩,(R Z2671 u20 20),Z3491⟩,⟨⟨(R u79 Z646 79),(R Z6546 u34 34),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1797,(R (R Z7737 u34 34) u46 46),Z1797,Z1797⟩,(R u104 Z2891 104),Z3793⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90),Z88,Z88⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6895,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,Z2189,(R u63 Z3140 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5837,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1247,Z7116,Z1247,Z1247⟩,(R u113 Z2525 113),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z506 u90 90),Z6204,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1499,(R Z7450 u34 34),Z1499,Z1499⟩,(R u49 Z2719 49),Z3553⟩,⟨⟨(R Z697 u46 46),Z6608,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u108 Z1852 108),Z7775,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u49 Z2926 49),Z3868⟩⟩,⟨⟨⟨Z139,(R (R Z5363 u22 22) u86 86),Z139,Z139⟩,⟨(R u84 Z998 84),Z6970,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u108 Z2278 108),(R Z3203 u46 46)⟩,⟨⟨(R u79 Z344 79),Z6025,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z7146,Z1366,Z1366⟩,(R u113 Z2570 113),Z3325⟩,⟨⟨(R u79 Z555 79),Z6270,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z7609,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,Z2790,Z3620⟩,⟨⟨Z718,Z6719,Z718,Z718⟩,⟨(R Z1897 u33 33),Z7852,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R Z2987 u26 26),(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5417 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1048 u17 17) u22 22),Z7010,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2329,Z3223⟩,⟨⟨(R u104 Z392 104),Z6100,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1404,(R Z7228 u34 34),Z1404,Z1404⟩,(R u113 Z2622 113),Z3397⟩,⟨⟨(R u108 Z601 108),Z6426,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u88 Z1647 88),Z7687,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u127 Z2847 127),Z3719⟩,⟨⟨(R u79 Z747 79),Z6763,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u104 Z2006 104),(R u127 Z3049 127),(R (R Z4949 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4968 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z6814 u46 46),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2019,(R u127 Z3061 127)⟩,⟨⟨Z189,(R (R Z5430 u26 26) u90 90),Z189,Z189⟩,⟨(R (R Z1072 u81 81) u86 86),Z7025,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2340,Z3228⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z6124,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u84 Z1425 84),Z7246,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u113 Z2634 113),Z3437⟩,⟨⟨(R u108 Z609 108),(R Z6456 u34 34),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R Z7695 u34 34),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,Z2859,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5114 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z6872,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2096,(R u108 Z3109 108)⟩,⟨⟨(R u65 Z239 65),(R (R Z5536 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z7066,Z1167,Z1167⟩,(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z449 65),Z6161,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R Z7322 u34 34),Z1479,Z1479⟩,Z2684,Z3500⟩,⟨⟨(R u79 Z658 79),(R Z6560 u34 34),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1813 u97 97),(R Z7745 u34 34),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u88 Z2898 88),Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z6905,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,(R u108 Z2217 108),(R u127 Z3162 127)⟩,⟨⟨(R u15 Z305 15),Z5960,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z7126,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2534 113),(R u127 Z3291 127)⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z6232,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1516,(R Z7588 u34 34),Z1516,Z1516⟩,(R u113 Z2738 113),Z3579⟩,⟨⟨Z706,Z6626,Z706,Z706⟩,⟨(R u108 Z1858 108),Z7805,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2943 113),Z3884⟩⟩,⟨⟨⟨Z159,(R (R Z5371 u22 22) u86 86),Z159,Z159⟩,⟨(R u84 Z1004 84),Z6986,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 (R Z2292 u106 106) 108),Z3212⟩,⟨⟨Z364,Z6038,Z364,Z364⟩,⟨Z1382,Z7161,Z1382,Z1382⟩,(R u113 Z2575 113),Z3351⟩,⟨⟨Z567,Z6286,Z567,Z567⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7641,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2804 u86 86) u102 102),Z3661⟩,⟨⟨Z723,Z6731,Z723,Z723⟩,(R (R Z1920 u97 97) u102 102),(R (R Z3014 u90 90) u106 106),(R (R Z4813 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4977 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R Z6835 u46 46),Z758,Z758⟩,(R (R u104 (R Z2077 u102 102) 104) u112 112),Z3071⟩,⟨⟨(R u1 Z200 1),Z5483,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,Z7034,Z1141,Z1141⟩,Z2344,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z411 1),Z6133,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u84 Z1429 84),(R (R Z7253 u34 34) u46 46),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2647,Z3462⟩,⟨⟨Z618,(R Z6494 u34 34),Z618,Z618⟩,⟨Z1770,Z7706,Z1770,Z1770⟩,(R (R Z2882 u24 24) u40 40),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5317 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),Z6883,(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R Z2131 u97 97) u106 106),(R u108 Z3116 108)⟩,⟨⟨(R u38 Z260 38),(R (R Z5541 u26 26) u90 90),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z7099,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u127 Z3261 127)⟩,⟨⟨Z459,Z6170,Z459,Z459⟩,⟨Z1491,(R Z7359 u34 34),Z1491,Z1491⟩,(R u84 Z2693 84),Z3517⟩,⟨⟨Z671,Z6572,Z671,Z671⟩,⟨Z1818,(R (R Z7763 u34 34) u46 46),Z1818,Z1818⟩,(R u104 Z2902 104),Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5342 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z949 84),Z6914,(R u84 Z949 84),(R u84 Z949 84)⟩,(R u108 Z2224 108),Z3175⟩,⟨⟨(R u15 Z320 15),(R Z5990 u34 34),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),(R Z7134 u34 34),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2543 49),(R u127 Z3297 127)⟩,⟨⟨(R u15 Z531 15),Z6246,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,(R Z7594 u34 34),Z1530,Z1530⟩,(R u113 Z2745 113),Z3602⟩,⟨⟨Z711,(R Z6696 u46 46),Z711,Z711⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z7814 u46 46),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u113 Z2953 113),(R (R Z4735 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5380 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z6995 u34 34),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,Z2312,Z3216⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6062 u34 34),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,Z7171,Z1389,Z1389⟩,Z2594,Z3359⟩,⟨⟨Z579,(R Z6310 u34 34),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7648 u34 34) u46 46),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2815 63),Z3683⟩,⟨⟨(R u15 Z735 15),Z6739,(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R (R u38 (R Z1946 u34 34) 38) u40 40) u46 46),Z3018,(R (R Z4907 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5077 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z6844 u34 34) u46 46),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R (R u104 Z2081 104) u112 112),Z3089⟩,⟨⟨(R u65 Z221 65),(R (R Z5516 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z7042,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R (R Z2395 u102 102) u106 106) u112 112),(R u127 Z3249 127)⟩,⟨⟨(R u1 Z424 1),Z6138,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1439,Z7264,Z1439,Z1439⟩,Z2664,Z3467⟩,⟨⟨(R u15 Z630 15),(R Z6536 u34 34),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1789 u33 33),(R Z7727 u46 46),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2886,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5326 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R Z6891 u34 34),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,(R u42 Z2146 42),(R u63 Z3127 63)⟩,⟨⟨Z284,(R (R Z5580 u26 26) u90 90),Z284,Z284⟩,⟨(R u88 (R u84 Z1227 84) 88),Z7110,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u49 Z2515 49),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z480 u26 26),(R Z6194 u34 34),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1495,(R Z7413 u34 34),Z1495,Z1495⟩,(R u49 Z2705 49),Z3536⟩,⟨⟨(R Z694 u46 46),Z6597,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1848,(R Z7767 u34 34),Z1848,Z1848⟩,Z2912,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5350 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z953 84),Z6943,(R u84 Z953 84),(R u84 Z953 84)⟩,Z2241,(R Z3198 u46 46)⟩,⟨⟨(R u79 Z340 79),Z6008,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1345,Z7142,Z1345,Z1345⟩,(R u49 Z2550 49),Z3319⟩,⟨⟨(R u79 Z545 79),Z6258,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z7599,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u38 Z2767 38),Z3616⟩,⟨⟨Z715,Z6713,Z715,Z715⟩,⟨(R u38 Z1875 38),Z7840,(R u38 Z1875 38),(R u38 Z1875 38)⟩,Z2961,(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5395 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1023,(R Z7005 u46 46),Z1023,Z1023⟩,Z2326,Z3220⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6080,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1394,Z7219,Z1394,Z1394⟩,(R u49 Z2598 49),Z3378⟩,⟨⟨Z593,(R Z6410 u34 34),Z593,Z593⟩,⟨(R Z1631 u24 24),Z7659,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2840 127),Z3697⟩,⟨⟨(R u79 Z744 79),Z6746,(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2001 u40 40) u47 47),(R u63 Z3025 63),(R (R Z4941 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5088 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z6855,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u42 Z2086 42),(R u108 Z3100 108)⟩,⟨⟨(R u65 Z232 65),(R (R Z5521 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z7050,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R (R Z2400 u102 102) u106 106) u112 112),(R u127 Z3253 127)⟩,⟨⟨(R u65 Z440 65),(R Z6156 u46 46),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z7281,Z1452,Z1452⟩,(R Z2672 u20 20),Z3493⟩,⟨⟨(R u79 Z647 79),(R Z6548 u34 34),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1798,(R Z7738 u34 34),Z1798,Z1798⟩,(R u88 Z2892 88),Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5330 u22 22) u26 26) u86 86) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z906 84),(R Z6897 u46 46),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2203,(R u127 Z3151 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5868,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z7118 u34 34),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 Z2526 113),(R u63 Z3271 63)⟩,⟨⟨(R Z507 u106 106),Z6210,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1500,Z7477,Z1500,Z1500⟩,(R u113 Z2727 113),Z3557⟩,⟨⟨Z702,(R Z6616 u46 46),Z702,Z702⟩,⟨(R u108 Z1853 108),(R Z7793 u46 46),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u49 Z2927 49),Z3874⟩⟩,⟨⟨⟨Z141,(R (R Z5365 u22 22) u86 86),Z141,Z141⟩,⟨(R u84 Z999 84),(R Z6972 u34 34),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u108 Z2288 108),Z3208⟩,⟨⟨(R u79 Z346 79),Z6026,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R Z7148 u46 46),Z1369,Z1369⟩,(R u113 Z2571 113),Z3327⟩,⟨⟨(R u79 Z556 79),Z6272,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,Z7620,Z1553,Z1553⟩,(R Z2800 u102 102),Z3642⟩,⟨⟨Z719,(R Z6721 u34 34),Z719,Z719⟩,Z1911,Z2992,(R (R Z4789 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5418 u26 26) u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1063,Z7013,Z1063,Z1063⟩,Z2330,Z3224⟩,⟨⟨(R u88 Z393 88),Z6104,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1413,Z7237,Z1413,Z1413⟩,(R u113 Z2623 113),Z3399⟩,⟨⟨Z602,Z6428,Z602,Z602⟩,⟨(R u88 Z1649 88),(R Z7688 u34 34),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u127 Z2849 127),Z3724⟩,⟨⟨(R u79 Z748 79),(R Z6783 u34 34),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u104 Z2007 104),(R u127 Z3050 127),(R (R Z4951 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4973 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z6819 u34 34),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2029,(R u127 Z3062 127)⟩,⟨⟨Z194,Z5435,Z194,Z194⟩,⟨(R (R Z1074 u81 81) u86 86),Z7026,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2341,Z3229⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z6128,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1426,(R Z7248 u34 34),Z1426,Z1426⟩,(R u113 Z2635 113),Z3452⟩,⟨⟨(R u108 Z610 108),Z6464,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z7701 u46 46),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2860,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z787 79),(R Z6880 u46 46),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2099,(R u108 Z3111 108)⟩,⟨⟨Z244,(R (R Z5537 u26 26) u90 90),Z244,Z244⟩,⟨Z1171,Z7080,Z1171,Z1171⟩,(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R u127 Z3258 127)⟩,⟨⟨(R u65 Z450 65),Z6162,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R Z7333 u34 34),Z1480,Z1480⟩,(R u84 Z2688 84),Z3503⟩,⟨⟨(R u79 Z659 79),(R Z6564 u34 34),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1814 u97 97),(R Z7747 u34 34),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u104 Z2899 104),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6907 u34 34),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u108 Z2218 108),(R u127 Z3164 127)⟩,⟨⟨(R u15 Z308 15),Z5964,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z7128 u34 34),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u127 Z3292 127)⟩,⟨⟨(R u15 Z518 15),Z6234,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z7589 u34 34),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u113 Z2739 113),Z3585⟩,⟨⟨Z707,Z6628,Z707,Z707⟩,⟨(R u108 Z1859 108),Z7806,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u113 Z2946 113),Z3885⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5372 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z6988 u46 46),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,(R (R u108 Z2293 108) u112 112),Z3213⟩,⟨⟨(R Z375 u40 40),Z6040,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1383,(R Z7167 u46 46),Z1383,Z1383⟩,(R u113 Z2576 113),Z3352⟩,⟨⟨Z568,Z6288,Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7643 u34 34),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2805 u86 86) u102 102),Z3672⟩,⟨⟨(R u15 Z726 15),Z6736,(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z1922 u97 97) u102 102),(R (R Z3015 u90 90) u106 106),(R (R Z4814 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z6837,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R u104 (R Z2078 u102 102) 104) u112 112),Z3073⟩,⟨⟨(R u1 Z201 1),(R (R Z5509 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1142,Z7035,Z1142,Z1142⟩,Z2345,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z414 1),Z6134,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z7254 u34 34),Z1430,Z1430⟩,Z2652,Z3463⟩,⟨⟨(R u15 Z620 15),Z6504,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1774,Z7711,Z1774,Z1774⟩,(R (R Z2883 u24 24) u40 40),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5319 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z810 u112 112),Z6884,(R Z810 u112 112),(R Z810 u112 112)⟩,(R (R Z2133 u97 97) u106 106),(R u108 Z3117 108)⟩,⟨⟨(R u38 Z262 38),(R (R Z5550 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z7104,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u49 Z2509 49),(R u127 Z3263 127)⟩,⟨⟨(R u42 Z463 42),Z6172,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1492,(R Z7361 u34 34),Z1492,Z1492⟩,Z2694,Z3521⟩,⟨⟨Z676,Z6580,Z676,Z676⟩,⟨Z1828,(R (R Z7764 u34 34) u46 46),Z1828,Z1828⟩,(R u88 Z2903 88),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5344 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z950 84),Z6916,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u108 Z2225 108),Z3177⟩,⟨⟨(R u79 Z328 79),(R Z5992 u34 34),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R Z7135 u34 34),Z1341,Z1341⟩,(R u49 Z2545 49),(R Z3316 u112 112)⟩,⟨⟨(R u79 Z539 79),Z6250,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1536,(R Z7595 u34 34),Z1536,Z1536⟩,Z2750,Z3613⟩,⟨⟨Z712,(R Z6700 u46 46),Z712,Z712⟩,⟨(R u108 Z1864 108),Z7816,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u113 Z2955 113),(R (R Z4737 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5381 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z6997 u34 34) u46 46),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,Z2313,Z3217⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z6064 u34 34),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,Z7172,Z1390,Z1390⟩,(R u49 Z2595 49),Z3372⟩,⟨⟨(R Z587 u44 44),(R Z6312 u34 34),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1606,(R Z7649 u34 34),Z1606,Z1606⟩,(R u63 Z2826 63),Z3684⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6740,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R (R (R u38 Z1948 38) u40 40) u46 46),(R u63 Z3019 63),Z4910⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5078 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z763 15),(R Z6845 u34 34),(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z3092 u44 44)⟩,⟨⟨(R u65 Z225 65),(R (R Z5518 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,(R Z7043 u34 34),Z1155,Z1155⟩,(R (R (R Z2396 u102 102) u106 106) u112 112),(R u127 Z3250 127)⟩,⟨⟨(R u1 Z426 1),Z6140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1440 84),Z7266,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2669 u20 20),Z3488⟩,⟨⟨(R u15 Z634 15),(R Z6538 u34 34),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1791 u33 33),Z7730,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u104 Z2888 104),Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z6892,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,(R (R (R u42 Z2159 42) u44 44) u46 46),(R u63 Z3128 63)⟩,⟨⟨(R Z294 u86 86),Z5652,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z7112,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u49 Z2518 49),(R u63 Z3268 63)⟩,⟨⟨Z486,(R Z6196 u34 34),Z486,Z486⟩,⟨Z1496,(R Z7424 u34 34),Z1496,Z1496⟩,(R u49 Z2706 49),Z3540⟩,⟨⟨(R Z695 u46 46),Z6598,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z7768 u34 34),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u49 Z2920 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5353 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z969 u81 81),Z6945,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u108 Z2276 108),(R Z3200 u46 46)⟩,⟨⟨(R u79 Z341 79),(R Z6016 u46 46),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1349,Z7143,Z1349,Z1349⟩,(R u113 Z2568 113),Z3320⟩,⟨⟨(R u79 Z550 79),Z6260,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1549 u90 90),(R Z7601 u46 46),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R Z2775 u22 22),Z3618⟩,⟨⟨Z716,Z6714,Z716,Z716⟩,⟨Z1885,(R Z7849 u46 46),Z1885,Z1885⟩,Z2965,(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z178,(R (R Z5406 u22 22) u86 86),Z178,Z178⟩,⟨(R (R Z1045 u17 17) u22 22),Z7006,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,Z2327,Z3221⟩,⟨⟨Z390,(R Z6088 u46 46),Z390,Z390⟩,⟨Z1400,Z7221,Z1400,Z1400⟩,(R u49 Z2610 49),Z3392⟩,⟨⟨(R u108 Z595 108),(R Z6412 u34 34),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u88 Z1643 88),Z7664,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u127 Z2841 127),Z3710⟩,⟨⟨(R u79 Z745 79),Z6747,(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2002 u40 40) u47 47),(R u63 Z3037 63),(R (R Z4942 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5102 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z6860,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u42 Z2089 42),(R u108 Z3105 108)⟩,⟨⟨(R u65 Z233 65),(R (R Z5531 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z7051,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3254 127)⟩,⟨⟨(R u65 Z441 65),Z6157,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z7287 u46 46),Z1464,Z1464⟩,(R Z2673 u20 20),Z3495⟩,⟨⟨(R u79 Z648 79),(R (R Z6554 u34 34) u46 46),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R Z7739 u34 34),Z1808,Z1808⟩,(R u104 (R u88 Z2895 88) 104),Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z6898,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,Z2204,(R u127 Z3152 127)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5882,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1260 u17 17) u26 26),Z7119,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2527 113),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6212,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1503,Z7487,Z1503,Z1503⟩,(R u113 Z2731 113),Z3559⟩,⟨⟨Z703,Z6618,Z703,Z703⟩,⟨(R u108 (R u104 Z1855 104) 108),Z7795,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u49 Z2929 49),Z3875⟩⟩,⟨⟨⟨Z146,(R (R Z5367 u22 22) u86 86),Z146,Z146⟩,⟨(R u88 (R u84 Z1001 84) 88),Z6973,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R (R u108 (R Z2289 u106 106) 108) u112 112),Z3209⟩,⟨⟨Z349,Z6028,Z349,Z349⟩,⟨Z1370,Z7149,Z1370,Z1370⟩,(R u113 Z2572 113),Z3328⟩,⟨⟨(R u79 Z557 79),(R Z6278 u46 46),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7621,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2801 u86 86),Z3644⟩,⟨⟨Z720,(R Z6727 u46 46),Z720,Z720⟩,Z1912,Z3002,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨Z185,(R (R Z5419 u26 26) u90 90),Z185,Z185⟩,⟨Z1065,Z7015,Z1065,Z1065⟩,Z2331,Z3225⟩,⟨⟨(R u104 Z394 104),Z6106,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z7238 u34 34),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,(R u113 Z2624 113),Z3417⟩,⟨⟨(R u108 Z604 108),(R Z6436 u46 46),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1655,(R Z7689 u34 34),Z1655,Z1655⟩,(R u127 Z2850 127),Z3733⟩,⟨⟨(R u79 Z749 79),(R Z6808 u34 34),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u104 Z2009 104),(R u127 Z3051 127),(R (R Z4952 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23651 ok23651)
