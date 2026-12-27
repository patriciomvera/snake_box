import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 1098976173398360114) (lf 57349)) (node (lf 778255) (lf 927825092565123096) (lf 778255) (lf 778255)) (node (lf 16174932169) (lf 9298239982621621616704) (lf 16174932169) (lf 16174932169)) (node (lf 7852679251) (lf 1098987168514957382) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 3375485) (lf 120958896373852) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1116978477548535836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14362935448) (lf 1135024762163822678) (lf 14362935448) (lf 14362935448)) (node (lf 8389615731) (lf 1098976173398310920) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 8855139796094808195088) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 9150666020136072118318) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1004418175020449804) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 909830488217698316) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 6420169582758764707864) (lf 1946378259) (lf 1946378259)) (node (lf 47834057990151) (lf 9298023804341949300790) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 882810542271004722) (lf 15906726091) (lf 15906726091)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 873778601320824964) (lf 3424599) (lf 9003074055346641010738) (lf 873778601320824964)) (node (lf 1318945) (lf 1134990677303361560) (lf 1318945) (lf 1318945)) (node (lf 63228026216531) (lf 8043744296414825070664) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 1062972121699680338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5167620109) (lf 702645107102547992) (lf 990899677141106756) (lf 5167620109)) (node (lf 1466419) (lf 1080949679992864796) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 14966128703) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 129754989428744) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 1080943082922737680) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557187741) (lf 105558217064500) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 103364025901076) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 909804097522712588) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 7084333434206809341976) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 981884780768084022) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 122609640030264) (lf 8389533805) (lf 8389533805)) (node (lf 3326251) (lf 103365501861926) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 108858631045176) (lf 1543577607)) (node (lf 12953329809) (lf 864776894657495068) (lf 12953329809) (lf 12953329809)) (node (lf 51132995625029) (lf 117654187327564) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754148) (lf 1099008066416705644) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 136347495530531) (lf 1098999263142936668) (lf 5301985295)) (node (lf 31339638579221) (lf 7600878309163263246382) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398294605) (lf 111057050353672) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245757) (lf 6567707499954620760076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85772108734610) (lf 7379562399781945344016) (lf 85772108734610) (lf 85772108734610)) (node (lf 1564847) (lf 6443073588) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1062930883168428052) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 990873288056291348) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 819738700165857304) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233316286277107722) (lf 9150666026733141884986) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 120958896300124) (lf 7584211047) (lf 7584211047)) (node (lf 3359031) (lf 129754989428774) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 909834889485434948) (lf 9740205138888510980100)) (node (lf 102816082649227) (lf 7379562406379015110684) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038389123694614) (lf 981897974907617358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 945837291111350280) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 684626313297985552) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 104465887019158) (lf 900815589428756526) (lf 104465887019158) (lf 104465887019158)) (node (lf 105181121531399715726983244) (lf 1004400582834143244) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445872513900345000124) (lf 765688906225369100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159239) (lf 79171280273424) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 138546787385396) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 105014769418282) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 945837291111645204) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939732) (lf 8043645190834743672856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 51132458639373) (lf 8855365002464456196160) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 107764958167108) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 1062942977796014122) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3359055) (lf 7305793456577180106802) (lf 548869)) (node (lf 1319055) (lf 981868287690965016) (lf 1319055) (lf 1319055)) (node (lf 13826064528) (lf 981894675969966152) (lf 13826064528) (lf 13826064528)) (node (lf 7718199347) (lf 1004423676739420234) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 3473789) (lf 134153036005480) (lf 13624369291)) (node (lf 131403384971407) (lf 927827291588378652) (lf 131403384971407) (lf 131403384971407)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 111055640920072) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161191059) (lf 6715398548333900709904) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 100060658843700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457348640) (lf 76972794044428) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 1062952875548573708) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 7379400274593406222360) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 100062001201206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 105015306682418) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 8707773011286746021908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 120958896275512) (lf 4630585349)) (node (lf 6509830173) (lf 783712100559470620) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222141603906) (lf 9298239987019668127816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 122610311299164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 79174300680324) (lf 85767007526940) (lf 1098986069003403332) (lf 79174300680324)) (node (lf 92484965266054652776169490) (lf 9298239962830412316700) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003407855771) (lf 81370235961352) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 1062957271447273480) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 46731190509573) (lf 819734302119346192) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565801365660) (lf 981890277923356724) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 9002956940865608237068) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237069837) (lf 783709904489005080) (lf 51129237069837) (lf 51129237069837)) (node (lf 13490512069) (lf 9150666024534118629430) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 14966128696) (lf 8389501005) (lf 8389501005)) (node (lf 3457325) (lf 882803388063301670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 1062960569982206008) (lf 4764852231)) (node (lf 417827) (lf 85768349843484) (lf 417827) (lf 417827)) (node (lf 46734814781461) (lf 136347495694412) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 882782497342062600) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 119852807913507) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530132) (lf 837765193840148526) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398229021) (lf 120952655151112) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719085) (lf 7453151215494289850380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 7896071233846752313360) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 113256140750900) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 12818251814) (lf 2007269) (lf 2007269)) (node (lf 3285391) (lf 846770198366470164) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 8855256894083166552088) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 9150485886046581620800) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 129755191410796) (lf 7449731119) (lf 7449731119)) (node (lf 3277113) (lf 1062957271447273510) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3539313) (lf 1062957276816310340) (lf 1138699)) (node (lf 128655344099466) (lf 864776896805077020) (lf 128655344099466) (lf 128655344099466)) (node (lf 16577650887) (lf 117654187327572) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 1098959680723648520) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 8855121781696298680336) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 8043708253324154880046) (lf 35737953558581) (lf 35737953558581)) (node (lf 105181121517887267174711324) (lf 122604942196748) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056891) (lf 7231925394598193938444) (lf 1056891) (lf 1056891))) (node (node (lf 1253401) (lf 1080943082922999824) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 7084387493895012302902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004680) (lf 1004410480452206634) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490065) (lf 1098959680723943444) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 9298023787849274884120) (lf 270363) (lf 270363)) (node (lf 12249124504285601103884) (lf 1080969471202066496) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657386792662171752) (lf 1062972120760156228) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227973) (lf 1098981674580869162) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 882803390479368242) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1134990677303263256) (lf 1269903) (lf 1269903)) (node (lf 16107765904) (lf 1135017065582264392) (lf 16107765904) (lf 16107765904)) (node (lf 16443662515) (lf 1062972121162809418) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 3383707) (lf 9002902928456405270596) (lf 1140957195)) (node (lf 1974447) (lf 85768350105628) (lf 1974447) (lf 1974447)) (node (lf 51133398212635) (lf 9298276037806919712880) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 129749620293640) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 837748699420852240) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1116992771199516724) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 1098983321835044876) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 7748515293456293724172) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 7895909108658213191704) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 927841585239539766) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1062972119552196658) (lf 1941613) (lf 1941613)) (node (lf 3473695) (lf 9002956945263654748180) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 891820483057057848) (lf 10000375941)) (node (lf 4362346513) (lf 7600842270470639566876) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222074355730) (lf 113256140750924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676543674628493180980) (lf 129755190755432) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 6442876963) (lf 990902975675990090) (lf 1171471)) (node (lf 102816619585683) (lf 95662612316206) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 4228317192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 990907372917112840) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371656237074) (lf 9150404794865009737744) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138551351550108) (lf 1135012667535654964) (lf 138551351550108) (lf 138551351550108)) (node (lf 1089999768121016514) (lf 1004413777510744084) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050865) (lf 1062926485121990668) (lf 17249050865) (lf 17249050865))) (node (node (lf 10477894764999764770828) (lf 819738698689445912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 864793389479493690) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 134148203733048) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440943) (lf 120952453529638) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 1098993765584617528) (lf 13355901063)) (node (lf 10846928735012479320070) (lf 7084369465202851627036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 64327672045589) (lf 1135043453861691468) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 76972793364488) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 131948912312355) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508531) (lf 864786791067549742) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555767837) (lf 129749620613128) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 8707529812508821061644) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838675991) (lf 9150449830861283524624) (lf 5838675991) (lf 5838675991)) (node (lf 1153027620231151776) (lf 136347495596084) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986815079) (lf 107758515421222) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 7748434233061047418900) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 837753098675372056) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058124478159274122) (lf 963875879145537600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 801734195918815274) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885804043) (lf 3375481) (lf 1098987173346967622) (lf 2885804043)) (node (lf 20133543978) (lf 900805692481929244) (lf 20133543978) (lf 20133543978)) (node (lf 135804116164759) (lf 1135026961187029076) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926621024313) (lf 103365501861896) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1204243) (lf 702640710196887568) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 963865983540953134) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 882782499154460684) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 891789696731381772) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 8855401004873196158992) (lf 31337759285257) (lf 31337759285257)) (node (lf 125357748953282) (lf 864791189114060854) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449976939) (lf 122606955855914) (lf 7449976939) (lf 7449976939)) (node (lf 3293461) (lf 1062952876085444628) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 963853888912982040) (lf 778273) (lf 778273)) (node (lf 12322920488879339913230) (lf 8855401031261475225664) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 909835982755938374) (lf 16175194349) (lf 16175194349)) (node (lf 3162439) (lf 891806191687614506) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 9002956961756329164850) (lf 1597573)) (node (lf 1564823) (lf 981868288093667352) (lf 1564823) (lf 1564823)) (node (lf 47834460741651) (lf 109957605916744) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 3506559) (lf 9002920942854914785348) (lf 1946296333)) (node (lf 1974465) (lf 963856088607408156) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357895706) (lf 122608700391487) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 111063291478024) (lf 16846315739) (lf 16846315739))) (node (node (lf 29138736029715) (lf 927820693310439440) (lf 29138736029715) (lf 29138736029715)) (node (lf 9224227824150620029098) (lf 102261024309300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843843) (lf 1004396185324437524) (lf 843843) (lf 843843)) (node (lf 9445859000902036996286) (lf 9002893890470824935436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 9150287705672744402968) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 1116992771199762486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501035) (lf 107764957872184) (lf 8389501035) (lf 8389501035)) (node (lf 3211559) (lf 1062930883168501780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 107759119401016) (lf 13221666949)) (node (lf 10805813393) (lf 9150368772665060474908) (lf 10805813393) (lf 10805813393)) (node (lf 981902380672499858) (lf 131948912214092) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 134148204068959) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 105558217089088) (lf 990907373722501202) (lf 5301739535)) (node (lf 133053390700723) (lf 95663954493486) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555817045) (lf 107758515421192) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675347548) (lf 129749620686856) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86321931657363) (lf 837748701971038224) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 1135017065582231604) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 81367618863124) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164980977407000588) (lf 83569326587928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 50033081278475) (lf 102261024522298) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554371817700) (lf 107764756766788) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162419) (lf 108864268189734) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271621) (lf 3211631) (lf 129749620686904) (lf 13745036271621)) (node (lf 3959808043) (lf 9150404801462079504412) (lf 3959808043) (lf 3959808043)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 81367618715656) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143082815497) (lf 684626311687372816) (lf 18143082815497) (lf 18143082815497)) (node (lf 93694038668630720082395158) (lf 9150449847353957941294) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556749) (lf 666609717040283660) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664395965) (lf 882782497342275596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893319) (lf 9150485859658302554128) (lf 10268893319) (lf 10268893319)) (node (lf 680003) (lf 119853210615860) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 122609640030246) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 9002812830075578630164) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730837) (lf 864774696439644184) (lf 121508719730837) (lf 121508719730837)) (node (lf 59929625469003) (lf 1116998268757835840) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 945863680263340100) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 882798990016839722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033517067) (lf 3506553) (lf 990907379359645778) (lf 5033517067)) (node (lf 1433647) (lf 85767544733724) (lf 1433647) (lf 1433647)) (node (lf 14430052505) (lf 1135039055815114836) (lf 14430052505) (lf 14430052505)) (node (lf 16712130805) (lf 97860293378056) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570207763) (lf 702640711807500304) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1135002771931168814) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 909407) (lf 76972793724940) (lf 909407) (lf 909407))) (node (node (lf 10268893333) (lf 1134986279256850448) (lf 10268893333) (lf 10268893333)) (node (lf 125357547602052) (lf 8043645207327418089526) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266891) (lf 122607492333618) (lf 8255266891) (lf 8255266891)) (node (lf 3473689) (lf 7748515297854340235284) (lf 3473689) (lf 3473689))) (node (node (lf 188431) (lf 1116976278525280280) (lf 188431) (lf 188431)) (node (lf 16040714439) (lf 1080969471202164800) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 990900776048754758) (lf 17248952557) (lf 17248952557)) (node (lf 3342663) (lf 909824986230226994) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 882808893003563058) (lf 90117)) (node (lf 86441664369572614215221262) (lf 9150512885654113337368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893181585) (lf 9298276011418640646208) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 945866978798223434) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 3391869) (lf 1062970470955843676) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1134992876326453276) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16644751512) (lf 9298239994716249522262) (lf 16644751512) (lf 16644751512)) (node (lf 8389615723) (lf 12616925192) (lf 8389615723) (lf 8389615723))) (node (node (lf 10134659219) (lf 9150287701274697891856) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 9298239972726016966702) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 990868890211549196) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 945859285236727820) (lf 2105567) (lf 2105567))) (node (node (lf 1946378251) (lf 702645108243398680) (lf 1946378251) (lf 1946378251)) (node (lf 56630687883271) (lf 9150485880549023481910) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726059) (lf 882803389875388466) (lf 15906726059) (lf 15906726059)) (node (lf 3440925) (lf 8117459186528457113620) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3473751) (lf 107764756545592) (lf 1089541)) (node (lf 2214830105) (lf 9150666008041444212760) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 963880277863219272) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 1099000918718709842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000833945388945089052676) (lf 963853888912646168) (lf 8707854102468317904964) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 1116978477548699676) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 105012755791880) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 134153036005384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46731190542357) (lf 1116971880478572560) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472891) (lf 927847081589604404) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 122608164175892) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 8707773006888699510796) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 783709903146827800) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 9298140897932261146678) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 120959097602104) (lf 7584194637) (lf 7584194637)) (node (lf 3375405) (lf 990885382684229670) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1062958370958917688) (lf 2617319431)) (node (lf 864779649611399312) (lf 85767007666204) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 64327672045651) (lf 119853210615884) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105316) (lf 666609712007053320) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956875) (lf 138546787221539) (lf 9003074078436385194076) (lf 9731956875)) (node (lf 64325255864371) (lf 819750796135940142) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 122609103093768) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 666609714423037964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83572884127876) (lf 864770298393133072) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 131948912148532) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1062972117538930708) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1098959680723795988) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 7600878297068635340824) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291233317385788735498) (lf 9298239979323086733370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 122610311987292) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 134153036005414) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 945863686504464452) (lf 9740205143286557491204)) (node (lf 102266259726474) (lf 864776895462899740) (lf 102266259726474) (lf 102266259726474)) (node (lf 14430134471) (lf 1080977167783559246) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 990873288056143880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971768328) (lf 684626313834856464) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135252682399922) (lf 95663149383726) (lf 135252682399922) (lf 135252682399922)) (node (lf 105180088500219139439820828) (lf 76970042261516) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445872513899808129212) (lf 9002776796880513089548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642887) (lf 1116971880478769168) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 1117024657037197364) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 122606955462698) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408145) (lf 990873288056438804) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615939724) (lf 864774697781821464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59928551661581) (lf 9150512907644345892928) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 107759119622212) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 1098971775351849002) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3408207) (lf 7453367409167124955186) (lf 155655)) (node (lf 1564833) (lf 83569326850072) (lf 1564833) (lf 1564833)) (node (lf 131955221397648) (lf 109957605851208) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577896691) (lf 111057654505546) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 3506557) (lf 1099008064067895404) (lf 13624500363)) (node (lf 1071961176664260750) (lf 8855364982673246896156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 1117024657037197408) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 115454224302088) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 783705505637187600) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 100061195714612) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 122604942589964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 1098981672567603212) (lf 2056415) (lf 2056415))) (node (node (lf 6107127827) (lf 702645109854011416) (lf 6107127827) (lf 6107127827)) (node (lf 98531217821732469624815622) (lf 1080963973643862070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 122607492726834) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 12617318456) (lf 1409392645)) (node (lf 2214797329) (lf 6862972507520915324956) (lf 2214797329) (lf 2214797329)) (node (lf 102157552558725185994768402) (lf 9298276015816687157320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389300) (lf 1062970465587028060) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85771571798154) (lf 95663149137955) (lf 9003074065242245660740) (lf 85771571798154)) (node (lf 92487031319406406334308386) (lf 9298275991627431346204) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003407790235) (lf 122605478772744) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 1098986069003108360) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46732801187861) (lf 819734302656217104) (lf 46732801187861) (lf 46732801187861)) (node (lf 138551351550138) (lf 105559559241780) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990887) (lf 891794096455729172) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 990868890815528972) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 8855220865286147522584) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490512069) (lf 9298276005921082507318) (lf 13490512069) (lf 13490512069)) (node (lf 110016824881924623630630988) (lf 129755190755384) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506477) (lf 1098976173398310950) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 1098989367538040888) (lf 4764917767)) (node (lf 1876101) (lf 1080949679992504348) (lf 1876101) (lf 1876101)) (node (lf 64327135158293) (lf 138546787385420) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 891789696731021320) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 6443139107) (lf 13892706443) (lf 13892706443)) (node (lf 1387172460663054356) (lf 837765194645454894) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 68725718605853) (lf 122610311200776) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 7748299120674179547148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1677910035) (lf 8043645186436697161744) (lf 1677910035) (lf 1677910035)) (node (lf 1441222253865320480) (lf 119852807913524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876165) (lf 14965735462) (lf 1876165) (lf 1876165)) (node (lf 3293443) (lf 765693307493105684) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 9150404799263056248856) (lf 103914654638229) (lf 103914654638229)) (node (lf 981897982089117834) (lf 9298059838636526469184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110620845065368920025317422) (lf 129757338894444) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359035) (lf 1098986069003108390) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812045835) (lf 3277173) (lf 1098986073835339844) (lf 1812045835)) (node (lf 1053944579064422538) (lf 8855301932278463594524) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14430036119) (lf 1135024762163740756) (lf 14430036119) (lf 14430036119)) (node (lf 66528440393833) (lf 3758407688) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805715085) (lf 9150269686876188377104) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 927837187193028654) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 103363489030156) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 9002812825677532119052) (lf 1056879) (lf 1056879))) (node (node (lf 13745439023113) (lf 1116971880478834704) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 837769592691966006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860044872) (lf 1004411579963850794) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522833) (lf 882808890990297108) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 900803493458673688) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 1116998268757901376) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 1098986074036666436) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260741) (lf 7305793452179133595690) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 8707746006181656166450) (lf 1106053)) (node (lf 1564827) (lf 8043744270026546003992) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 927851480038883400) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1098989367538212938) (lf 16577880275) (lf 16577880275))) (node (node (lf 42332338626571) (lf 3408255) (lf 8117477227315245695044) (lf 42332338626571)) (node (lf 12953444497) (lf 1080949679992766492) (lf 12953444497) (lf 12953444497)) (node (lf 67626072694859) (lf 122605479125012) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 134148203675656) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 864770297587728400) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 864793387331960884) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1098955282677751820) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 8117450174931155845132) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 8043483061248158040088) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 9150512902146787754038) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712141) (lf 1099000916571226162) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490079) (lf 990873288862040084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3244381) (lf 909834881834975288) (lf 1155205)) (node (lf 6509830161) (lf 783712102706954268) (lf 6509830161) (lf 6509830161)) (node (lf 120410953375891) (lf 117653516222540) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187076642734132) (lf 129749620686943) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140973579) (lf 6442999860) (lf 8707854105766852788298) (lf 1140973579)) (node (lf 133603213631667) (lf 927837185984856110) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 12818251784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 1098993765584617480) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 83418980840614172431630340) (lf 7084387473004291375120) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532543) (lf 109956263641140) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 945837291984273428) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1098955282677825548) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 864774695634239512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081294923) (lf 900822185156345914) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416036) (lf 134153237332024) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457327) (lf 129749620293670) (lf 3457327) (lf 3457327)))) (node (node (node (lf 108861718642823) (lf 3309929) (lf 120953259130936) (lf 108861718642823)) (node (lf 10847144907794593103878) (lf 819740899189112860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135043605) (lf 963883575726997582) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1062926485121237000) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 131948912312387) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 7600923345159537033262) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057741) (lf 129757338238984) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224522429) (lf 9002677717688710758412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838659603) (lf 9298023783451228373008) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 138546787287092) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 122608700391462) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 8117369114535909539860) (lf 3178761) (lf 3178761))) (node (node (lf 121508719763613) (lf 837753099212242968) (lf 121508719763613) (lf 121508719763613)) (node (lf 51132458688581) (lf 981890277923455040) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287)) (node (lf 3522875) (lf 846774597889441834) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033287691) (lf 3408249) (lf 990902981313134666) (lf 5033287691)) (node (lf 164933992267788) (lf 8043681221830785957916) (lf 164933992267788) (lf 164933992267788)) (node (lf 135804116066455) (lf 131948912312404) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515496) (lf 882798990016725000) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1543675923) (lf 6862891436130552741904) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 95663954755630) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553297944732) (lf 1004410478438940684) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007711) (lf 909804095509299212) (lf 1007711) (lf 1007711))) (node (node (lf 10330320810210796666888) (lf 981863890047156240) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 109964384813188) (lf 7600923349557583544374) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742795) (lf 1062942977796333610) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 1098981673104474132) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 981868287690899480) (lf 221207) (lf 221207)) (node (lf 13893198023) (lf 981890278326222912) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 1004413780866187334) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 9003001993354556440618) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 8707854092572713254962) (lf 1138823)) (node (lf 1826967) (lf 9298140881439586730008) (lf 1826967) (lf 1826967)) (node (lf 63228026200147) (lf 1080973869248577608) (lf 63228026200147) (lf 63228026200147)) (node (lf 16309182643) (lf 115455701016658) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 3539327) (lf 8117513256112264724548) (lf 42333143965709)) (node (lf 1974417) (lf 8855401011470265925660) (lf 1974417) (lf 1974417)) (node (lf 121510733439179) (lf 122609103093823) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 115461338054664) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074131) (lf 79170474770448) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029082) (lf 1080966172666970164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843811) (lf 1004400583371014164) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 891789699013197836) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 9297861658262689251352) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1135007169977679926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742797) (lf 107758515421240) (lf 7315742797) (lf 7315742797)) (node (lf 3260711) (lf 1098959680724336660) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3408225) (lf 1062957271447273528) (lf 1613957)) (node (lf 12953329821) (lf 9297942725255005323292) (lf 12953329821) (lf 12953329821)) (node (lf 1089988771729391762) (lf 136347495596108) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 134155384815720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239499) (lf 113254932774947) (lf 9003002015344788996178) (lf 3154239499)) (node (lf 133053122240658) (lf 1080959575597154350) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332555817037) (lf 122608700391432) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025498824900700) (lf 134148204068872) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86321931657349) (lf 8855274904083629555728) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581247) (lf 5637767220) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 105013293416468) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281792) (lf 103364025434132) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10478164982626875768844) (lf 1080947480969248792) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291233317385855918146) (lf 1080966172667281466) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554573168868) (lf 108864268394566) (lf 138554573168868) (lf 138554573168868)) (node (lf 3277107) (lf 115461338054694) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 134148204068920) (lf 40133315338245)) (node (lf 3154468875) (lf 837755298235498524) (lf 3154468875) (lf 3154468875)) (node (lf 12618104422856248672326) (lf 1117005965339295822) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 103364025286664) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 6715299469142098378768) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 9298023799943902789678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995575837) (lf 1004384090159480844) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104127525053) (lf 891789696731234316) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282175639) (lf 79170474967056) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 1117012562409111604) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 122610311200806) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 103364025581588) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730829) (lf 7600923333064909127704) (lf 121508719730829) (lf 121508719730829)) (node (lf 51132458688525) (lf 1135012667535753280) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1004418178778546244) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 945849385739550762) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3539321) (lf 115461338234962) (lf 9597722763)) (node (lf 25841409253391) (lf 981870486714155036) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868569) (lf 1135043453861691476) (lf 16711868569) (lf 16711868569)) (node (lf 17249018101) (lf 103366038798344) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570224147) (lf 7600761199080276983824) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023577) (lf 1080959575597514798) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 1004413776973873164) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1062926485121597452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805780629) (lf 9150666003643397701648) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 864791190456238134) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 105015978377266) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 8117450179329202356244) (lf 3490073) (lf 3490073))) (node (node (lf 516119) (lf 1134990677303197720) (lf 516119) (lf 516119)) (node (lf 13893165199) (lf 1116998268757999680) (lf 13893165199) (lf 13893165199)) (node (lf 1974509) (lf 108858631249990) (lf 1974509) (lf 1974509)) (node (lf 3162443) (lf 990889780730855474) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 1062952878098710578) (lf 155653)) (node (lf 1319067) (lf 9298086838244058185752) (lf 1319067) (lf 1319067)) (node (lf 16174882961) (lf 927851479636213832) (lf 16174882961) (lf 16174882961)) (node (lf 8255332435) (lf 1004418179181199434) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624270987) (lf 3416479) (lf 1098999267974873180) (lf 13624270987)) (node (lf 11745452175) (lf 927827290783072284) (lf 11745452175) (lf 11745452175)) (node (lf 136353804779672) (lf 1080983764853325914) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615707) (lf 107756703383560) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 9297861653864642740240) (lf 10403094675) (lf 10403094675)) (node (lf 11584834533905444192282) (lf 864791188308672564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 990895281510514700) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 6715317487938654404632) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 100061195894838) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 1004410480989077554) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 891794097059708948) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3490135) (lf 111063291478072) (lf 872488965)) (node (lf 2214830097) (lf 9298239960631389061144) (lf 2214830097) (lf 2214830097)) (node (lf 63227757748243) (lf 981894676372734024) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528305913909) (lf 120959097700444) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 702640716170477700) (lf 1080947480969109528) (lf 9003002007648207601732) (lf 702640716170477700)) (node (lf 32439150206995) (lf 1134992876326617116) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003407855819) (lf 76972189384712) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 945863679390810120) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 1134986279256490000) (lf 46732801155093) (lf 46732801155093)) (node (lf 139100906021021) (lf 105558753935412) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 882810540257738772) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 9002920912068589207564) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 7600842268271616311320) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 1116992771199860790) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429645) (lf 122610311200824) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391789) (lf 97860293378086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 1098987168514752568) (lf 4764803079)) (node (lf 319523) (lf 85767544537116) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 1135026961187029068) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 76969572139016) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 113255335444515) (lf 1099008059235991656) (lf 9731956871)) (node (lf 64324987412501) (lf 9150404811357684154414) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398294557) (lf 115455096930312) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180221) (lf 846758103201513484) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85771907383428) (lf 7600923328666862616592) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441187619047669792) (lf 136347495530548) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1941733) (lf 1099000914557960212) (lf 1941733) (lf 1941733)) (node (lf 3227907) (lf 6567806583544469602324) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 819738700702728216) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 900825483691229248) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 12819333224) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 891820483057057830) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 990899682778251332) (lf 9740205143287027277830)) (node (lf 128655344124075) (lf 864776895999770652) (lf 128655344124075) (lf 128655344124075)) (node (lf 16577650899) (lf 1117005965339394126) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 81370839941128) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 8043465042451602014224) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220161174) (lf 95663954690094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105181121531399715726983196) (lf 105012756152332) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9335178535360133824700) (lf 801717703244398604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429905047) (lf 927820694518611984) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 1135039055815114804) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044900) (lf 122608164356138) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440913) (lf 81370840236052) (lf 3440913) (lf 3440913))) (node (node (lf 8117414155484147122316) (lf 8855301930079440338968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59929625468941) (lf 981890277923520576) (lf 59929625468941) (lf 59929625468941)) (node (lf 70926084186217) (lf 122608700686404) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 882808892466692138) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 7748515314347014651954) (lf 155659)) (node (lf 1826977) (lf 1080947480969510936) (lf 1826977) (lf 1826977)) (node (lf 16107815056) (lf 1080973869248512072) (lf 16107815056) (lf 16107815056)) (node (lf 16846332147) (lf 122609103339594) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7748524331441874059332) (lf 7453250302387237781643)) (node (lf 1581231) (lf 963856087936303132) (lf 1581231) (lf 1581231)) (node (lf 51133398278171) (lf 1135039055815114848) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266907) (lf 120952453529608) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161207443) (lf 783705506442493968) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 100062001020980) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 1062926485121916940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 7305793435686459179020) (lf 2056383) (lf 2056383))) (node (node (lf 3959644171) (lf 7600761203478323494936) (lf 3959644171) (lf 3959644171)) (node (lf 118211393167559) (lf 1116992771199696950) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 8117513229723985657876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 129754989428792) (lf 4630618117)) (node (lf 4362346521) (lf 7084333436405832597532) (lf 4362346521) (lf 4362346521)) (node (lf 102158438002440724053245970) (lf 113255335444556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 1062972122370768988) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85771370446980) (lf 105557411659811) (lf 1062958370959196230) (lf 85771370446980)) (node (lf 92487031301390908245950482) (lf 819750793317351470) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 14965587976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 1062958370958917640) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 83417800140907063963435012) (lf 819734303461523472) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1135012671898730652) (lf 1080969471201902644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 1004411578487455764) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 8707854071681992327180) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129505521677) (lf 9150368770466037219352) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646791) (lf 864793388137316410) (lf 1646791) (lf 1646791)) (node (lf 139104396091627) (lf 129749620613176) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 12616925222) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 990907372917112888) (lf 4765048839)) (node (lf 1867908) (lf 1116978477548339228) (lf 1867908) (lf 1867908)) (node (lf 64327672045637) (lf 1117024657037197388) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896983) (lf 909804095508938760) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222791) (lf 6443139139) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 8855274920576303972398) (lf 1499191) (lf 1499191)) (node (lf 53332555767885) (lf 6980100104) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719037) (lf 8117234002149041668108) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910023) (lf 864770299735310352) (lf 1677910023) (lf 1677910023)) (node (lf 12953559201) (lf 6443139124) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 12819333158) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 846774596413046804) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 9297978751853001097240) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053955576127045770) (lf 927847081589702720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 134153237921908) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 1098993765584617510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885787659) (lf 3309941) (lf 108864268468294) (lf 2885787659)) (node (lf 7315218445) (lf 9150449837458353291292) (lf 7315218445) (lf 7315218445)) (node (lf 16577650839) (lf 119853210615892) (lf 16577650839) (lf 16577650839)) (node (lf 70926621122665) (lf 12616777736) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187981) (lf 9297843639466133225488) (lf 1187981) (lf 1187981)) (node (lf 66524279136309) (lf 9150512897748741242926) (lf 66524279136309) (lf 66524279136309)) (node (lf 16913244378) (lf 122608164110348) (lf 16913244378) (lf 16913244378)) (node (lf 1056863) (lf 103363488710668) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301641) (lf 1134986279256752144) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 9150422830154240180278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860028488) (lf 1004418177033715754) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195157) (lf 909830488754569236) (lf 3195157) (lf 3195157))) (node (node (lf 270351) (lf 900803494800850968) (lf 270351) (lf 270351)) (node (lf 43435743043599) (lf 1135012667535818816) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 1098986069003329604) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293509) (lf 7453367404769078444074) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 9002893911361545863218) (lf 1138821)) (node (lf 1826971) (lf 963853889584152600) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 8043708267617806041160) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1099000918181838922) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946263563) (lf 3441023) (lf 909834883848290372) (lf 1946263563)) (node (lf 16174669969) (lf 1116978477548601372) (lf 16174669969) (lf 16174669969)) (node (lf 50033349713947) (lf 14965792806) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 107764756545544) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 900799095143563280) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 102259682132020) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1099000914021089292) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 882782499758440460) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 702645111196188696) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 981884780365381686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194667) (lf 12819333176) (lf 7584194667) (lf 7584194667)) (node (lf 3522847) (lf 8707854076080038838292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 945863679390810168) (lf 13221601413)) (node (lf 6510092321) (lf 783712103512260636) (lf 6510092321) (lf 6510092321)) (node (lf 133605361344659) (lf 119852807913548) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 129757338239080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973575) (lf 837769590745808950) (lf 1062960569982451786) (lf 1140973575)) (node (lf 133603213598867) (lf 95663149187118) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 12819333128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 1062970465587003400) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 83418980840616371454885892) (lf 837748700628860944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516155) (lf 109956800512052) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 1004418175557320724) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 9003074034455920082956) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875818004) (lf 83567984410648) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 43435877294091) (lf 102260219150394) (lf 43435877294091) (lf 43435877294091)) (node (lf 131957302051044) (lf 134155384815672) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506479) (lf 134148203675686) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 1062970465587003448) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 819740899725983772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12544308438262509879316) (lf 981897974504915022) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 1098955282677071880) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 5756068777307456864272) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 864786791604420654) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555702301) (lf 134148203995144) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664527069) (lf 76969572352012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838921751) (lf 900799095412162576) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 117654187327540) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 122608834625574) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 801722104512135188) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 837753100017549336) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710789) (lf 105559559340096) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 7231925411090868355114) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885902347) (lf 3424633) (lf 111063291723850) (lf 2885902347)) (node (lf 164933992267788) (lf 900805693824106524) (lf 164933992267788) (lf 164933992267788)) (node (lf 9076798001593970114710) (lf 136347495694420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 891806189405683720) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 7084252365015470014480) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 1080959575597416494) (lf 35737953542169) (lf 35737953542169)) (node (lf 16913244316) (lf 891789698409218060) (lf 16913244316) (lf 16913244316)) (node (lf 974959) (lf 945832893065134092) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 1080943082923098128) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1026930679425286276) (lf 864791189650931766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 1099000916034355242) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 7305793440084505690132) (lf 3375385) (lf 3375385))) (node (node (lf 221199) (lf 83569326784536) (lf 221199) (lf 221199)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 1974511) (lf 945864779774967878) (lf 1974511) (lf 1974511)) (node (lf 3227975) (lf 103366038847538) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 9003001997752602951730) (lf 1204359)) (node (lf 1564815) (lf 1080947480969609240) (lf 1564815) (lf 1564815)) (node (lf 50033483997203) (lf 1117002666804412488) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 122609640210514) (lf 2007157) (lf 2007157))) (node (node (lf 5167521805) (lf 79171279937552) (lf 945863680867319876) (lf 5167521805)) (node (lf 16174817425) (lf 981870487116922908) (lf 16174817425) (lf 16174817425)) (node (lf 138003542139091) (lf 122609640030271) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 120958896275464) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465171) (lf 963849490866274320) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 1116994970222805044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 81368088772628) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 8707754992490189996044) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 783709901536215064) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 963870382258569270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 122608700391480) (lf 7584194661) (lf 7584194661)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1098986069003108408) (lf 1105927)) (node (lf 10805780625) (lf 819740897712701468) (lf 10805780625) (lf 10805780625)) (node (lf 1089990970752647314) (lf 138546787287116) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105330) (lf 1099008064269221996) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5301723147) (lf 5637767203) (lf 1098993765584797778) (lf 5301723147)) (node (lf 133053390676114) (lf 1116988373152989230) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725987057755) (lf 108858027065352) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 1099008059235991560) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 702645114753925252) (lf 9150422809263519252496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564859) (lf 117653516156980) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 81370840555540) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 882786895388786708) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1116976278525083672) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 1116994970223116346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 111063291650122) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 120958896275494) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 1099008059235991608) (lf 40133852274697)) (node (lf 7181033515) (lf 837755299040804892) (lf 7181033515) (lf 7181033515)) (node (lf 12618104422856248672278) (lf 1135020364117213262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 882786895388639240) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 6862873421732043227152) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 900815588086579246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 122604942049292) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 1062926485121449996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429659287) (lf 963849490866470928) (lf 14429659287) (lf 14429659287)) (node (lf 1630403) (lf 131948912312372) (lf 1630403) (lf 1630403)) (node (lf 135255904018630) (lf 14966128678) (lf 135255904018630) (lf 135255904018630)) (node (lf 3244301) (lf 882786895388934164) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 864774696976515096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59928551710733) (lf 927847081992372288) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 990899676537126980) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 990885382684344362) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 3187075) (lf 1062964973397704786) (lf 10403029131)) (node (lf 61026049777679) (lf 85768350040092) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711753881) (lf 981902372954128470) (lf 16711753881) (lf 16711753881)) (node (lf 140754200477940) (lf 882803388063301640) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422773267) (lf 702640712344371216) (lf 3422773267) (lf 3422773267)) (node (lf 11511056563710617616408) (lf 1116988373153349678) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778327) (lf 945860934504169484) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 1098955282677432332) (lf 2105595) (lf 2105595))) (node (node (lf 87971199107220) (lf 9298239956233342550032) (lf 87971199107220) (lf 87971199107220)) (node (lf 47834058006599) (lf 8855301946572114755638) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 122608164421682) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 882786897804951572) (lf 3522841) (lf 3522841))) (node (node (lf 778263) (lf 927825091759816728) (lf 778263) (lf 778263)) (node (lf 16040714383) (lf 1135012667535917120) (lf 16040714383) (lf 16040714383)) (node (lf 2105585) (lf 122608834904134) (lf 2105585) (lf 2105585)) (node (lf 3195211) (lf 97863514652722) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 1098981675117740082) (lf 286725)) (node (lf 1319063) (lf 963853888913047576) (lf 1319063) (lf 1319063)) (node (lf 16107815112) (lf 109956800544840) (lf 16107815112) (lf 16107815112)) (node (lf 8255332403) (lf 990902975072010314) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 3441021) (lf 129754989428840) (lf 11476885643)) (node (lf 16040452267) (lf 7896134290838605381660) (lf 16040452267) (lf 16040452267)) (node (lf 16644636824) (lf 1135026961187078234) (lf 16644636824) (lf 16644636824)) (node (lf 8389615675) (lf 108856349229064) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 783705503489703952) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 900819985864507444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585337444088922204) (lf 105012756545548) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 103363489103884) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 7084252369413516525592) (lf 6107144219) (lf 6107144219)) (node (lf 98530627489893313900199942) (lf 963870381587398710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 1004423675128807474) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 8117477200926966628372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 115461338054712) (lf 1409359877)) (node (lf 4362346525) (lf 9298275989428408090648) (lf 4362346525) (lf 4362346525)) (node (lf 63228026183699) (lf 1135017065582428232) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329169461) (lf 120953259155548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 702640716170477700) (lf 1080947480969371672) (lf 1062957271447568452) (lf 702640716170477700)) (node (lf 63225878437907) (lf 9150666010240467468316) (lf 63225878437907) (lf 63225878437907)) (node (lf 120410684874907) (lf 122604941836296) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 990899676335603720) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004465157) (lf 7084369458605781860368) (lf 29139004465157) (lf 29139004465157)) (node (lf 139101174472861) (lf 963875879145439284) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876163) (lf 882786897200971796) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 8117513225325939146764) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 783709903683698712) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 1135007169977778230) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501029) (lf 12818645048) (lf 8389501029) (lf 8389501029)) (node (lf 3440941) (lf 103366038798374) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 990902974870536248) (lf 2617368583)) (node (lf 352291) (lf 963856087936040988) (lf 352291) (lf 352291)) (node (lf 64327135158341) (lf 131948912312396) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147507) (lf 103363488350216) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892722831) (lf 113256140750883) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 7600896323561772761134) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605901) (lf 122609640030216) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067049149) (lf 7231790286609372577804) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85772108734596) (lf 864770298930003984) (lf 85772108734596) (lf 85772108734596)) (node (lf 1441222253865320504) (lf 138546787221556) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547845) (lf 122607492284454) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 765693304271880212) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730843) (lf 819738701508034584) (lf 121508719730843) (lf 121508719730843)) (node (lf 120410416439435) (lf 900825484228100160) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 14966816872) (lf 7449960527) (lf 7449960527)) (node (lf 3522871) (lf 945863679390810150) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205143287027277828) (lf 3506545) (lf 107764756840516) (lf 9740205143287027277828)) (node (lf 128654538793098) (lf 8043645193033766928412) (lf 128654538793098) (lf 128654538793098)) (node (lf 14430134423) (lf 981902372551442516) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 1062930883167813640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187983) (lf 684626314640162832) (lf 1187983) (lf 1187983)) (node (lf 135252682399894) (lf 7896134300734210031662) (lf 135252682399894) (lf 135252682399894)) (node (lf 105181121531399715726917660) (lf 76972189745164) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445872510601273245884) (lf 846774595876175884) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7896026202252887867526) (lf 79171280338960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926681115943860034904130) (lf 1135043453861691444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282160193960349040712) (lf 882810541734133802) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457297) (lf 1062930883168108564) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 9150449835259330035736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12249124504285601153036) (lf 105559559405632) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 1062957271447494724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 103365502369834) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3490127) (lf 8117450195821876772914) (lf 286739)) (node (lf 1269911) (lf 1116976278525345816) (lf 1269911) (lf 1269911)) (node (lf 131955221397648) (lf 1117002666804346952) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662547) (lf 1062960569982378058) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 3359103) (lf 8707755023276515573828) (lf 1155085)) (node (lf 1433745) (lf 981870486714220572) (lf 1433745) (lf 1433745)) (node (lf 67626206978123) (lf 1135043453861691488) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 6979780616) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 819734300642934800) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 1080963973643681844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337444088922144) (lf 1062972117002059788) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 7453367388276404027404) (lf 2023663) (lf 2023663))) (node (node (lf 6107127819) (lf 702645110390882328) (lf 6107127819) (lf 6107127819)) (node (lf 127007486189767) (lf 1135007169977614390) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 1062947375842844722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440927) (lf 945837292588253204) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 134153036005432) (lf 4630683653)) (node (lf 6509830169) (lf 783712102170083356) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 981897974504865868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 1099000919389798492) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771571798148) (lf 105557613084724) (lf 1098987168515031110) (lf 85771571798148)) (node (lf 92487031319405306755432466) (lf 864786790262145070) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 122606955347976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1098987168514752520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 83418980732527781374738436) (lf 8855256889685120040976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138551150198940) (lf 1116998268757737524) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 9003001976861882023948) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 9297942723055982067736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646789) (lf 864793388674187322) (lf 1646789) (lf 1646789)) (node (lf 139104396091621) (lf 129757338239032) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 107756703383590) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 1062964968028782648) (lf 13355835527)) (node (lf 56628540137479) (lf 1134992876326256668) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132995510293) (lf 1135039055815114828) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 990868890009567240) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706439) (lf 136347495596067) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 7379562416274619760686) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 14966128648) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 666609717644263436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691192343) (lf 8855301925681393827856) (lf 3691192343) (lf 3691192343)) (node (lf 17248559293) (lf 131948912214068) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 14966816806) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 7231925398996240449556) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 7084387477402337886232) (lf 103914654638221) (lf 103914654638221)) (node (lf 1053962173196812426) (lf 105558754033728) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 134155385405556) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 1062970465587003430) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033271307) (lf 3252619) (lf 1062958376327938118) (lf 5033271307)) (node (lf 20133003276) (lf 9298023790048298139676) (lf 20133003276) (lf 20133003276)) (node (lf 118211661586583) (lf 1117012562409111636) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 93462246801416) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319057) (lf 6420169578360718196752) (lf 1319057) (lf 1319057)) (node (lf 35737953558553) (lf 9298086850338686091310) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832844956) (lf 882810539720867852) (lf 14832844956) (lf 14832844956)) (node (lf 1007735) (lf 882782497342423052) (lf 1007735) (lf 1007735))) (node (node (lf 18143619751945) (lf 963849491537641488) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 1004423674591936554) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 103364025974804) (lf 3277077) (lf 3277077))) (node (node (lf 516129) (lf 83568521478168) (lf 516129) (lf 516129)) (node (lf 12322920488879339945998) (lf 963875879816708160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 1099000917779185732) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342661) (lf 882798992432857130) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 9002920932959310135346) (lf 1204357)) (node (lf 1237135) (lf 9298122867041077215256) (lf 1237135) (lf 1237135)) (node (lf 63227757764691) (lf 981894675970031688) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957189) (lf 3473791) (lf 8707773037675025088580) (lf 1140957189)) (node (lf 1581201) (lf 1134992876326518812) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357961242) (lf 14965792824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 108864268189704) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496403) (lf 79169937899536) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010609527555859234970) (lf 102260219002932) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 122605478920212) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 8707745985290935238668) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 8855139800492854706200) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 100062001266742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792478797) (lf 14966816824) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162407) (lf 9003001981259928535060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3318163) (lf 990899676335603768) (lf 1220741)) (node (lf 10805813401) (lf 8855220867485170778140) (lf 10805813401) (lf 10805813401)) (node (lf 1089990970954113218) (lf 6443139148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 134153237332072) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 105558217064483) (lf 9003074068540780544074) (lf 3154255887)) (node (lf 102266796662930) (lf 981880382318608430) (lf 102266796662930) (lf 102266796662930)) (node (lf 1810525) (lf 107764957872136) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 1098999263142838280) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 83418980840616371656237060) (lf 837748701165731856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516151) (lf 109957605818420) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 801722100888158228) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164982626875817996) (lf 83568521281560) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 58829979639883) (lf 102261024456762) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168874) (lf 107764958855236) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522863) (lf 107764756545574) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852209159) (lf 3244397) (lf 1098999263142838328) (lf 40133852209159)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509764628) (lf 113256140800078) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 801722100888010760) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 6420151563962208682000) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 864786792409727022) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 134155384815624) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 103363488563212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893331) (lf 900799096754339856) (lf 10268893331) (lf 10268893331)) (node (lf 614467) (lf 1117010363385823284) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 122609103093798) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 8707664924895688933396) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 8855274908481676066840) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336231399437) (lf 1080969471202000960) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 103365501976618) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033385995) (lf 3449251) (lf 1062960575351193674) (lf 5033385995)) (node (lf 20133543948) (lf 9298059818845317169180) (lf 20133543948) (lf 20133543948)) (node (lf 16711868617) (lf 138546787385428) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259417144) (lf 93465468026888) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 7379400270195359711248) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 1116988373153251374) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 1004411577950584844) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 990868890009927692) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598984) (lf 1116971880478933008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026930679425286276) (lf 7896071254737473241142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960523) (lf 97860763189298) (lf 7449960523) (lf 7449960523)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 778267) (lf 1080947480969445400) (lf 778267) (lf 778267)) (node (lf 13893197967) (lf 9298140903429819285568) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 1004418178912763974) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 882803388063350834) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1098976173398753330) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1116976278525444120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63227623530515) (lf 1135017065582329928) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727329415253) (lf 1062964968028889170) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946263557) (lf 79171280199696) (lf 9002956971651933814852) (lf 1946263557)) (node (lf 131954281660560) (lf 9298140883638609985564) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439131) (lf 122610311200831) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 12617318408) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190509587) (lf 79171280076816) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 900825483422728244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 122605479067668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 8117477196528920117260) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 6715398552731947221016) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 122609103093816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326247) (lf 93462246801446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 990900775847247928) (lf 1006706695)) (node (lf 12953329817) (lf 837755296490618908) (lf 12953329817) (lf 12953329817)) (node (lf 8929206034056095482002) (lf 981902372551442508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498596) (lf 1099008059235991647) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301723143) (lf 6443073571) (lf 1062970465587101788) (lf 5301723143)) (node (lf 1089973376620322962) (lf 1135002771930906670) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555816989) (lf 122608834625544) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 666609713215078412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 702645114753925252) (lf 9297996761853464100880) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564855) (lf 119852807847988) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 122605479460884) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 945837291111497748) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 7084369463003828371480) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291179273090748661770) (lf 1135009369001033786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 115461338161234) (lf 7584211051) (lf 7584211051)) (node (lf 3424565) (lf 12617318438) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 891820490975920196) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 8855274910680699322396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104422856248573974) (lf 963883576398102606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 891794094777597960) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 7084234350616960499728) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418967) (lf 900815588623450158) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718491165) (lf 765688908842614796) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345131196) (lf 1098955282677284876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 981863889644388368) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 136347495694388) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 134155384815654) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 909808493555810324) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 7896071238244798824472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59929625468997) (lf 927847082797678656) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 1004423676336767044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506497) (lf 93465468141610) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 3219847) (lf 1098993770416734290) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 1080949679992700956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16644751560) (lf 1080981565830070358) (lf 16644751560) (lf 16644751560)) (node (lf 2056315) (lf 1062947375842476040) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 702640713149677584) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1135002771931267118) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 945832893937762316) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 882808890453426188) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 9298275985030361579536) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 9150449851752004452406) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 882803388063408178) (lf 16846266603) (lf 16846266603)) (node (lf 3375389) (lf 8707745989688981749780) (lf 3375389) (lf 3375389))) (node (node (lf 516111) (lf 7896134288639582126104) (lf 516111) (lf 516111)) (node (lf 8781650092016033906830) (lf 9150666030031676768320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1062958370959122502) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 1062947375842525234) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p32478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f047d0826d1dad476e14291d98106099a8ebc77110d947562d685af0a61474e0d08146819303340648020a3a344ec8d6436d86a60db28e7c33f0cb6056c17251cd89f21cb42854fc78d2a13ac370443b86c210ea79fd1cd1e7e114c7e351cd8896111c79e51cb89a247028e4c1850369426e225909aa38f114c225909ca38b1c9426891ad238708a442281b50f131f8c3c451c1846a46828dfc1910d1e105424b51bd847a05f28ddc697063146e604c91350365143e27c850ea36f140c23f51b58b9e173429851b3867e056c17051b189f21c942858673235f20f443ac87710e946b627c822909a2142a8d5ce5b1c8e06bc74e50bb87aa0f8c79250a59f2e429422490baa3531bfc38386dc9f9b0d4c01781331d6e0db221dc61b08753f2e7a18fcd08923f2a8d3cd451c4611246f751a59ee641fc224906a8877044c21d51a39e063b142248efea34313e4396850b225e279a18dc33d0635467e102820f02f91e863ea87a0a33b083410d817c86f300ec1bc519ba32608dc10781e0a333042421e51978a06120a8cac5010a0610da156c2490559464e11b817ca3230d84084843aa31f1a5c18d518d8e660d428c5c361087546262a98045230f15a48c2c063221b214c3acc8370eb14346389871121a11eb688687aca30702dc141431d867a0c728c0c33d0d2e0c728bfc19703c545f62c6808b04d145ee38d86230d6945e62a4824ca2ef14e42b451758bb6175c298436986a60da28b9c955013229c278fc97701322a8a588cb111e3e3c4c1ea8f2c9e3f2c4478f83d31e2d3c8e1d3853906d93c7e1ec8b109e1f0fd41e84b119e463c7c1ef8f0e937b272c4de9173160a0bec588517385de0bcc59749bd939626f44d882f1136545c601b813ca2df1c7435a516d867a1834308831ea2d70f6c1eb90a2a2d300b48b25167867a18343088318a2cb14f41b747ed906e1fb28b1c5490c751dc641b8770a2c300cc126515f8db218f28aec35307c206bc87e91251d6f1fbc3b9c7d50ee53ac67588eb7088e3a9a8adc3df07c2394a8acc7330dc5455e2e28339016e0a028aac71d0d0a167c26386b70bd6454e441888510bd0d2e38f8333046a0d2a8a8c5c50b4217aa286c4f90e5214328a7c0af0e5e1c621cec35d0a0a140c1ce47b990fa1ee28a6c5a10b46312a8a5c5310c6a16c28a4c113087d0b6e19b82daa28f1d543f350c78666431a8a2c02906d5450e04083caa28306640ca83caa27f22443d6513d89f214340d9913b90761e064428780a273443440440af8d261a4429840ab81560054057513781020f3289ac1f501bd44ce34a84eb0dc544c604083cea25f1f7c420c843108144b63478191060d44ae19e869f0b9a1c62894c501067a1a8438c51278c36044c15d41e78c1614c432b863e83cb079410281e6a24b0b1422980f70269448e2ab804d07151d5643f8754a24300c40ea8144a23f03b4054511d8d2e1c6288dc7310db944663f887e4a22f17ec88ac6db0b6d444e3f4885790de215a887c52304cd1d263a4886b0c614406332816505c91fee3fd887d0fc943f629f802f08a60dba87ac52f0a4a0de27f6c6190d420af276cc2290406142c3c5889110711dbe42d876e8f3f12641018829110a1e321bac03506e91e663bd884310f1051e34a84b08283051c00b81408f2f01fc052405b86be163404583cc80130414081821e800f016c05b8009220243d40148023049a14cc2a48545215640ec3378fc90aaa001c3a1c5690e7f43f43cb4009816e016c05c80d500123b62373c5050bba0ffa372c6e50dfa1b9a004c79f2202443c0148027004602a403f80811eee3fb479e85350012000c2aa80070f2e1e6439f8743109e1ff42b385a3077d443e011824d0a9200a48878023015e0754835510f8052008c05781d51f6e14d42aa80070f2e1cfc42785690cde408a3cfd101221d1d463a8879ea2231e743fbc8370fed443e01380291efa00a401180af03aa419a76cc0b722023b62886c89110b943a643e87fa9db3016c01480251db243a23f8c73f0fe1001e00380010aaa094a885c7f121fb21f44274ed9a1fa3b62884c01f0289441e2a18378a20b057410f4fed8aea15cc7f648198e922062881c5530711440601190fe90a31d0c42847bb8e921eea3f9c7430fe50dce1ad8372a1ff152c12650fd8002001c2aa82530f2e1cfc4278029004a008c777824d0a6615242b4866f1e3143ee3ff886f102d0dde1ad8376a1d30094014802321d143e61ad8378a1ef21fc3cc50f5805243d4011824ca1eb152c2a290a6a1e70d6c2a383789007041c0a2474d8e9a200a878c35b075a0dda877c87d0f2d43b62aa8568a1d704240a250e9849a152c78a50e781c61d9e41f85bb90ca1d9a2dbc5bb0a4616da0b0c16102be0082872c15902ae0082871c695033212c25bfc5a9013a0f9a0ffc1ff03ea1a1c18486b70f96224444049e786660d2a321c107057518f632185250c79272e4e589e705f20bb44df49e793962dfc17589e693970bdc17482f51395438608390df8c220aea86ec207041e078a86dd0db206e0f5c82350db87b60f8481950d9832a06641e750d7a1ae41241f19032a1af0f741eb903aa1ab0f8c83050d38e0a1c0c868c1c1039a087a867c2090422078a866c44d08824142865d0cb1e120f8484150cb87c60f7c78250c980620512863c2350691) (ReplayFast.packedGroup 6 0x49348c486b703d2248c44087cb0bde0c22908d2110bd5495e28791ed02ed4626394918923f1487e5af8a4d0452487c5b1829905360a445978923157a02643969256a43f1ca45269265243e2d1293bc09924dd49d63bb8764a4e7017407192718ece143a937c0b704b2037c8ab913f0ec149b610b817ca4d71a3c1d98498a4d30584173526781820fc2932ca4d16ce0cc414b828d0532248c55e8b6324c7089404c80b70b8a1c742d0913ca4c3135c92e525f8d4212d292ec2290132489e8fc9227107e07d42dd80dea4b7194c0aa845ea44b170c91252598a4a0aea92bc0b70d35495601880a68d37279c91b80de856b1a6c0cd82b5063d223690a85ea8f131e24446525383221a3c1845203836e480c06f525185620b82927c15b05cd493638f84d30b5246e289ad135036d492e2a18370a4931c844f35247833212ca922c5c307dd489e1149226a47b1c7491e91f8a41b1a1c44285c504b2217489f87cb241a0a020ffc6870d6e07fc440913f0501490e0d186a1096548fe09181b48bdf096491f45e98bde1bac2f45241844e48ea90fc22909aa441c8d0883b165e1e0490f523f85262af291ec83b107e21ac4319238a4771cac4f352398d6e1bc42f552378ed21f7a91ac2350e5a279c3ec87a504de09c41f291a096a313345a85233846a48c639689e7245f1f7c916c8410a1d48ae4f382770f521f72914c72d13cd489e8fc913b036d489605c83eea44716ec070522190c617b290fc323163a028490ec185036d486e04080aca43306dc89d9106a42f1a5425952158fc221a2909c73d0fc94846904850ea41f1dec3ef520d83ea0c22905d10724132104433520790121d82902c5c90505480e2dd8784a40320643f551ff8d0a125a8dfd1530d6d46e688391898d6e460e435883aa2d7005c8c551698fda1e4a8b2c15102e945760cc8b5aa2a31d3c41c50e7846602748739106a2971d2c3c951458406213289ec0df0bd61dac43451258a7e4782881c71f09ae441a791c841220d3c3e089861b05793b663d282709137004c00e8144913308948dc435f86be3c3a44bc5412295225627c8ed891270e948c44891845244f2285c7250a15221638e9150910713ec8df487f87ba45aa43ec3e322d121de0148f2290df0ce48c1486586a64592421c353228920de017915c905b0d5488147e3805e4492154c24905510a0619c828084bf091c12f43c386ae0f0a1c2c35507090e2e1aa838a85bb0cdc16e4255848a0952129c24504a50946122825085070ce4141427f867209fa1dfc357077d0b6619b82d8855f092415742ab84920aaa1a4c33306910d1e1998346868b0ccc1a2436b86a60daa1b3c35306cd0dbe1a9836e885b0d64216438786aa0e1a1c4c355071110a61ac842888630d64218442b86b210aa24cc4fb09310fbe27f83ee8f1f1f8c3c747e18fc61f823e9c7e30fa51f1e3f187c68f6f1f8c3db477d8fc61df23b5c7e30ed5080e42182028f0f210c3c3480f9086203a3eac84310591da642187688ef7210c3bd40118faa00423afc7d50ebd1d6e3ea875a8f7b1f543de474b906e1d2a431c86510c52036432880c8f6721943d947a990ca1ea240dc87710351efe43b87be904321dc410486b910a220a414c8851051201e44288068f9b22143e647a5910a1e92424c89110911d3e448874e904f2244413481d91222072404c89110111f2e44887ca8f8322443e0485b90b621aa41ac85b10691f2642d87c8906721bc41947ff90de1ffa3aec86f0eb9172e43f85ca908f21f4423473d90fa1cf2409c87d10251bee44b86fa911f226c37d485991261bea426c8990df5212e44a86fa9093223c37d45cb90b2172a28fc8490a3d211e423851e8f2b213428f47939096147a101c79304051e463c882028f1f1e54101478b8f1e080a3a7c78b040500463a780108e971d2c00847478e8e00423a2c74500211d063a080108e7b1cf400851fd87e60f428fdc03921f10c1619a8304860f0cd41834309866a0c2224bc4fb092d116e27e845a88bb13f422e446189fa118222fc4fd08bd0fc627f83f0877b0d5c1de43c186ae0f021ddc357077510be1ac842ea20f13e4285450789f2141a284c4f90a110d6e1ad9106a3a714048e951cd846a47328ddc33d2375051e2808146a31b0cec8c6437986b60de28c7c33d231d46661b09198a3f308cc28650c78e5a431a8a0c35f2281450e1af9142a293186c8a4513186be44c287ec35321f944b619a912ca26f0d7c89b512386aa448a1bac35b06e947de01a90f8a1c713ac87151f5807243fa145c34105150ffe28283fe895b1404256437186b60dc21e8c35f07a10f2e1af83ca87930d7c1e442e3867e0b8a173c33f05cd10de1b08436863f0cf418f4319867a0c6218bc33d062d10fe1b0843e88730d8421c439b86ba0e6a23ac50308e90b8619f82e085cb0cfc172439986ba0e621cac35d07290e5e1ae8396879b0d7c1e643cf86be0f3a21ec36108790d4619d8350896b140425a44b18a0212c2257c501095d12ce28084b2a1b30d7c86c519586c24652880c33f220147ce01c90f2a3e307640a051ef82ea47b641e877790ee1dda8f5c1f5036147a676a8fb304da3e7a3c6c78d0405479e26791c0a3cb06fc10f51e3805e0db2412c84310491f0e43b87c2a3c318bc8efc36d0fda21b27e5c0f71f993cfe79f8fcaa3bb)) (q (ReplayFast.packedGroup 6 0xb465153998aa6159a9cbc60f23154e56036806f1ace09ac6e9539380520db48a38060a7231fdc3c9538f80521fbc3f3875b10a2018c1799176a71b14a42dc538b8f861e2a9c4c3a722ed18ee2a0863aa70f148429485b48f331e640ba53858bc2159a9c1c52d0b714e062a086d50c714dfe42d862ea6fb00a4449537b893610da7e5c4531f954de60228062a6ef05a4241463b8b6214b431d5375802600740a1537390a24ce29b8c04502e2018a9b7c5290a9a44dc1f58388a6db03542f0840ca6d705a49b4c669090509ae19e83410b1a022c1355367904a21329b2c51f0ad14d8e2ba8846a6c315ec1df535f93f24d669ac8b8ca6bb14a41e6522da45a1f129adc48b14f54d6617782f317b14d5e3f98740a6ab236c17888dea6a7160489843858aa60e129a8c49b22614d3603c857b07814d262a391f68ef71dec0ba533f8b0216c299ecbff05e62df2998c33d06824cf26a6c13323ae18ba6a4cd4d26924cc410c833d0e0a082c109833f0e260cec99f934d02fa352419489bd03be1b6433e534d8e1a0cf4382833b22c20ca42a481db0db94cc619e833b26624d346a6534f8c220ae29a6d34b067a082c109833b0db64d029a5c54522c14d266a69349067a0cec1945349a68e0cf401b870d0e0a0cec12685451a9a076436e832aa68f00dc8bc53458dae18f29a1c60f0daa19029a0c1df06514cfe19e833b06554cf603f8262a6770e942a9804507154ce61d0855322ed4cde1a0833b053d4cd62319190a66704240a1533186563532997c6030c5d4cb63079198a65717142f55329866a1a1c42453278e561a6e118869a8c2b186430a529981824a62992c0430052018c8a38368a64708bc990c1750eee20f4287531f83461a8425851838e3e460a98ec0c3018a008298dd23706914c663438306965f08cc59753178ca6055416e531582a2192422e53138f861f3a988c229030e12fc90c530f85e6053c32582dca29b453464685a9188d4c362d086baa617059423a5309897a266a983c6490ce942ce0c981dca1272c4443f909307c642ca982c111021a087a981c5a314494c061ff8406a5ff134c26a84cd152d2e1e0a78151170d4bf63929257845e495a97dc33d032e087a97cc19706394b160aa92c4a45300e40a1468f846a0964347819124520c2497bc7cd0fb14bd603f92f0a5e74ac41b552f18b06099a951c32525454bbe0cb918ea5db0ba449852eb8c2218fa974c23122ae1cac89f87d706914b9e10891db06394ade34792b6963b212458e5135844a1da43c39134a5cb02e41129103a2064b8e3b380de949b1ca41198a4ca5c31d1c40c842e96a32d4406f515189f205448a8850ea5ab4b540ce82b6a5bf010c12a417780ba05da96ad12725aa0ae296ec58b04d14b6e1149102a5b31a1435b52d78e0e197c332919109614b5630c84b09fdb1c1c7f682e4a5a7057c170480d901a20fa968c2a322594b3e1518306a59b041c15b52cb899e48f28c1d10723061ad2964c0b9016e2bb20ffc25903fd46e638f91b8a56f09648ab92b706114b1e12c9156a58b194c16d52c3803a04f2960c71d044a168495fc09922794af63c78810a577067410f52b98f1206da95bc7cd0f5d48f62d0923ca56b010c2aa914aa5671e2435a451f90a2147a948d291078106260c48306a56315a4957c8510fcd4ab601a835aa557460c88352a98eee1f6c1a452a78ab60e6a952c781036d4a26291852d0c7d499614d85b6a43f1514126515d904220f25b3c25706392d8e09181b296bf1d9c9434b5b905220ea5a2c9e7036e1e1c3ef4b2f8172037a526c5c3017244f2491c59f251517be40e88390a1d0a4e4918293053a2cbc9198b5e85272d7c4918293046a0a5c5974293968a2d8c5af872912460a4c526823901da17bc883883f10c6168c90f85ea957b064c0ca80208bdf17bc5b3429385262cbc26a91a085271ca449185ef04822d6c52680ed05262af42e285a30bd6219c420910716cf12dc25d915c96b71ca426a9107107e218c1498abd0b8a168c2f54b518b761e42405c82910152c7642e85ea92474a244918b5f16a217f42fd8b45013a2d6c93282330bde02dc06f87610b7644fc41f91070dd61c7c1408b6704ae096458e92a3832e46025adc5ef09a612ec5b3913316b52d5e119850e96a32d7c2068411254603442ee8b4516c62d442d18923013a1ca411991f9107a20ec41f8821100e16ec43183e701be17ac1d881f90dea0ffc1bd838d08be2d5a951cb630e52248c1198abd2543143c94ac5c5016e20e441f913f0b76218c8ab929501bd4a7e37f87070dc549ee390927aa53b197438c529b87664a662e483ee8c2b185438c52978b920a0294ac26d0bd54a4e01b824ca5231d343c9528f8b1609aa946c69f063945768ae81e2a51702dc2e2913ca513248c5268b45044a2d7c26a922716c60a648d08b2ea44f135404d8225244d4a1e05b80dea50b095c8ab5283830a1a1c18452818b06099293fc54706ed44162819104a4fb1c844f386b710d61f6293dc231013a1a6a2f7c5ef16bd49e609d8139004149961488abca49b096418445ef8bde48cc59745ef853217ba425c84b1042117a90fc5c5051e2af28c4c05d01c117be5b18b5f0e52487c2f78327165e08d4917923a8bdf2d9c5af8b63168a134c2f791c1165d17be2cf84d30e52487c1908b1d0d0e) (ReplayFast.packedGroup 6 0x342e10d871105cd30b61d98de5172a38a40998e1d088250d4706848b06b60f542b9802f01f221943f290e910264e742178d0b0c0230b2099cb951c520d6ca1a8e0d076637941ea85030a020d848a48d8b284634fc017844f01ee21943f78773025e04cc0d782c51a1630b6a268e3a972b140427784ed096e0d6c1d98de5286a38341ea8dc703b20c9c69f942d186e47045e743b3876620de38187110cfa20da4f8c5030a0210e48ca801721e90ece1d991f3233920de1d791b68e931d243f545438a424e321adc8371a1638d428185010a8638741b09149284610e48ca941f1b1634fc00b80f1003a14ac2ff85251c760b141ce8dfd06b638a422894351c1a27c428290f91bca14fc1e98fcd06fa30b21adc2c50a024ab41ad84ed09de379435281a50a7e18c48eb87e28a8738d42a18e29282a371a2a1d35b1c7638d4a1a8e0d0a02122c22191f70a862e529adce3528c238a471a8541286a383424591f7088a110469f91f31bc947de41b8d0b286a383428091f7172b30d41e98de4906f38d4a1a8e0d04361c44280883728c238a49ad8de5283e38742459463088234fc6d48d5d05ce43845ca82cf1b154d6ea308541286a4d6c7065463811e083410a8501022a06bc0ef848b088a2a3a9adce2907b6023c281820d042a140487c91f3002e34fc0ef8439035e4d6c70e54618daa281241bce35106e38a4a0d945ca3f7150c8fd545f87ae0dbaa2ec08f28b3083410a850109de50540ee435b8a061404229844b1bca38741ad8017087120de71a88370056516469f48379c76516441b545b8a560aeaa2cd4351c76508c70e84431c1a1c2c9fc48379a7e20dc6f283798a860de241bc451035e50d470683db106e43f46c587ef28921dcc70e80f9025d4f469e887eea8af1404a2b8a050e161c0c9a386dea8af076427754558a021414045858d07a1514e08394518c220af2a17c02b01f20d64224943310f94d2636c84f09327140427743b387661a944c98a058a0213b21d9c3b3132627c42818501140a27cc4f784151c3a465421d94230c1e362c69f8e3b058a26d2502c50109da13bc71a870b0e0628146f28a1b1c1a0f7468581db26921b7a50dc5010a0a0f2c1e480150a4643e2502d42f07aa383205ec0bd017e1cf21d9c5010a0a50647069451143628141d989faa8a3264c36d8dc6a89f083410a941b2696077aa26c54922c1512e3349196a893140c2809412a88f140c2808505072a0e5c294801b07a151161858328a887506ca20d3470db950fe1f0836ea87b041c0a1543ba3ae18c24c9c7030e22264c984c67d232d264e7148993261250e62a49438a6131404984854922c2342c0d792931a7d264e714943b0a0215248b08d0b028234fc0d78995132612e44c7543ba32e18dca1cd347286f083410a916103bd50d628085052286016ca0c8d0b1ae209b471a4a0781824a5a4f8c5030a02281c4f88e29286a31f42608c40a86b38a42818501099a12e461f49f1940e27c4a1c8de5286a140427781d91b8d281e2818a07286e3794a1cd1f5233950dea1b8e0d0a0650bc61954378a02140c633850518a60ecc6195435a85a34faa19ceb7025d50c607c8601229550be28085052286506468583e31c6950b622984491c76507c70e542b8e56170c1189221a4420d22a14d2090bd927fe395834693e3141428189ff0a02284c4f8942b28520ecc6858e351c1a09b402d8d70a44348843ee54298a0a140c4ff850114265064a14542b8a0a140c4ff85011426450ca14c9f107663832a13c397072a004c2908376a84b140c28085ff0c023404084843ea68b342c9a28ceca847140c280941ca843041c8b8541f8c1e4652a0ec1090871504e1b09148a81f07642785345a81e5074a08853906d61f9c428941319d219a433793451a2950760178cdb28371514949540fa832503ca0a8d04a833140428294178b020f22a0ac5010db613b2a09c53919ba15542b49411874e329aa07c3d307c233eaa06c71f0d752a5e54b84bd151d502e35081a30639181e3038687055d502627c84cf0c42142ca03d1af0ce94c264c9930913294476398911ca80b4abc2b35403a60a462aa00c04d04a54e7603783db27394ffe3028609060d4ff615e852d04d14fe620984b727f14fee34a84aca7f312b424583db18694fde2458c34a7eb160c2da53f38bf616d29f8c58107994fbe2c683ce80d70d6407f806b0e794fb624393e50e6a1c629f5c4ed033213d29f4c4ed09ea4f9e0cc84b4a7cb121c32c8480a7c715540218252a7c30c9415e53d380de15cc9e953df8aa60e940228388a7bb1a5c36f53db8aaa4b7a9ecc553074a15a29ebc0ef043d4f5687b8740a7a70f741df53d18ee604ca9e7c3e306d54c2e332930aa79b148c29083f307324f2e00d83cca793183c24d9198968b089c5a253c781da02aa9e2c1010c1210ba9e1c5410c814f062a085810b714efe02183a700c54d0e2a09342a77b1f8443d53bb8e4e19d443d87e10691011e1228071008e00429dcc7510fdd4ede1f9840aa76b0cf419f93b3856e0ae49d8c0170a4a09329d7c171074e3f329d6c1a501554eae00b801f014d4ea600f801701514e9e17982fb16e94e9619e833f269d4e8e021817100bd4e8617882fb133d4e0e2929382a73f03b499b539d89160f029cdc061221a159a651cca3005200946774ca3996e))) (q (q (ReplayFast.packedGroup 6 0xe9c65540bf9a2e09141be83d7005a14e41b787ed06ae1e4c3f290e900de0efc3f388510ace345c1be8c9309ee178c2f287e710a21f9487785690c8e213440783f1017e0304129404b9a5a083410a808f1326077468b824500de0d5c024837d0a0230b469a84ed282a1b646a18d450a6a15cc1ee860125210036024818f001a34e469880fb1a8a34e4694808f041a08540ef804b1a8a34e4694844d07b60d6a025c37d089a14dc016943f0fd6216c3f287f106ae324c28184f70a02122c2478d3506c2452468d82490c0606a4335866d108e15dc1db884d104a0e2c22d845d0742012c1c4438b8a06141462f84bf150d0df62aa8d168353180c31782c31a3d03ee1ed85030a0214144f88d3509160ebc07d8d2d187e30bc1be8c0881f7140c2829426801f1c0c38883ec801b063c41b83b9031e012438587032846003c1a98539005a0f8400680fb1c0a3854220860106de1f940d4884728361b7470886af118506a62aa8d5681f70f84024853906a6508c27b806f0716327471181a9089a0e9c43b80fb0fca1fbc3f390ef21d21d7c42883c1035a35642aa804327b6094c99285690ace192c2e2814f0cda10821c5c3e1005a11049ce87fb06dd06a6a118cc681ff19a499c400d8772063c0078049284614540068e051c4601bc2b985770af2388466383e1005a14e4226836f0fce21443f7875b0fca1fc4a118c9d09ee14141d380ff01aa17ec20783ad1bee01141c5856900c619ac3369367262903fe1f0844d01f600b429c836f0fde1d7c0d683a70fce214464e84f7014606a49c493930cd619b4020914481f70e9c29c803f0c09003628e83b9031e003c1f0802d009214e427b844106de1f943f787f110261d7c24a8c9b1c2a330c1d3848d085e003400580fb01fe145c2e381ad0aa2181606b93928aa34af41f741ad87c200b40d680d90145145e280850527be145c60a448d874e326c1f0802d0a7211041b787e710a21f94877851509ee1a342468d5700864f6c12993250ad24e4c2b3864b0b8a053c33680d701b2451228bc3ad1be512560c78573092a506c7204495831e0ee400784410092122c2b98501092a145c1d38c168a2f506c6694495831e0ee4007844107c200b4024853906de1f9c4288515073e15a42b980490cde506c6d7400f8092375c6f7800f0cde3672248c5551aa5003e6f794231bb6012403783db0a6e110c245860106ae326427b8495085210bc007815309224e74400874d10b61e4c314854f0aa2154c35486ad1095125640b87ff078212462b9941b1bd11086248848f22890ee60c783b9004a332a1dcce09283601bc1ab8e2f009238b41ee94231c3214dc281850123ea377c6658447074e210c6198c35117a0ee43f243ed8cfa46da0c7d347031d0ee621183b58e7a356c0218cca82db1404262816c87671ca49084383a41217aa0c7d41f011e083410a85011a7234c40ef8d350916063c54784411a520dfe8ce87d2831f34c469c941f1a6a122c1ed870b27f214040b6c4d1188504ce24593c480eb041c15e40738a0214148a140499bca0ecca0f8e1d0a020124a1684411a7e38a46e386d9281d01261d98073009200bc9a38d3e80e714cc29e8e3504361c446d480731b160b9403a82c1283634fa03acda916160b3c6ae40738766184432086d71b8d01261d9941f1c3a04cc0b4804901e203e469f8037028501268eb836d0fca0ee48f98dfd0766140ca0f8e1d06b21404282804918aa232463380bd07021cf4039807500ee18c2039c5010a06319c09981510a0a31541178ca109ee1e3c40891510dd60fbc1da8c348093475c1b687e523e637f41d9941f1c3a01240398495286a3832039c133077208bc1d9850302d2120c6d4941f1c3a328427b807309160fb42848839199e05b43a74073826608bc40987f10766507c70e8359194213dc70694551ae2091c05e8073085a145c2ff86090716362c0c7860500961e7a0c7c3b30a0612dc25e84bf18d62a3431b92a3057a041ca1b407386b210841bf4049826636a40248d3f02e2333a024c3b3283e3874282850318a610840998151118a475c1b687e5077247cc6fe822f06b2328427b8501022a01cc0248045070605cc42387750ade1d3c24a83c91c1901ce08a81330a0a140c6298151118a475c1b687e5077208bc1d9941f1c3a0d6465084f70e7a063c62c81730eea1d3c03980710c6318c47064c598a0a140c6298133045e475c650939301664544394872d18b20a645ee51f7809a155c1c451f3875a47ca1dcc1331b52086c38882e7172e0bac5a6437f8a0214141c0837f0e7a211c03483b90ade0f4470651f3826605a42818480a3af04cc0b48e3b8a060e7c2404de59bca04cc0b487d29a1714141d780ed08111f4e28187d2985b140c2808439232a0074417c52b073920ae204829b080d1f4e1d784808c6351546b84607a35e19da023c6030ee614fc1a982c50fc603dc318862f0446061c30382af055a132c24b814f105620bc3e187d30f1e4c3c0239282972b20843c543b3826605a4381871126110d6e2808c34826750d4706835b0ae60ecc6f283d5172a38a40998e1d0916110487a8c2d1c761804217800d000a0f043fd8864985b04cc70e8b951c5250d4706848b07663794220835b21ea4f146c58c2d1a7e342c87050f587aa15cc40b88190ffe1fac1e0800310c9) (ReplayFast.packedGroup 6 0x357c2ff82c523c24dac7e6451b873a00f428d8d530a7210b41d0851b1aa6140c28083612292351c23f941f232a19a46af85ff058a478228dc5030a02465421c8525002e0dda216c02f00190e7614e839d1aa6114c6af439d905e0a742248d5286bb009c9b8429d807643fa07dc7030a061c448ce8810807b00f429c8d53007614cc87c403d9aaa00346568c2d1ab20d6414e8d5f0a9203ec01e801300760e746a9852b10ee1f9c428835d0c7d00f6006829d1abe152407d8c2d1ab20d64656802721e2354c43b87ef0fce1d6c428835d232e05a431f852b00790d7665683a706fa19a48bb40fb985a356422480fb1aa50a766168d59001a112c6168d5906ba146c00688c3195a009c64a850309ee0d6414e86690cd6465c23f8169073e0eac6a9842d10ed0a761ae851b0c3a1c0c388867d06fa231414e8568918b141462d850118de233c656837d109e214c42387ed076e21dc6ab8a1b1aa5230e07c80f71186356430d8d469187140c28080f101f210fc6ac451b8a06140430086031ab245246a345198892517a1bec55506fa32b2248c01d057510b63f287ef10261dcc3ad842d085e04bc0c3806700c60894020803f172a117a1bec00d0aaa352c08a919d02e215541be8d5f109612441d38029192a144428c851b0a021414a0f91971ab219a422480f906da282c4fe8a090fca1fbc3f380bd0ee61d6c428812f00c615b40c384bf00821ca444a484b801a0dfe08a837e86fb0df4163800c906f00bc1b687e50f7203dc156930f1f9920bea0f8d588edb1d543b647d38fd2215c2d5437d8aaa352c288837d289232b40068115233a356441787d3092120be07c8449275d0df62aa85531a960fb41be8d550aaa14442a685030a0214141ca839d1a8e32b41cf83ab003a03dc0b884911f9a112421c8d5887db04541f6403d8a0614141ca839d073e00f403148118cfa120a3cfd0ef0ea51dd601881428d5b010c2b4873f04a51aa603f82668c63145c318468d8eb61fe2336c44107a64fda323c3ad08fd18c69a28cf28a2f14142fd83b8852b0a5405443b981da1032006c3ed001a0ee42808d2303b613ba1f6c3b9001a075c4c9400f8aee0d9a006c3b9001a336c024821b0e061c4467482e719ba0fb433e8d15001e19bc67b83ed1a2a508c68080370a2e2e641678ce1020e05140ec8cec8a2f111c679854b21e10fb61f68cec801f0dec674804919ba155412285171a1e14d4a118d0106b21c0c388867d1a2a19bca129197001e05a41cf86470ad2286c4278cfb0c0b15cc4234517a68a47ec6794495848e14d49b143b98e161c0c24a85172882145c24a800d077218146828d0f0d5e4d1c68a460584361c4417380370e0608348bc92930a4a18c401b86048c630d443188dce8c8f343c6798ca719ee14d49be46318c8e1abc68786311b95191e6828dc30c63075419843b98a2e00dc24a800d00921c0c38891790cfa0ee47178da50cde369410d871105ce356c5d582cf1b0e18a6083925925250ee63818711006e45e433e804904360ee494985330a4a152c17386051a1e34546798cdd194e0f7ca0885550086210c674866f271e2eaa302c70b042a0754198832f052e49543cb801f0b8f0aec18f43b98e061c4401b91790cfa01242e38605284618a431883b9191e12e463d46318916012431880731c2918c6337844318f518a66d080730916367a302c20d0e060d4401b91790a0232245fb9423077218146da844318e1181610d87110a020bc41738ba28b8f083410a85011a2a33a40f1866f191e322425f8aaa8aa30bd428ed2a902e9145e69c84951a86145c6a286af0e161c0c36e80490e2214742a884b91a3e19f43378c7a8aa3351402487030e22140468f867d0cde322228ecd4500921c0c3888d1f0cfa19bc6474517801a513466d4495801a506c9a58cda891f17ec2db400d801a50642478495001a51541368d18892b0124247800d1436145ca119455092a14741368d6c8a3b5154300934704da35d224ad4550a3a14d4a2a802d07c609b42a88669232e12540b4836b195e358c3f7866f0eb635d49bc80630a9218fc6b5803d105d154629a8551268e35d22bbd2af22ed1546a118d6d06a61404223887d0fd6216c31486a509e207646b245179436012429a94550a2e09b46b78d6906a6508c6b6844110fa1fac3f3885b10a2154430085768aa35154024855122ee4ce41cf94471ad515de35786288aa301242aa93471abd145e02493470a2d14761368d688a2f51541368d750cde358a24ac39f07420e9ca238cbe891f00346a185010a0a0f242919292891b041c09e4427874e210a1f6c1d90a024d22025c3a7271d0036025800d28ae506c02543bf8aaa159a1dcce230cde368214ec39f236d06a611a872d069244bc8e6404b801a34c402581a91a5200b4024853907ae0e841b587e910ae1fbc3af806f011e140428284ef09da51640d286a51a86028c2b9936d0b5506a625b808f009206a414e83dd28b2350a14ec3af05390e2e36c84ec853b1414203840918160a741add1c1178906a61d28caa809734b40258d29031f152c07dc03b21e102fe39e8427108d012e0068d310096345c122835700920df429c802d07ae03ec1b587ed28ba350c2b987930bfe465469a841b001a34c40258d17048a01241be83d7005a14e41b787ed06ae1e4c34480bf01f7)) (q (ReplayFast.packedGroup 6 0x14ac29685dea1c7088c1a487db0fbe1ddc3c390e2a84f053c3259366a84b0bd414950b7833e099a3c5d0b70f151e2626e8788a82b0eb423a541183b21b72a07c22f19b950362c386a8a1c7438c0ba517ba2f6441aa04c57d0b6917562ec85d4a3db47b40b94d2da0ee34b483441c585ea08b40e25407824a18949b34d4b85d2355228ec5631a950716090851c815b07140564d4b85e2352a8f7c22f024647bc8d6532182a20e74983844b26415016307863ea807066421e53f78e3e4fdaa00c19903bd1ad631086b4a7f308a447a53738e4a18942669372a7ef134c283517b907a20ec43a886b0cea1bbc8bd462f8c5e1422615c3250dbd307e8c584b4967330ac60f8625167132be6288625168d202e657880b197d4f1625a820f08e94ebe092812314514e76117814f26194e3e0c2878110211e2635a81b58f1206d29c4d38915ee4e363138292a713188c3108ab4a6fb136431386baa39b02848e65373a80e141a8cac71b0c4246529b8c0a1024213540dc536d824606e228fc51f27314dae2759246a6cf1e6433a53638e4a16a431184d30d754d6e392850ea693007c00e80d2a68b44ec284530da3de1422955d2ab28194c260aa845ca5b34c2496c8a4aa61304840918b4ea5b3049454951c3a386441a95eca3d02462c2a317d13b0c5d1a36022933b0d1a018295dc7010e1e19f295cc32305794abe3fb910ca55b1c7c2679106a5370bec1778ba8a52308e460a521d8142135490e5283829e03aa939c0610eab1d543a0521d84524872935c4b3095a06748c551d78e4a475a92cd20f17ed48be324845e90e721ac43951d7845e475a916c7290a1d47ee0a78174a3e713045f951e18e52141a16ec7c305b9475e916930ea39b04840dc51b7874e39c28d0c0451aa64e628cec00902cd465e32582f30ced465626c86baa2a3435c77d8eef07aa3bca8a4c3d510c9451e0d1819b087942b60b282e69d733ae485383a3215944763b380daa21b155ca00430d821e0c32197d305087907a60c392b925b106ee19784b2837306e40f481baa1f30614878c12b2389438e0f981b4a16f1f0c0755073924e0bb44894f019e0241cc46c82ed11b541ce17982f9121d3c06498829305d623aa75dceaf05262c3c17989ba9d5f3abc17c82ed13913abe5d482eb144539064f282f917fd38d682c8e91074e40ea714cc390b4230f2711c7250c0d38862d08bda9c3b16842d18c109c2b068c18f4e0da28e019a702c0431a8d37f62aa93e30e7f1cfc2b34df797d235546394b9f82a2053c5cf4df39d5e3aec1d08eaa865f068c0cc832e9bcb0144235839a861b0c3415e4dcf845e192c0a787250a1e20f46e5c7770f8621d40758175058a19d26e3c75300c1370e2d180a11da136a609289468597049431282ca9b4b1c6c31186749b171cfc12a4d758c96053c8a24d718e4a35b6117850e9ad70f5442147f78f3a1fdc8914d6987ba0fba6b2c12502e9357e0ba81f30361355611a8d549abb076c0554d59801204f26abc3a5074e423a6aac72d245e431a6a9d10d00c1353e982843e8c0f181c2874d4b8c9619da6a3c02900c235168a388429a8721d44304d3f8fda109a69ac62305ee40ba698cf0107aa3bfa696c3d71e1134a603f80a89a4742ac85b83d71e69346e18e92f9033e02b268cc029074e010c9f1879f00c1345e11c81dc855f180c07b82ae9a2b50141b54d0181ee10b267bd41f280533b6117915099c308ac939435f8b0a0d7a099c441026520be25c882e8a3300bc28c4cdd8e36502266dc71d2619205e1148816950f08cc5434cd3805a517a1bfc53906fd333e19e911c998700b4a1f4cbf81824a6a657c19124d532b61189286995708cc8d0450b89f2142a0b6c4db02d921f61a9887c90ef0d4c43b4ca78a02438a650c0ff1ab932761958c9b8662065c18f44278a72109a64cc49b079d325601b81d90289324e004814481d7192c16d40a7803e005c07581d1014d32260cc84b098d701441cb4c59841e081c0ef4c55809e087a629c55504a530b630a82bc982b1414063821e97ef08b40ba4817897e441a274c227046208b446a413387a6122c09984e91066205a5d1cba307be0f548394ba3a0ca0f648304b95972a2e8c592812113b92e8e095812313652e564c38a41024a299254bcafd016e25da546c58d011613ac1e745d58baa14c2543c0b725c647e2504c5a10e3a17aa1f8c0b90b860fc24f8c08909460f3a4c9c07f04d1233e38087090db9232628092ba918b12ec8fc48c384760d42417c88316b61422408c229036918be11481b68bdf0bc41778a1e8a371c94983442d8c060ab21cec725045e17bc98a437f8742478a1b0ca97152103fe006851b1abe03fc2ff83610cd2152431f436186fe354c29c839d007a0e84216836d26e61f9a07fc39d007a0dfc6a983a1085a14e41b687e51026230c1b08d59085e1fbc3b9850101fe04bc0d2862f102213c46ad40ff873a00f41bf8d53074210b429c836d0fce21440b480ff232d20461ce803d06fe354c1d0842d0a720db43f2881311860d846ac842f0a36357c3178d5b0db2353a317c39d097e132461b451b873a00f41bf8d53074210b429c836d0fd6216c1b08d591186180428d8fcd0c5e05a4a25451b858e352a1b0c51b06c20ebc6a943618a360e7c281850106c245246a388c3073a14e4216941f232a) (q (ReplayFast.packedGroup 6 0x292001c4ff09f6000a271c83509c5548e27c8c36aa4300b4a8787fb06d5547e2f98718aa3b4dac621551b89fe13ec03c857b0785542ea88950b2a2954662318e02877b020405440038fea1fc43ff87e5077a000c1b5550f89fe13eca875517889a545627d84f92a294806223836d240210a627d84fd0c0210a2a89c4fb09fa111c300951310c9545635784e0aa274804214551189fe13ec2b983ba870b13fc27e8384aa1f01bc1de550d835e138a215c4fb09fa03e4215550ba1d220c2a84c045070d4b7e2b983c0a2bb0094030404b8aaa010c3f2804b21de4b7a3c5d22d22ba117a079c0f501e603dc3c553ef8c6a18dc2ea52dd867e196c38c4fef81164fba7f5c6590cf939ce7f58fef074a39ca06dc1f901b5307618992dc9673185415c4b3596724e3459a86231839541e7ca8f7f07a63e229c6c6212719184e30b86130e313c9661e8b3b0c4630ea336cf251e5e3c643368f28aa0b0f8421355038c1a182c38c53bd84621c9c9de8348aa03089404c81b6a9ff152432054fd8d2e0c7a95fc68509861ac2902c225257d03060609204a9f71bd433b54f98cae195429854f78de21aca98dc5c510dd475639a91d50caa18d433e40e1846203826a1cd430e2d038698d80e0a9eb196c927522f82a248ba0bbc22b02ed53ce907948c9e0b026478254f18e522d5aa77c72f0db953b63918b57107a20fc43a88630ce610d637a85ec80cf1b6c0ef4065886a12d2000c06700020192a1dc53f0fc6180ca1d54eb872a51e4a74c55b0e3142f6220844d2179539e09d81390682032410f819524f153968be828aa9c708c4a5f404f809e0e5aa70c23113cd1eb62e285eb0f5a0a0a38bc7230e2d537e98d80dea9bb056c0be54dba142111484e54d98ac619daa61d4c32151535e2e194bea9ab170c09854d381724c9a297c15702b614ba0f4c225013207a2a68c03906e5424e2c483c897571f6c3eb87c30f96424c16d488d8e462eaa09bca072532203c3da41318e5622341a34005826e001409854cf889e112479354cda7d6345c27a54838e521c7c6004a6789a212e453353a3804e4e8a941c7232905499e17992828b931724933536b8d2a4daa856c66521594bbe19292ee884313ec21040bf86b202faa5cd4b92459444e2d5911306cd47b611791eca99716141e454c997ce299425f8be4a98f1384419c8330fd1531626484d518d93c0e78184471e153c462258f10a98742f42248f9aa3bf14fc017845323be18ca1c1c729070647825cec14f02a22e72905c729241617aa90ad215291953069858482a8b308a40919458a61b08bc98654bfa42a48eaa5ece45074e3bba728d4712811392e72583a11ca142be1d383a3215d485690a94aea6c301e49b051d3a3a64fc2759c44d08823acaa55c04d22953d867ae8f69088e3d82828d4ab08a6112482854aba07a112c81a4e61a956397473084471cd152aea55845308923acaa55ceab08963a92317c2290c5d270e17889c29c1b210c0148e0c9db701140218edaa24b00bc2299124a6ab186c9aa5473a95651caa5dc2fb13e952e63949428a96f44fc50354b5897e30d2a48c17d02ba11faa3ec2f316e5509e179942694b3524452c52118e524842a39d47d28e552ce9828438a9230beca4852118b464842a58c259140d2eae916856328511c5e2b185ec8bdf17bc5d582fb138d0cbe38b8715065d3e367c684471ef520460c384bf1021270617882fb1381482690485e89e370e8c78d51bb845e0eca5b1c22316c542de8dd90b7231d52be39585eaa95b2edc12c8ae4a95751f41168227132952a63438185036b06d435b4a5994b20bbc4cc54a787ce201c41d4bab8bde2e92513ca2705de2eaaa52d3e709d914be15d852f21c9528e2c283f50791425e075909383e60c1a588c621099e460a43fcb11212621fc1f283e1212d5286787930aa93f013412a523f89ba48faa4ec38d08e9526e811902d07aa4092a4cc0b9016e2baaa4bd42d28e218fa9ded3bd260d525643586b0a23b447488346078e4a19243035447839e090a9aac11308794bb6976935512a20be446f535585ea0bdc47552ed8526244c17d88d8a0e74bb48398950a5db4bb417b82f1121d4bb69768292926324c49aa82fb05e6249a498c95111d60bbc49843938726014a6afc2230242357a95ed44725794f16384870f2789524e1d09398a923261c1788984a91f416477c83e3207152363958348a91712fc5e95489821204faa43c3d71efd52165938b131652220c59254838e4a1c9c5fc40c5818a014aa40c9c905e2279299ed29b267951fe2cf8bd8a8fb08d4114822f130d305e25f84d1182d51ee2628bf29c83390459654798ab20e52a38c52128e151de00d801302c2014aa3ad02f1eb60b147fa547393c6088c5344b8385ee2e0aa38c5230bbd51be26f84cb188551b629e8d46a8d716141e651638c22458aa34c07d00f6087aa33c013002a034aa32c58704cd518e15192c4a8c3021c10f545f932a04ac4dc545d89a6441a871c72705f6438aa2cc4d12619515e26984bd167d45ee311872522f52ab61798aaca897161c13250e38246136c871540785f2501a3ccc64902a21e6433b54478242049452a54418b42168c5a3543f85e60bec5be479780661e5a8f7c4d5112147168f781f3024647126e5c14f0c96372aa1bd40b09dd50d617b81a8a85b) (ReplayFast.packedGroup 6 0x1a7e35891530bcd002e30182c3001515de1d38577084d164e11f94dc884b41746ad8efc86bb1a7c18f4093853a0f8c2128093006e3d3c3ad8e7d22720e7c1d6900906ba3fda212c29d07c639f4012875122720e7c0b78d8507ca403c1ee900b0ff221541d69011201214d41aa8553008a4f7c9cc83eb0bc2164c7d4805b081a09147ea80d501ce1e5403680610ef61d4c212900c81270f8c14e9139233a0f8c14e875b1cfa009489c839f06aa01149bc806102d23ea404982451fee00441ae80f102863d3a3bdd305093652cc79284670a5a4792212c04506b21fc439e842526751d461f1829d1cfa0a741f183dd201603bc8c3840d07e64024022835507d600941109139073e35fc6c18fa9048a155c8fb87f90fe21d443ad884f202214d49ed806322ba15a40a7809301ae0bcc9338e2d00221f1407a877a9f530a741f18fa8a33b0eb48045187853a0f8c1ee900b227210048ce4c6b87e631aa89cc3e3053a44e494e91871cf94a762aa8fa8a30f00941f1829d07ba402c8c3801b227214d494e848108fe05a4334889320120fcc1cb529d87c60a7489c8535004a116495483e3053a0f748059187010a02240b78d8507e611ac9eb8408a30f44e429a83e3053a05bc6c283e5201e0f7480591591f52155473e80250086461c22c929d255340241d2933b0d1a1fc406a884f270a104294ed15907e611a4a3584070bfa1c628c3c16f1b0a461c1d2900907e653ac2fe8406a30f120423f81690cd2461a93bc67908fd48269ef911127c547964f8821ea33b016c1368fd4a2b3162425083cea2730a741f19010a18b022c2c68266a12f184c21e5051810a0fdc1e54fe9894607042774377a79a0fcc1bb8013002a4d741cc4fe387e60e627b0c60f1e4b126c21e4f23888a1172717c64929b138b60a7938b24cd386617792149c131cdca9a4deba94244026f0c5230a5a19026efc081223d330e19e820b04260cec1948067065510b62268cc2849f1ee4122860301ee211c39e824f0859374e296843c9b6f140c94e4d4d89a646e215fc615057d0c160c283049a4b180407c8d4c96b700240a1814502f24792071d33d1445037606e81ed01c510d639187db0fba21d443184350ced2a1e19b814f0f1d12668838b5b0931248e692829711c6248c4c78099051a269c5058a8709aa27ba6ccc3ad07fd361e34b91589b0314e41d393929adf148429586409acf48248fc4923851a248a6adc26d1fc534e6845826d1fd1349614c8a0c924727bc4d38ccb14220a5c14c88e3141a027438e89230466282a682c737118532fe89c8cbe99df1ca47914ccb864e08ec8c64cb784c6020ca304caf8e5250a4a784ca38e524a8264fc22524ed314624e843696db3d9c224903a96a341447b048b59e4a4e34657484ba6aa4c2a3ddc7bb284a27e23ddc2f705f626d2315c22d25511596390872718a10ed64ec8b7105d62c82156d19d043d0aae29e85390a7e4312154c5a30b5231e2152c65b05c909ae55e81dc84a74f54129416f9a924ed46c08de1196e36642aa8043059e09543cd87bb04d605bc15482ab01ee180c69293471bd505be0b78d99276a3604161944d1bd509ae0b78d491bc215549da8d811b320b3c65b804304aa1e6c3dd82a5289a37ac161842c82df35246f08555276a36046cc82cf196e010c12a879d02de09146778ca3272a0ab4152874b06ae374c12c826b1acd0a966a48de10aaa4ed46c08d99059e32dc021825521de213c3cd885b02de0a9415380f71a4a4d1c6f5866f0a6e18ac9068564855b33bc9ca8ca31a9237842aa93b51b0236641678cb7008609543ce8245067a1c1419f8713116a1d2c07b8d25268e37ac33e866f16d905be6a4870d067a1c1419d8d99276a36041678db702de506c9a3832b28220ca20b7ccb71b320864105833f068234940be8171133d01de116823111cd01ce53c8c3d09ae30da005c555059e15a442790ef0f72095400582ac80d3212c6ef8069212e332a034c16f1096377c006802f009214e41b680730fca356c4258ddf0a02141403b8069079638241eb83d51c5905be006884b1bbe34e42248e191c5d01ce0398cca80ef212c6ef800d005e361c1a98245076901ce4258ddf009214e4006802f06d61f946c38353255601dc704945500e635bc682816b848e01b439e4077a556212c6ef80490a720034017836b0fca43bc6c3837d06a6327c27b8ca1048a4c94129873d1a8e05ac0b780b700de01dc5a84e19a83e38621b9c03b06e5406612294aa9a73114c22390191a714aae0218d5aa12f0e9c0245019a8463862716cd050a2e38b26c3c0f901ee361ca248e189eb31c842d094f702613d4638f92aa9b4b1804217487190e23d642238f5090e3114c22490188f830bb4151864b0d0e1f044388da48f831f043e59096a25f53c4897948c905302dc5a8481f9052207a90cc3410bb61c626e0c229243106860d095309a4337046dc844f1a410eae1d59532aa7b04845a6553b8a8216c2a9bc1a324be10eca9b5539834654de350831aaa6b08fc1a848739c3e11246f3467390e619ca959c4dd256648fa87dc4fb09fa37546ec8cf1020210c487d950eaa67151c1b85531833a0082942d13f250954be10b8474a4bf068c92f552d8d321a74298552b88c634aa900c53f240154a62cf8de6aa4f0a6c055552589fe13e462b40a58066))))) (q (q (q (ReplayFast.packedGroup 6 0xd42808a7b8e2a29ec6214c35845e48c253dcc4b098630da38ac715099e12e46224a1b82a24c8a38acc3d097a30d2318c4bf09ae311228bd457168d122e24584451869101601a8501252e0ee61dc84d129690ee653d84b914f10dd629685250b6900d6202837507b60ee401a863087730ee4202d41914350dd601a83751bae38441f0851719f500d601a8505075e101a1dcc0350a0a0ee467940358a02141401a83c9080a17ec6798e111a160dd201ec043008a00f2202c5fb07b21414280803507920f4c6f48d0b19e500d62fd87150e16286c2c78cf3006a0dd470883d31bd10dd61ef83d91bad00d601a852306ea10146944cf399e6343c1ed8e1099e70f941ec8cfa9437140428291431436568c6f483e519e5568e1ef83e11a1d4a5e280816d152229f42608a9c82db14040b692b7186d47fe05c92968fab222c3ea8887104247fa984c653261145be38f945522dd547e2fc951ea217442c99d41a383461a84a05831b218a5686893925ea8af515c5a084c716b1567e14086f12499567633f831e9a9b16a41198d4ca2070264881559b89a64702accc4eb0db9565e38e859f265515460a88550aa031e04a80559585320cc262ac3b1026d132e0288c5483d3132c0f45593813644d2aa2c1a30d424c7c21d831aa9d3134c286539181321a6a9a9cabd03bd4bd69a983cf0b121b8a92cc237233e07726adc0cf00412c461198b10852b01fc97a829527e90e269c88388885f03e421747f78d2a1b7a2b6c2291ab50d1609282f502a249641a2456b8fee527a288c56d0a2215aa2acc55929d1402e888910c903f207ca5740198032402aa96c0192a59068600c81a084d700641354abd80322af28eac01923a953e600c94f8a9cf0064a735269803249a29f7c01927dd51de00c94768bab00642ea531d80324c7293cc01924f145d600c9174a36b00648da514f8032453a44bc019112d079e00c81e6815f0064057416180320582872c01921c9008600c80208a6300642984fa384da3e8a1b4c02d06d154861099544a98b08c41a44cc3a696330a717c7231c5d520e1eb9520a25f08d48974c51819a014a30bc22f298910b630b8c50833b14fc2164077846a01da032c19d00c90ea6396948286ef0ea41bb40c980320322023c4fb008d35d619b8d74a64308bc9904dcb85da372a52cc34314b148fe111923e8a3b1c9c28e51c58e4a4712a62c4cd0a111a361d2868c85970be41654cf78c1e33da95bc4db2989373e17c8dce8323064495b4ee9a026024c7745591813a168c89e55738e5255caac7c2fb1aa956362e294beab1708a42865589847e46328a2d10109050c0e41c94f085af0c0c16a82d72289561ea7e8328ab0b1c84a7040e181720382ac1c5c32429535e118948c910708c4a6b481f903e220a970c4d523811ba638e85a10d651aee2eb828a8d731aec37486b8824f0c84a05411d823a049c97047d38cf219ec38c45158a2a1f4aac0cc2714ea132c612557f889e1124826557d8cae1572a19c02f01f250cc1b650198aae4062abdc4c509ba134464342278452089c112894ca23b08a426a809b223955e625a84af0d2a13d2274c4e9068948863959220aaef55dc74a83a520cd55de1d183a11d3d53ce11694f317ed55d629f836caae708cc94555718e524c8aab7c3a5206155b626681a8aaa33a1c1d08e8ea0830e8c1d39040a95f194caa84cbf8b8a32fca57556b8daa16e2ab4cfeb09013fc61d38ff0aacf196c17355658efe06c2ab1c3211185558632d867caabf08fc399832306a155760148d44a3ff105422e81f323fd41de3259076aab7192c1788674aab3027459750bba1b63bda83cd065088e41e284cc7070dc1348e69190bb21320f7478c540f90e2405283bc2f3281d2e8e5d1907720d20f4c8415557873e10423aac75500c55556116948caaa708cc3a8809d16bd554620a9308aa9f0fac2064f279e263c9c2238f2ea217442c9ec481182422042651c2331945553617b90c6aa970c5c18c82050dfa0d42a4ad495107533be6778866aa9302e434d40c7818e0ffa40bc7290b8621344208816a387061c8e1554781322d12aa2c2150e31550e32d82e2a7ab4f54a78443189fa13ec21842fd866e0ccc17e5541802220141e1553f8096109aa9ac6d90c8135ae29e8d6a9a8b3514031553189ea21faa7bc48b2699527e2ab949ea9b319f4a55c7070dbd52862e292108a4f12ec40540198a4e006412654618466037aa2ac88b1082141aa24c23325c74b8c88354298b8a0e0aa11c5c524155046119920aa8031c9428353dd8d0e461a9ebc5c307654f5641f93cd8b762cba20cc153083211729dac5bb107e53c29cad0b908923e4a9c9d053074e3a32373c0d10dcd4e2e30b8436a0373e5480d82c521854e1611b92faa6bb08dca00535b89ba29f2955c5410b694aa638c84a5212d4a7636786c30e3137062688dc0a38708a425f91c2a3cb38c41f18d06a33b12ec26a84cd151d461e26b8229237144e62be857f0e31404631384cf1ea1402696c8997025626ea7d4cfa920120bbc1758b2ca01f183c21e500b8c6a18dc298500993760ba44f24ac585d62b127eac73327b93ea658789c905ea2df2792c26704c6162c18d4e7d805e0daa061c0c701860f326c2c02d1aff14e42aa8d1493bb248c4ee480d901a53c26adc5a309aa482a3a8c23326b5) (ReplayFast.packedGroup 6 0x32ec8165143a9f219f247bc0a1013a23da530c09914c1417e0bc817b04193e46abb8f9120bd44e6a5e8ef8801719bc29b800aa2574604894c2bd05c143b65c082f313d1418e04c8a62815b38ec2d9407d80fa02b265dccbb210d4186abc84ee891741848328f6b0916418a84bc72f0dbd41f638386fd0cf941be23e86669f9b13cc89484ec9f971504ab54f91a0da0e9c74b4f8d846e44127bcc3a71c8d38eea7c82d29c3b1b242a54e118a9614c268ac5391a2937be0218555273537a62d580a89bb71cd434b85af29f2086c2e791d49baf041c01040e981d203941064db59b6a375c46c812b11a9375e091812511e136d6471891b024223f26d7c239032e077a6d2c0af0db92ab61498aad133936861768b7a9b3f0bc414941a1834212c26cec2130416077a071d33d2902038a5c9cbe305de2e4a6cbc38b057512a625495209b2354b42594d799e1e490ca094d63833e0082539c4d7097a29ca239c473254d356617782fb1719353e19190c52815343e104926c9a170cfc0ad820c9937326c18c4d0184720df207fc4dd01fd33a631084dd0d71333e064828a99773dc4750906f008a0e9464b87530eb61fc43f78855105a4cec22c8cbb07d6154c75083a5022a14e41bf91772732114c22486690bc2422c83e860f090610348c581572379331e01990fe99770a748344c97808a0e9464b4cb78a6e43b264bc171004e018a649d1b3215a10ea616c53f23c530a61628d00981b114c3f18eb72ae92d6e00f814296730f4ca7b4a05940a2ce47c8844d1ef12ce622084431f0128167c68f9691831a5c19186e0810f021c10648bd8476065c19081dc9177387460685a9185122a61e683cb0b1212c244ac54127863784305860d10ae16ca265cb2b06462c62006c00d09951566006855890af0034a8f47d3801a1f4a429c00d1671205e0068d588f93003489c477b801a4aa238cc00d212d1c4600693848e07003494e42ad801a0ab235ac00d16b51aa60068cb6857f003415f4671801a1dea335c00d2431185600694b28c2700346164605801a539a2d5c00d28d1155e00686128a970034a814519801a53aa281c00d25b914060068c9289e7003466743ed801a4fb21c5c00d0c290df600692fa85fb003498242d3801a453a10fc00d2255002600680088437003438c420d801a087a07fc71b0d6903ee00686131a9d02ee00684cb073101a686292428093155c423403d8a7e342a01ac53f1f9900361f680fb009200341f684f30a96083410d83ed02fa00342798e3b0a06507c01a829d1bb500d607f800d02e200f401380630ea643bc9ed82cf0eae1dbc1c5803500d2140407c812d0176069429a84f10daa343c6c840bb81f20d640b880ff007a009c122837d071600d40348703041a140403187530eae1d6c877873d0ede1f2442a93db27c602ec09682fd0ad20b4c17881a5030619c427888950db20d444f14503801a0fb4279829d197513ce106821b02fa0df4a0f8503005e14e428c8cc708921204241839f09e51466017820d043605f41be8503007a0e9c241866922ee214c3ac87ed00c621dc0b884491b411416354852322c11256300849489ef14ac31f44f38cd24ac41b644938a7214621c5c38b1b2e0e2c2808503140a35e4a098da11bae36d430083590a0a01241be8537092613cc0069161089633a427b8d63048e16ac6d794171b3e0a742bd8d9d108e1f9466945ab8716375c6da837d0a02140c5028d79282636843008359092a1f9443e854b853a367227bc30b049a0cac00a828d04c513ce1c585010a0628146bc94131b42375c6da829d1b3a111c01a80690db636bc249804906fa18041ac916119d221f43f284951ac60c2c1268015002e4ff2249cdd70e221c0c33e838b1b6a28146bc84f3006a01a436d8daf0d4a148c024853706fa140428194131b4218041ac800d0a96112c6ce8605089603e429b837d0c020d6464b84f70a0214141e48d9f0ae60f5487e87e50fd2204c42388571b4a22ec45488c1117e16ac249866b102d181601a80690db636bc280850503b633a41e483e310fa367c45e86050fc913ce6eb87110e0619f41c585010a0628146bc94131b4200d4034800d0a8a152c6d78d9d09e606940ed8ce926ee50ba279c501006a13cc0344dd7871628146878d789b270aec68fc01722f128161c58d971a3e0e2c1628db5006a01a436c8a049a3f0e2c1f68d1e99af004c9614ca191b60ba446f438b9942003416082c707da012428185010716364ca09829d234e37bc6be8cd687170034160838a9afb012c43b438b806a01a42808d0f071635f2687c5490e22086c17386110576005c1264d0b858a3f2a5d5d0fd0fca1ee407b86031a0214fc87e8bab0fd60bcc9bf4cfb85d62dea622c2c5287530f61d6855c975743f401793d08e17170c39485ea8aa308b42a844058ca60ba41518bab069107861778b88806b12dc01a9439080900d601a84b70e161c0c36e8c3c82db0a641954035896e00d40f0816d289e29f20b6c16d03c3078420249f3a916298a0f0cc3d03c233ec01a85011996342c62280350a020bd44f984b913dd342e01a85011a1508563dd8bd913b20be459041e1987a12dc3858703041a085468786e1268e0782687c327006a14046aa8d0b97a612e45e74cfb843608341f6817c99e72f4c25e8bda988b2cfc25c8b3a987b)) (q (ReplayFast.packedGroup 6 0xf8c6d55601a1b63bba93ec6f124f957fe39791429e1b1cbc3704e19867e3c3252aca5514ca263c5498e1914652eae2298baaabfb157416955fb928e06a44b351bb8b8a46eaa54c22302461374a5455f98a821b24afbc7c90b6957d607b8252abbb081c0ee4e75874239d25d5c2c517551f5626187d4a8671124a194d65845e359270cc22d1c31181611b8604aab71354aee4e1584323852606c02f181918c626a8630a9d71c9caad4c4588a63112928c72329d5330e0af925091831ccc4604c518e4a46b234cd41b198505660ac8c5080cb1a6403247bd8b5e16b429840478f7a011aaa0c3572a8157ce38e869e84a7091412952b384464aca692c44b1a4938b619b8e2c9c33171470c40f3866e03ca990c725264157c65ec8bdb0c422f3aaf7c4d9154957b654195dd15214fb65fe8bd509b22f9a8a3c16105c9427e22293ed213d186e30d91471e1d149e4f089cf13c6268429389da97072abc5898b291656149c5914b6f96de0ba45c1529996464a645574d4babd22e365c68b091b3e2c825c6d5eb171a352c5ec55eb85ee0bb45b855e998922d0417b8bd4aaef26e450f89d52aee28822f7c2fb05e22732239c5ef08e533ee67d95e7abce26e417489c6abcf0bbc17a8b0c970327a45c082eb1661579651082ef174d07860f089f4abc70bbc5cb55e187aa411a2e3c10f0419024e0498f56833f007c0cf85c6abbf3a141f18e90abbb136c26f8c76abb71b94aecc7f709dd4f462678bdaa5ff08bc4ec50a587aa394a84dd0a527a2426c5024a83a5fe2a0aa4ac2fd0e312a0e03984cf09a22a0a883c71f292a441aaebc4d3099a2fb29c9d393206d36de6db821aabab02241e54d018662340419555d3893a13b2ae8c6971811573e34a821aab9b1c2437155cb8e4e0d1aac3d5870661572698f843b0d41571e294852d0cce087aae2c1c301d150662ac944e9b5f36bc1955141a2825062ae1c4a109d90d161168344ab8314dc6f755bf9d2a408c0b88f6aab7b299ca6455bb841e02340b045f98b5e16b42fc94f922861af442b4319863a066c6cb8318a7e3007c9f855b9912a450aadbc2bb193956d65e7919da46630da262c3b9188630dc2628a7c877346741dc55818a9618e27a8c4d71ea11986330855ca2f747048bd8bda982f0cf41064a7780321b7a539d58114e6305c53b4a9f89722a7a39fc5550e7e4f6a90dc1db2435444e29e844d0d5e444a7dcc04500863ee2ad9d03b1dde09b47ec50d5968206a4590501986aa4062698d0d51a6156c613191a10d51146683e8feb0a3143561ee90d4ab5f309c9198bcaab5b41a475083a7210d56ae5e39233183156a6816826d1fad569e7258e739ce609b46ab4c119cde09b47484a71a05a3bb41f1902286b7302c6088a7109ae0d6c60555a582ba199aad1c0531579302639886de8d8b1b142bf85b8976719640b3468f98122b746058bc50d1e2ecaabbc7c1138d55ae4ec8bd9245e2f429afcc3703522f3a9accbc51aaa302a4e0d35f1ab227044ec4d599ab24d62ab4c22b11fd547e43f88b4a96b52d45ae4ac585d62e92556c2f305f22c322c5caad0b160be4562458b8b1626b2a81c58f0a6153de105821902f919de3918676a9d71c9438d8c8ca75f4ebc4c0812b1339539e4209400a97b29b452082ed14a1410e38394bc979340ec74883a32085267e5e486a88b170bb44cf43138b160c4aa5ec58f243152d650e8121154138560858d968d431a8470a51ed839e47b28d0c01b234152ce00980a886270c4c132548b8aae462aa43cb2b0c462fea8bdcb2113b22f64117917aa903098c13280150a460932a34d2d920122832a2dc0991495515e39b9560a89f00341cd543b803e034a248c54b0c7e1484333439989220934009801728b60e62248c5210a4a12441cc510f8026006c887824ca87308e40ef542f8d8e1a54849887ea83f22a443f529d8d8e4a7278dd26b086d3c3690c821a9c973c3472583a71e3550660e3887ea8271cbc2814f0d9e1a3c541d28e48a7fb2f945e784bb17cd4fb62278a04a7a3281422990a499f72cac67d89e2a737251c47182ef125536de6db86610a614e1626b8a42a6ff26e41798b0c9b4336845fd5377925a0bc44a6490f92262364177890ea67b55a424350eda1da300a808c22f20211e7e3cf8062a60b00cc694447396f611cc5fd5303845e237a97dc4cf23714b7600c92baa21719bc88552c3828208fc28051a78a52469a28fc5530a3d4ac6240872f1fd54aa6234847e9e5311242298f28a54f155c765c2fd23153b1e7638ed3088e3b2a94ec6d3043535666ac929c9f13521c7c44ec99d8e3b441ea8ec8a53b0bcc5b8529783a6090a936c5a9260548c6918844f08a240f2918d03708a6415a7c2c44d1ec53dd663a8c7b09ae2a52732caab099e2a8a72fc5590731397672e8f7d1cca0e8c7c24e5d9cba0e9c1d08e5e9cbb39741d28f74a433198c32f853084c30d04130831121ca08328f6d3a90152059c2d545898b12086a8f1d1ed1ad9469e2968666a343007c0b3514f86220ca25e4c31104191b4636286d104352dbe5b782ed17913de67838f791dfd11ce17989e280a301442394ff1846e077275cc02d1a293ab6337906a9cef05bc65a83a71b89355e75c8d571d520e847564e75805214e48d04e739ce639dc7f88e749cef0e841d18e768d2316e434885309977) (ReplayFast.packedGroup 6 0x17ec0e24d7d842e56ea68acd7d1e063bfa576d65319691ef67228eef00523b542aa8ef91a2a3bba2acce1d0d7a15643de49a5a06e414c74696791f611d9681b90571ec630347fd41c59b462bb40e282990eca3b6c20082910bea17f4778829b137a4bb473a833f013a48cc4d284d320920c94a17911b22f24d1c2a5801718b244a2824d04916613bc614d904525da39d491989a509aa261c52082f914d93b6e14887650532071420084b70536511a73ad5e11cea4e844f14e7585f20bd45fd4765a95a0a640e28aed1b4617d43b28d61ace235841f083e320a9358677d83df1ded1d962f0839f1ac256cc0ec948f2cce457c212876508a60f8c7b34d61875a0e7c6b0947306621b6494e84250c8a166a3b2ceef2936114c761459ba91e14dc14d85e12b6641141a98efb1dc239147788ed5214a166c12380291db639d42a98dfd109e211c943825b0fe218043b2873d2c8a20840a9845ca95b0a640e28da30536100402d967ca2f702744d25045813a028447f923311e9071614c821503893ae675c923329593ae65688259175907160e28aed053210046d1839f0bc256cc1d682912d0645ec82286a50a2a4d1c2128eb9089a56d275cceb91ded45ee25b81d922be435428a84250d4a188c8bd8c48ad070e7c2f0968306621a9428a93472d0f446c7cfc69706511456ad985151f3d5a0e14d94732b6617841cf84b72d0e0cc435291f10a2b5924b41964704da14520e2c299042a0712b3fd23325fe444a0e2c40105322bb46d1839f0bc20eb41488d852cfe07141929480838b0c4c02d8257053651cc1219687096e446c8bc832928ce490c4cf814913e62f5462489f514fa2d0439381c493e735544f95687a2262f54624872723fd59fe2f09045873e4112679cd5519e53ae68298eb9207d411631e88b520b63bf481e8eb9208936166a4816f1b4e36146725399ad0609b47cf50a59df24e647784aed8522429414c967f0802368c14d8aed2d0d5a260f293470dc95a1e6be809d25d92bb624190ad08e6133457656859dfe52de7f2826d20d14296a5b8da31c41424e97c940b2125393676481711c9a429472455d9a68e57643725681a1963bfc83483e520c959fea5b8da30532085471055d9a68e5762a5bc4011b46016c14c94b7053659f6148887f096e511c8a854b785320854a5b54bb97aa52ec62451138a12470488954b7873e59f228ac5151df1511e8198aeca22720e45e694b715a12bb6498809d15d940ce85684829b470a64b3f903300660a6c0548081015607549828d5d289a511c1cf85e11fb23e7cb4185751b4616ac24184671b672814ada4da382de368c8898db2acff0a64b3f9033a066120aaf0c29316560bec4dc49a58466142441f85bb250e2cbc56989a505ea2aca9d0c2f7143d41264f482f918052bb6498847304662bb43b38508a06742b44de4aed84664a1c5978ad327422bb27ecd04920660f7caf04f9f9fbe3f64b408f9ead07416481d8fb32d03591c6bf567f80660e7c14d91852cf9412681d905507a64122b3ec5e12cf740ac74190231f5a59e60148d7eace7090cb39451586d6145468a5677844a239ab3ac233045223525b6cb6d209d35f677f8f071dae35f472356738b560292a4dd48f2cce3bba8c2d49b077a29c22b3d1850acd40ce81b83d9206559c681d903707ca3bbab33d6492c8e0db43f388510ace1554b338ed4acdf155c21b566d87ee034ab35c01d1b5713bca4595789ac333946b0826d1b5559a636a85b6accf0f8c7d95665a26a222a53cca790142027447e4a7994f202644ad56639df640ec82c8fb31a7e3a42238c4711d9559860768d5cacbf171c15d4f499e923b141368f7084c30984194565d8922086ab2dc6d909e959661a78313043553962ee86e701a25392b2bd60f041959569fa94090515594e29c96529a7f4f8c68c879d013a34fab29c04b108559462ee964ea9670e6c00d94b2ac9f034414554b3853652cc1cd564d92ae026453a564ba4320b8ab24c5390a7a4162b23c029005e3962b22ced522463bc2b21cf652072416c01e8ffcac8303b4208563f93ee16844fd563d9ece58ee7a3826d1d853886ad48eec8c6738845eb462d8b86315a289c6330a2618b20f4c5a10e3a07a2b1cc7dd10c658bab1bc5550aed58d62d0905ca8cb0a1ca324cef99de17a2b19c5a116c158c60fa9460ac5b58b4504562f8b4217a2b16c6f10dd158ae2e283b2ac53043c18e47398e72230ab13c5c705795896a4683492af74a0c6454a9faaf6133c54f5621ac423062b11c7b30ef158860d48bc68c73162431c51ff80ee47fab0fd1750515145e28b90d4a56f4adc548561d96f62fcc5f7881f1761586e21d8a04ac3317142e18a30ac2f04ac092898aabbb083caee51ff869206a43eb913f12c22b948ff8c30ac2b074c0e3820c896354b42585613867e171c96950438e1e410ab00c84b0905184e15e942d0c25171e08585c6a13f57e42db509b8012050a502d09b140a114484f50bb8e261c1433e4f89a1b642ecb0083d31de53b267648f8907ba0f8c7bb45b38a821f2435e85b2879316141e456118d821902b07c4a92929583686f8611182f043c0858c170571582e2c283ce9d73154c75c56098e5e19f2ae7c7332b9d581e3208589a85a152a2c2c5850b1158165a681a9164937866f0953aa84b0beca12560399ca))) (q (q (ReplayFast.packedGroup 6 0x1524126863f002a005c2a5946b19e5361675c8fe48923549c05281690536178414c8567208a0a6ca938f4d0532178405281690ace17cc2fa85fb0e6236147bc84b71af6467c23c84c50d2a051c10d911b192612427bccef10352418a2b3cef91dde391476a85390052010c2aa85669af74d1c6bd4f4d8bf6149a781c5450b711f563ea92be8a4f149ca93829b05323c0c19890451ef13c1686295309e07549c14d83311ef23bc491990628a4f0a64293952705360cc482284f521963bfa293c29906620a6ca938da1053213d42938f051de3258404c8a7c8a4f549c2934e5f907e18bc2dd96309c9b08cc8814a6194c24704b264da18bc2549c27a8d61053236826d5ca8326b6312a6d0c331207135eeb4386e498131cc4604821b08d249da679c47909ea13bc39887f70d2a4e5c25a4085841a522c04288a882bf057c0f14ced83c62af40b18408995b2e941498b2b05e22c32650c87f1a95256648f894d12830bdc4bb491592b2245417b894098ab0a4c59282f11615307e60f82c705863d3260fcf730582401a05dc00d041a02ec0658020974b368417482f717492e0e872805296df43948c94add96de2b72583cbd92bd62c82043c083010d2b761498b0705e22c7a4cfd3ab219125568ec899e91ef42b423f461782f216ac92a45f98d42431492f45f391ee45ca293ceff1dae3c1cb298e468a2f328448743cb867a4c7c1e44397872a0e5c29493ca861f3c0c8209550838b0a6c5e28add12aa303c3938cac83772e641778bea833f11943bd415fa19e568a086c4811cbe11d2052c0a5021a071439a95432ace196c0af867d061e5142086c0a5038a1cd414c8291021a17cc34c85f90a8a093400a801725e2365c64e889520f904361e58299014a071439a829b0c2e3fac33e90bb20fa1954a4d933d0bea0a4439a829b08020434a7784b723e2145c0dd819f065213ac4648e4d1706315429382eb22f6249a464d2332bcd067e192819f09de1a8415d8311803a034c2e341bba21e52048628311064a13bc6d5925f003e034c765410d86560cc40cb810d193a56dc0cf91271c2a007408380d32c2a507c50281e124662f3a086c32b0662065c88790c50376145c2768c1f021a497a0ddd0c504ae21fc0dd81e10e2a59fa30bc1c5053217d4052944d268e0e3c195833d19e50e3e33c86d9288e13cc109820b268102960e288c90bf60f2c0e286690bc217d40528d8b0c6e093400b90df1af6071431b829b0c2e102433c82d3071e55f230bc637075a19e4afe40a5838a0f2c14c8291014a1cd47788feb20fa4cf41cf840119da0a6c89886169de307141e586690bc21524126801721be35ec679c1c50bea1cd42e740a58e6a0a6c019944d1fd642ec83e8d8b014a02a404091a10b56074499e8401174633b667691848797071446483ca861f0c3c2fa85029193196caa187350cfa559c0af94510a2a166e30894fe8a2b173427943cb838a1cd4a1783cb0be61a642a285f9049a0a4414c83310656005400b819725e2365c1ae95b8879750bc0e287350536145477891511ac217d428b8291053243144648feb0cfa42ec83e86551936166c27581c720a24cf4106840123420f2a2cdc1c50e6a19f43229151053651cc2cd840907e64e822cdc39f075a166a64dd0c506563274adb819f003a59b42e348c98e6a1b6433c8fcd06551ef61fb820c8a2f0d3494b4515a85e071439a86690536178491882910532526c28b86a50b9a511c33e91a923e2145439a866924621734a238feb0cfa46a414d929723e2443cad890c506220c9499e84b70e6a0a6c200935f1b5613bc5a8810d803e043406988c88a2f178414d81c50e6a19a4918949b0656087c33e907d0caa145c64d95b71c3a041c9cc87bc8a2f1cd47f58257218a4cf4852829b080247fc25b92430a2e33cc5ea8c4113ea0d1461b51ffacfe2f5439091fea93751340198feb23d9087e198832b032e1cd42a4867922f2087c00a826722da190228ace1d0a29523e8c58b50a88f1b043e9542f8bf650bc0e2873505360a447789151218a3882778c0ab275200cca2680a91fd642ec00d808102ce3bc47ec542f8bc240e2918d23102dd173e2a594fe8b9b17342e792dc9b1741f46044d7b9a9232d473b8dc51af6010c2888555059e362a576c16f1a92371473b8aeca463352465996371b4d39360f08eb92cfd185e918861698ab25345ef8ad713c62ec404e8e4d04b23152831d06312850e3e1c7839109014e8670e859b8b3610929acce1d26b148de5a895fb26be0274a4d51ed815602a400d91ec94c329844a05231a466579230bc9e915b6254c5fe8bed045e027494387670c2d46165ed8b8f05de27ea898c5e1225316a4750908720d23f048458f0900520274ae04ced85360a4467681e183c22f52676c71f24662b444a18bcf17a2276419c80b7099e33b4b3f817f04ae0c7475c4f05a4662a0c4a18f0514c542965ed8d5518950296b3991a10149412614d85e1230a40e681590231d060e9cb3d43938b0a44c20b1c16307253a9e1f18ea68727033c1c9500ba01647da7c2d2311eba3e147b44ff7abbe39120e2c1c5090d296604c8a5914a2261c1798a6c8f7b1ef477c4f03a07255bc7424ef183a216aa76dc2c51fed387689c95b31c3a09b482c83a71d2138767ef83a71cdd368e04283ce995b531491b8cac838b) (ReplayFast.packedGroup 6 0x178405d8a71207102ee05d803300ce029414d9347217605ec0bc8de8817700cc0338735014a53d414d82992a4e464c69480bb22f2076c33e92bb20fa46a470a8c9c817700cc052952723264394040815700ce11ec8cd824d289a149483e8d8b23165292033c1c52836071405d80a5044208dc8cf83cb00ce49621e5d34b038b088405d8ccb014a071409c83cb080a4d1c21f8c952352446c0df924f0e1a1a5482f9051194110fe0e280a5044202ec3988ccb080a4d1c1e5829b2d121b7c25b81c10e0e1c349279073195a08cc82f8509016220fc2dd9461013a47045834405844202ec0e283cb1996178420281d9064a3584148934729023874ad98425134a11342ae8bce880b088405d8731038a0f2c9a382910dbe1a5ca408e208797075c0ea944d0dc9071614d80bb0442332c0528237233e343ca7b94dd220a071492c81df22be12dc275847f0c2a0e7c1e59073195a19b48e08941013a2c1a1e5c29b0bc248da0e2c0a50442464c0ab94f7046e467c687910529ba02ec66581c500664584a2690e50a4a02049b5843f0796076c36343cb814a088411b94dd0176332c0e28291053641cc047919b096612dc56e8cad080208cc284883f0b765184597928725922b041768ab2838b0a6c05282212326055ca7b8237233e343c88294dd0176332c0199161289a4c14872852525460204a47904903b6446c7ec867f179e2ed45c28c331876256c59d82310e4e101205dc3cb283607141cf847f07961c540528221027204ec14c81bf2526148c290829106560cf40ea81c5073e08dc0ae80bb12aa569a38ac1c5073e11fc05283cb0442071438a92930a4205e409d8139073e08dc14d8e770e7207046764739873e02ec7c84715844202941e5813b0272071411b81bd22c214840bc839f1f2239dc05d46c7940a19b64f98c5505ee0ba45cc44b3814a08841cf919324b245842908de51f210f2e0528221038a0e7c11b9490838b17ec2598221014a0a6c0e2863d0eca0f2c59a866d05321b1c48a809d1e6a3cbc1ef8f188cdb04ec09c8237053606f489080a90e7201ec6858adc87971d9411080a5038a18f409d8139096608dc23c840111ee0a6451681bf06560cf41e591b3249e056c649830b0dfe1c3c96b808510fe22d4af487150cda2bb6861826d1fe50f2e19e8cad049a17f42fa85210a4a522c33383cb10fe2e32516c23721ba078c8678abd075a014a47bc4b3038a1d9411080a5027204ec14d81bd224202a403d808120be2e8c5764765844202940e2813b096605a414d87651ac20ef47ec47658c7a22d482e903d20b63ed474985350052010c6a241c5896607140528221232608dc8cf815729ee343c88294dd0c7a0a6465692330bfa17d44f9948b140907160528221232608dc259919f03be023c3b282990066439414880811fb207123b2c0a50442464c11b84b3233e077c0ab94f71a1e4414a6e919b034a100431e8299065617f42fa948b1c2a571c502931f0eca44dc9fe8fd90abb355461b44b38bf60a640528291096615745169293268e148c292817915de23dc56e4aef844207040ec80a5027212dc11b829b08f210048c884ed15de46cc6858fed25ce0af2577d073195a068c1198aef013a3452577ceb9222528b62fa85fd09660a4414c80a5044208dc8cf8d0f29ee464c92c94dd220a055c1958e15291617e4276494192823b1a4f9cc5516ea0bb45f549419e523c4478c455d89660a6425b80a5044208dc0b4829b0bc2159c2fe85f50aba07640e38d0f29ee464c88281572916250431e8b5092834d7c04e95fa8abb178405281690966159c1488221046e49640e092930a4613b4ad4826523b2342c0d144b385320294110823703ae5374259949103b6023c14884b70536100431e8cad20e608cc284883f0b762cbca30928715de2acc9648d3515a512ce110803303b64122248c0c920bd08862fd82208627084410e9418844308841cf88f704420e7c14d84090532124418995271942352c1f990451c951246110839f11ee12cc7a6831305360a64110839f2a4e10242e884911c9641146a54491945a0e7c24844b384420e7c7a68731053617d4259929f0dca1b8c2a480af0aba10241c8847e896708847c880a51e9a1cc411095d929ee0e7c2fa8c090d2a13ba189c29b1e9a0a64110839f2a4e029489c830f12821bac9c982911af6467c6b0840926b20fcc7788313096627ca516c33d06512506110829b061e549c89c8299073e17843758d6120711bae25b840907e6435c7bc4491a5524a72110c491215a088423f46c7978a303c17b8b328923088414c8add092108862fd80a505323d343988c3d044235ec8cf94f706521a5c88d91790a9218fc00a854b0c5f51948b64221987a0a447a68401014a0a642489527053612dc36386d909de33cc8d9924f0cbe324c18684b506520ec417f8cc3192a53741108fcd208a18bc51689412932037c34d87610dd61c9c40483ef18c925064a0891e945b29a45f38e5f099518be8e08509107220ec41f88090f0216ec94c862f14da28b4aa988f48c5f470431781b903ea04aca3089469f9b57a48e0894314c62c845e780991cbf04ac7634cf3896e0a64248829b20e632b411991c1297a142404c8e5e987b3d343988cf3253e1b9437185490e1230f40574cf39e9a100405287312bb213bc8cf94f70fee)) (q (ReplayFast.packedGroup 6 0x143a69ac099149134a6a32821a9a4b0aecb1482b89a373d6c81481af1dd9040e08184749a2b433481e4ced9d5a419a317c09d198512ce317938706ea16dc259833b0e6633b22c1c58325024764b2f90b69a230264685c89119fb07d4a244cf3845e59d2087c2bb0572043c8c04ced8a8a09342da93f5015e005c2c087c90dc233b43338545231a08142778465038933b68c68205040e44aa259c54527ea12ca64ec09d11e10a2614491d88c5f4d2c64e4409881218bc5a6481f9aaa2c645ac8b55103e2c32661c4cd294e143a650c0750c86056c38844b389660a7a64ed41b13c215142db8ccb2caa0a7a64dc66f196d2fae065840c8b132fac149455d8aba2abc2c48b2a98ab08cc4894c3d875a580261dc23327f130ce05b8e2c8caf195c7584c1f842255e260bce931d0a111c7454c0f983e51d2604c0370a012fae05282fb13392ed652082fb13052e8e2e382b6899351bc264408d832a02325ccd2f9286d2e36b0e8be6970b23c426a891e97070c340ef4ae996262ca4582881f164d2b9e23384652cad003e29c800e958f0cf415b4ac195822b1c574881f15cd132662584c9190d2d6ead082b8960f2e0c0104aef8de2482a559c3b30de246e2539cf751cca134426e8c8e94e31c9433a4a6191361404a1d81448b1358ac59645598b1218fa262c3b90ab21312516cb251aaa2d324f9cd99081927c69dc93da93c3084410481dc939f58641d949a5a4a21c7c3948c908197032c6ad42bf8b8e0afa2aecd5516ba157455c495d8dfe42624aad1d3282d19861c88660926b10dc8c593f124d51ef64f887bc922b1714098406580ca0ada0e6c1cd0382083247bce610a324f6c79f4893802a2d6a436c929126a257c40f895c90532f9456a8baf10162f7230cccfd088e34422e7c61925f112e62e784cd09722f4a3b8ca9314ca23f44418a848ecb1a549c54739886a555239ac55723211cc674e9065074e420238ad0bd213a110c85446eba182428422390b88d8f41e484246579d663a942218eaa8c5f2d2c25d8b3a8813102459f84b9168113161dc92b70989101611b84048bc326fc4e789e1103e277a2e7d1f317a9159e4e38a1913aa207c50a455d8b8a48522acc4c50982136c54e4533899a4f42293c199095d13ce55284c3153912ceb28840c80e757b4039443fa9e22f9a204c4cd09822d621c7c38f26a910160f2917f00e90e3ea058f0e863f0ce4414431981360372189cec507ae3db2110d111293d071e60b82ba819f0f5c1f190b4817749e48c940a5955e2b6417c89a080cf07246f44051a2b63aa41f28e48800b0294033873500a2173400291d50b5e16b4abe914306321562002c29900ce01442e68735019e02ec05294f50cd205a414d85e108f611f411090bb0cfa41f46c591a910a619541948d5d038e07640d282371a1e506476580050ace56aa110c0cf00ce1cd402885cd05225204052847d053219e431b9347289a0934a7b838f002a1f4c34a86bf2c1605b643f82210d1d01462fd80a500ce033c2938051257605b49a3944d24b10146067816d00ce1cd418f867d0cae033c052907d0a4e08dc23e847b1c120a44a4084051f2212cc02894b30626464c868887f044110160338735014a53d4067831f2176214c70482910a4e11f405d866902d256acad784050812307c313929320d642247519071005214cc4494409966e48cc58f440580ce029423d847d0e6a382433e8657217608dc06785e12966513c89481990d1d0c7e03380a50e6a173c18cd34729ed033e19e80670e6a0294a7a8319019e1574aca95632836151444a9193228641f40ab852d0b0656da067c319014a019c23e847b067a53d414d80cf0b9a511c192832309e61a5c8d48655096e3574148831f233e343c21f840907fe43149bd95a714c22504202431f867a05ec9498037192a190c29186b5020a476418f4405983247045e340cf86320294033847d08f60cf439a94f505360a641488331046e065c202867d257641f432a9419193610241ff8d0f0196033c93c4405867a173c8bc94ff002a18ba002ce5d000a0b1c20245679cc23cfc4a080250086018c3ad88550a221466a6191c71f1e111c7be4319867a019c28c83190abb16b46ed43198a32019c052833d0e6a53d49c193c3257641f418c85831e05146603385190b9a362c33c84f28a33029403394f505360a440d184ed0a3208dc8bf944d00664c1483e8d1a8a33029403394f50522068c276847d08f60cf405d8735053602ac2fa85cf0cfa41f432b83191e0a443c28c839b1f21146653990651d3a3ef4b299080896742ec1f98518887f1cd433e8657217614641cd83f32cd500167258d571cba1014015853b1a4a10fc002876f0ee21fac436887d265e403221fce61238e114c449908c880b37cc8579091074a42a21e5ca910132259a110ceb91b0a46dc7f340bb8bf602ea0e2d52d096902ee0338735014a53d414c8291038a02ec9a38037252605ec0bc90bb0cfa41f429185250d6a190c4aa8211063e3274194821f83b246a205dc0a500ce071423d847d05220a6405d8735233e53dc11082372326077c0ab84b70bea522c10f867d16a201441879620843f511c10f4221814a53dc03381c508fa0a6405d8735053617d4110830f22723684a23867d0dd646a2110c0a500ce11f405d8169053617842f98566838b) (q (ReplayFast.packedGroup 6 0x10c02f87530eb61fc442a93df1ce622ec8bb908e974741f495d872f064a3854a0c94812b4e352a563c6711d960ffc2958de486b7000411e949082631c0438486de800311f400080ad0276039c076823d075a1ad40bc81cd02bd00062018479073e0ebc05680ed24b2467ca1c823d29ba0a3c14b80e7015a08f414d800117462b1c192873a8003457c25b823d02fa055c0568169053603541ad84ed0c2a0c94000866d26be37dc41485a302610d6e275873b06560d6c2fc48979a463b242298eaa8cef010c74145d9a35e19da255c67b0cf21f2444b8c710bb21af43e94089811212aca904e0d80de4b7a425c84b220102b607680ac9b671b2c35f95209977409c81784472045326ea05858709e118e600a9108818b40dcabf8f62815b02b4073823d05360a5c14782ab018a11f42038639268e15240be8d6f1cc918e614e90c521764aec83e83ff181211ec862817d233e3794a0c852b0e5e3b2c27a887f1b650aae2a293f4818b02b4147829701ce08f414d8c9b080603149a3854929ee0aac39d863885574d1ca7b919f047a537414d82ab0a9213dcb069481015e0c6a155c5491e05031614d823d01ce02b414b828f193611e41d68403073e0a74862816901aa32ec27a873b10fe56d47598179006e0cc406288f702de0aac7064eb382fa53dc502815706b532ee14780ad01ce08f47598179006e32ea759c0ad051e0a5c073823d29ba0a7486294811d6651140d184ef0dc93ace34b823d02fa055ca7b919f02d20a6c06a831b1d6618541ad86d324853aceabc800109de3ca264dc407292211fc01b8163193535be00a824c9ac7404c85590a71f92002c81d4d4b800256aa65dc0c5193723dc19e948091ef05e4004905f1ac61aa2398c2ab0a6a14ec854463b8a8a16d2280c6dd1f3e1b92255c4ab079d0d6e765942d291502b605693470a0211e423e80ad047a0a6ca6e94f70c76140405680e7047a100c1d7829729ba11f41ad8d4b0a92093431f80150a5a0f3227bc52109ed14060568501268e0a6c2a0823d29ee524433d86792bed1a3e36b8de08a03039c14b80ad0a021a3c9a38d6f047a0a6c0be8de519760a747c888ba8d1f02b49a380e7052e0a3c0568501047a0a6ca6e817d233e53dca48960d02ba0c5c33c8637080e54cc9f787d305a61afc34a84c52afa31ac43f87310d1d140611e8f4d06b753748cf960d2b0d02b614b80e7015a0d6c28088f6945b1a5493548f7853616dc1ba847908fa0ebc1cf823d01aa506c0b494dd29ee043c76580010cda303c5164501a83608f4a6e919f1d650d6e056828f052e039c1ad40019e7e2d44730851900021d4c3ad90ef10aa23dc64d82cf281d0d6e23e83ad08060ebc11e829b06b63c1401b92930a020514291833f003e0f346a54f05a9ba53dc7a4873b19762b1c8a68c0f150651047824f498dca13bc6a5849b1c423d24336435b88f2100c1d7823d05360ca419e8c0906520cf419894dd233e561c21d81c7158e1494369824d140a0054a0f95b4815b0d6ca0d80ac86b702b414b80e7047a3d3411e829b053a00dc28087050e1a1b7c27a835a9e9b0ca419e80370d693ba627a931e815b08f40be949129ee039c14d8f4d1dd24aecabe8545015a16049804eb3847a0a6c75995869e9b08f4a48829701ce3d3411e949120fa425ca66829d05360d6a7a6d19f29ba561c19881c70e5e14b429291429e9325047a491a508a652da794c87f2b693c46a3d8a689e0b2cb48e08b5c9e071b342ac4eb386ea071a563c5c7158d36861558da1215214ec8534da18a6a14dc8554d9f9b3e36847594d9f968e4e145a04ba985d20bdc5d44b0f9b3e2c3a774c29b270e37921add68106b656b4319923322992b1eb2f942d158d352e7108d2d1a953996862826728ca14a46f283fe8947128caea40cf819e0f7484a4e0d9c1a32d2698c28b2ca251e2696cd311a591d2629f87488c7718ec1ba8e648b671c1c37e85b29d8f414c7b281af1df13ace52784d516c112b698f917d04d21a7425644358ac610d2758c70d0dbd365e03b8d969d4b01dc752822b12993ab611196769d570b147744ea580ee365c4f1431f84560c7a73bc3df07aa3e1a0e8c0ab03a237a249ac93512a939969c386672bf104c66aa81309cbf2c3492d8b548a674fb4aeb8bcf0a664fb26cbc23326052b1e5638d96898f31dc2638c6c80cf02ac01880669cbb244c0d4891e9c97110483f4e498bba103209ec1bf02792aae04c8aaa9c5b1a1c8dc466b8db612ca331c6630cd5270e4e189da9c3b111481a4df389f213f427f8c5e98ab11f431e44c998aa2caa1b0c4c906c1376e88e81f523dd368626984df14912ed65da82929ab7050c99981028e2b1c545a68b6109b22d0238ac7151676133c5a34715899a134c5a946eb8e2a1baa643c14114090c4e1898f6a98e318eca9d867b0cf21f225c9c4bb09a631c2260c4cd0982136464346319ab62e4a264c6310991366602d90929b17176cabe46618bb219826c2c33b2b9d161e1918fd48513161c14442d7866a0b5a023c02f008d04761ac811c849f0b141274a9f844a480a1c4c3550711070e0e1914094ef020497a462d8e5e29da279c33b258512e625c93fc86c30d8454f84f2826318b40984c5b8b7e1704423451390b6144a4fec9fd18ae563c62d4d7b97ba2fa49eb8be69ab70beca3e4d4599e6) (ReplayFast.packedGroup 6 0x4d4424d852d20a210f405382fc852b0a747c082951f3a1dd41f183df1da63e5c0768d5d1ee5267e1d6884387e620aa3cbc0331bbd1dd67a1829d1f020a547ce8e691f361b1e02180290a7a109c1d385550fca35fc6a3955d0aee43bc2f2822b284e4f6a345c3a3221a4ee44214295853a1a2c14a8ed28d173e6c363829d1f0239a4213868b1e851b1e2a2829d1f02388c1eb85b50b023e2a345c04b1ed10a56019848f278e151414a80052812332c6804065a24e2d6c92f80648cc3160424d8c992946007c21e87190a4a1b3c2fb933e8c8701149ab933a892317441f643d1a78a4f9c1ff87072a5d099e3308db683ab084410481de837b183c0b6404faca2013c69841339f7654fc81340d38172512200ec01d1a2a415a00ec01d209a111c81b401da19a110c81a400da526148c006879703923c1400e91db0011007600687972526148c3ba8f0504cd0036782800d02f2019a006c99f03aa003414681c91a0a230c37f801c819b55dc010caad1589007678280311126426c9ba8483090e034c1c68d5a801b267c0de829d1e0a00c4002829f001a38a4248400da68e0a749a592930a4a267c002829f1e9a59440eb81d5039206f40d285231e0a00c49998021003a00340668ccf28ee1c2495d8643191226f41e8868b026500860189333268e0a749a5899f000a3d340eb81d50dca0724782808f0042375c84d92d301622fb44de8fa920fa32245c08cbb264e392c5928b2909861b1a725cf291c962dd417589dc9c971b1c3138e4a9977243c9cd85a10c4e422a5c0cb81264e243c17a88ec97db1b943458cbb18f225b49938bec826740a481390231fea04cc8124f4d839206f4782803100f6417c84d4f4981be3cfe93a81749e53408c80182c320d53c460eb93c69e0b4e7c3a1ccc700091a2e81790290d5e40b2153c74327b5062634582a703113ade5ae829b123d0dbe19e82050422065c6044135889e00bc09a8eb706dd3c0e24493549dd74bdc968405f80be2d02144c08305113ace4b391c1128d3ac623e80011d57388c208437186e20012740d27b168104f615091ce820b041409e42418e66090233bc6771f5939de07c9356848309041a84e73899a0e0a0ffc5c50b4207fa732c6d92c111a468d080868aff1cbcaed45438daa3f2c9c185430afa4e042a087d30afe1a42289d0fd058e144c3f54c2d88a630b2730c3e328d938f62fd84108c2f05ec30b4e318cb65822714c00102724eaa30bc0010c2d38567409007053a405470a8eeb00664d2c8108e31203e38a48004e3187be0f5480e921b202d385680f8e8120020a7480a90071f560014a9f83e307c238548104e29aa7e3eaa711c29d0009385688a901c93e7582c00f871883cf086c3e9928903cd26b61d684868b1327cc20840a58b12029417b82f51359384637281cd21a63ac21a4c0df28c23a9203bc0770691379637f94aa9b9b005c00e93a926a536a65c193a905792e0e5c181e49b4b13dc2a48e109b1b0ebca994d69922636a446f4d538a52148c9448da49a97541c73b8f7b07b23dda61fc4fd09f630fa637d61f053d316e8ba829e906720cc1b74c1d8196417a54ad07d0db90a2660e8289043510be665829e876f03e401385530fe2204c62d884727be10bc1db80bd07dd07a654a8c7b03d231ba694cbd5014229a2680c0ed053e4ea46674495a24e4c7c96a435986b21252638c00108212ece2818bb298d71274a4a4435886a535a60dc83f03f2488a60ac14f05d635925d1c22d0c920bec9dd473985f61ce2563d2150fbe1da44078d6901bd299e2c092aa91ef0b8c30885309177307469448b5916a2f5411689f4916b08d497f485596ba0bd450e476797aa27d417a8b408e0b1c04ae646df8ece0372133c179027604e411b82670036020c30288f684cf09a413380c90e210abe16282ae8cc31984a9641b3844a026c0d943c78c6616a41e3466d890e505424146199f8234fc83445f980020a6c2ae835b86b626e41168b2a8a5f00040a045198dea388a203ca671e210aa61548e28878f168c600435b845e08d44d94255abba1aa4aee837c847b0004243406980d21a8210cc001053649b4000829b2c7d05b62338eca82bf0d5402292728177155412a40ad8e0613bc2329578811b354c2b4400181764d1c076815f047a02b4000821303c6087405d870d067a1c1438983410536506ca40867d0dbe05b423f840709da058c93c83c7011905b60af80010e1a1c1405d941b0dbe4a4c292829d02de1c4c33e833d067e4b3419d839f08f2464410c960302da18643364219916a37320b6cd492c060f8c7188e3d001636320afc0010e0a1c3405d80ad03b2087410c833b2886340205dc001043246f202fd1c116410006076800100be534402f934700be05e40568001047a0a6c0af8407182a06540b180ba82bf017c0bc80ad027204ec000823d051e4c7482f8711039a1ad40cc86a9015a1c4414b823d051e0a6c23f840720fa3c34932815f07e605b202fc0ad24b20a5c14e823d051e02b48cf943929ba343c1ad847b00be33dc36c84ed2c1a17e4195405f853600041ad80ad1a1e467ca1c84b7222a08f423d817d080e4aec563907d051e0faca6e866902d203545d184ed06564fa42fc8c6b218a0f1c297802300be56d415495a718362b7ca148c1880bf05a414d80d50a32398479f89410aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc0b64c0982de30226b5c16f2b6135260b791ec8b0705bc2c14ae782de2b9a39ac16f0e6907360b781cc94c305bc53042bf82de0afa0cfc16f033d1ef60b787bc9a8f05bca234d3b82de59ba1c9c16f072502160b78084821b05bc0864d0782de37a2238c16f08e133de0b7948a99cb05bcb134cb582de582a2e3c16f0b8d32ce0b796148b6705bc2d94c3382de3b2a2c2c16f0b090f260b783c8985305bc84f4c1d82de5252368c16f0da130360b78db697ef05bcac04b8182de5712563c16f25392ac60b7944e941f05bc82f4a0382de3e324f9c16f1c7522560b7889481f705bc07d485782de215a3e9c16f0fa5214e0b78852902f05bc40b477b82de1dea38cc16f0e311c0e0b78702855b05bc15646b582de1ad2354c16f0d5119c60b786708c2b05bc30a45ab82de16aa2abc16f0aad152e0b7854a93d705bc88249c382de33da1f6c16f07d90e2e0b7838a801305bc004421b82de086a106c16f041926d60b792a6936302e41a4498985823852309d18b02de50b42ab431182de184c00f831085a708ac8c4404fac1205bc31b872f000211f423d898904360b4ca2386970d2655f4704829f009e35bc134498988fa00049f7840e911b08c42e180b9158e535a0e0c16f027204ec0e08c1c8447088c8fd4859845e088c53e4519911a158c28c48378132357a3e7c28d15611ee615091008e9352348638c468d4f1c340a086a68e270ec492f470d834a1c344f7961713691c36090812316751aae6e78b708d33005c1589146880b05bcb03413581ee0b0409a439787e60e5a189c803080a50f2025c31300960ebc7b5431380960dcc7b5404b9cb61aac7b783131ee2012c76283e30d31012e1898f710e1a3dbc79d804b1eb51c366b587971ed91a9e14e8f6b1cb61aac0768ec506263dc406a86a68d570e9c7b746a79e76010c73043139cb60c4c9a58ec486273dbc14e8f6b0a8a023c0e883130d333d6ca9f8f3a8c5b0e7c71e462baa9e4d822f9c5f30002262405089ea81b708940dc87830f0a1ddc2dd80db02e50a9e2aa82a6837706ec9d389c505e227720ddc1bb141d174e2e98e48867f19bc14a416f867e0dcc0b745cb8c562fda2c7c06d0c850eae31889c314050cfe1d7816e867b192c538433b8a724bca0b7c16f07560cfc19d800519664cdc00086a7137a0cf4a2690ba867b0cf419f871306760ca44de832b1cca36720b7c3ab02de352419f833b0086001499b80d50002172c047858f0a720e9c0468d470cd226f434c96028b1f4cdc00080d51a92369c2c786a71a764e8c316875b1b121fbc9d290fd1c6d1a9e19f833b268e42ec4de462d9a920b3c19f8171058226c22e5c005266e05bc2e580ed1a0d172e00080d51a920cfc19d808d0cd226f40768ce48b1f023c8f283e1222a38922b8c9bd000241ca1d5ccb51b2a05bc1d58005266e035400085711a92010c2c8833f0676038c6e28d191b0254fc2e28e7308e515c66a486691b8a023602180290a7215541d3808c87573714002933701aa05bc29c8d491b9237bc65a439181ee04b21a0c60f266907161d583ad038a082e23f8481000a34520e2c3ad10560fe44cf846308d20e442b885cb090e082c3e986bf09da15240e2420b890e41841a0833f04160cf438693e90daa1b64316934f0b1e4cc4792889303b9172e1d683ab00022e022b8cdb327d5153e23f8481105634542e887d2855f15048da87d284fb118c9cb403582e200d201fc53b0c06009c3a48c2d224a1aac35387e5007e1f9a05ec99f1b7901c624d8fee807f303401e82230f720abc0c28c290c0603dc1248453005e0d4c05e83090aea211c01f89f30a9e35d201fc03f00e21cf205ec64b066e053c07b8249005e0d4c3e787d10f9a1f0c43a820310b220dc8cb80bd0a9e178c2b8827d0b95003e21387ef0eb61f9487783a70aaa010c9f193db001e4c9461980609aff0e9c6bf4dd3a10206bc78349f3950e21ec8cb41938326129c6e990d88e931d24aba41d18b024fca074c49b294627ca03ec07d01d20742725cfef2a7245f2024c355009138a63f685a3084d37be0218029074e37bc2d18d469bbf399c73f8ebd181a3aa212ac9e104a9375e0f9883b0f022d8a16ec2dd0f612fb6a258bec9b5728242d0871d237d366614b83288507171414147c983b6596a057c531015e1f243714d5b8c2254d2650c1071006050c03a81d91b32032c65040cf819e0f546638d5b019e0f741ea83d92142331c7954d87819e0f541ec8d87053a42826c3c29d1b0d365e076800c9b0f033c1ea83dd1e2a356eb3090668fef13ac9aa40cf8b221fdc790829d019d34c636584f49703001420845f58bea10423fbc0ed0156331c84a83df2162076c83a4289851213d4277848727ca1cbc94e87f6851313d436586bf27ca086a109c2131701087610e82888c2f3c1430b4d1588fa31c2680c5392925019e7828066972713345c94471840e11c2667c3231b0d1cc62c887309977365c7524c9984523ab261dc29b05550c0611a9473000230ea086d3e502190b5e18082d6808f114c0234c4fa18e589208ec12b0239067e0cf948a97db0cecb2c4b81840a583a238c21708e100d61638034844308848fb4b5b98364bf2562ccfb07663ea2335d6690cd507fe38e81fe869308cc93883488eeb36ac03942fd85fa1cac3908c4e85fb2f5c38e8bda814f) (ReplayFast.packedGroup 6 0x310a1edc3ad005a0e7c05e8dfb1c66333456a911915910e1e1cf818f005a480405e8e1f15aa1f943f88387075a37d21c3c39f070a386a05ec18f070e02f42ab83db13e614fc27e8ce7075a342467a910b194927ce05e89f3180b160431d8af989fe13e414d8401186202744b249f38bf6063c2ab83db0a7e02f41cf94830b6e1a9457c8e070db636f22abc3af01790f6e05e818f09fa0eb46f18dd1197214dc1cad10b1b3502f62fd80bc833b155c39a919908ca127410d40bda49630140c7819d070e33c405e8d27072a44546dc43959bba0f6ca8788010ffa20643f983951bb2110c21443bd877a334a1cac3951ba227cc669c3851bc527ce1ca8dd1077b32e41d28de2872b4cd423183bd0a5614b4292839507f227cc23f4c05833a063c29f8cd315ee520c223844d180a0ddc70b85fb06ea389c99a83a11bf130160c7853f033a334c57b844729060f5c05e84fd09f230146998c4108c634f41d08d2a980b067466983d709f613e462185fb180a44542db84111f8e14ba669c387031e334c2238cff0a7e13f427c8d09194a0e9c611846319ea442c6734cd389f2306468483a7194930162fb86cf0b6d2bce2f8940889c713f427c92012a32308a0cec7e9031e0e1c67c924b1baa02f4697819d1c0e2bcc6de419d833a1f943f884e31be22b2466044e395f211340ce87e5102610a470186a5077b4e0c99a40bda4961fa41c3818f09f613e460283bd0056334c6ea845315e237c405e8e07033a0f8427140bda22e02f2669c18f070e1fa492583bd180a14dc5f68cd308a2377488b818f070e1fa49258c050a6e0ef45f68db899a7301429b83bd17da334c400950f07b63352669c3bd180a14dc5f6883519a633566ee91171b71334e27d84f907b654321deccf119f20ef4400951b19be30ec71e43bd8bf620d422985b70d4a0ef4681911519d530166848cd3180a382a271c4e30fd5334e2298de2980b378c29f8af689c706bc2714bed88a62bda57cc4fb09f206741f0844d298d2bde1eb950f0ff6334a57ac3a719910e5e1d68463072d2bce36d8d2f03b213d2578c3a12aea138688c8384870f03b41c343bd89f613e41e984e0870f17ec1c3808f0b224f1c2db86f909f607c410086ed09f24dac642913d12e50e1e01983bc86ef11342298d36831f063c71f8377070e344c56fc5fb2c810e1e1c38e13031e38fc3f4c54503a10e1e1bb818f1c7e0e1c9258dec870f33541eb950f21d21f942138e3886ef063c71f854509f217ec9a581d11a260ddc20185b7070e4dac778818f1c7e15140e88e132696344c1eb8ade870f1be427d81f104021bb427c8c4312e656446424377831e38fc9a58d130a8a07442fd84ff09f613e46308c310b6e02849b58a88831f0e1c1d68387031e384c1bb8ded0f2e344c1f183f315e213fc602418f95e2063c6f6853d29060f543548d130ffe1fa473e80ed001a0a520c7c18f070d2bc671c839f19aa0e9c57843879c020e1c1cf8e3907422bc61b98dec95c700b456a438799aa13fc27e8045070e1fd43ff8ae31a262bc435487971c252bc65718d13006643fc6f64ae389fe13f402283870fe21f940128ad515bf0a746f64ad58a7a4f3a564c4ff09fa01141d183868d530f54a88452989f22f5216ec05d05a649d40b9426585ba21ba0adc26517da1aa4294852d02b6569255ac5b718525822519d14d24660f1a4d3d441168616a45b2490b86fa33923dec199046e05744f587bd07f60f42455c237000204e46e648918462537a41bc27916151d8eb1c9584823b2b8c41b8ad5023a28cc3b18ccb15f11d8e579883715aa134c585890b053248f457a411d956a2c2c485809b15e6135441b8ad5023a269c11581210ec6037c0fa889105321ca457a4763823a269c26a87630f02473241bd23315e504767588db7023a2c2c14f411d95ea04744d38af31616242ca78883f10c620ec4358781107a1ddc57b8ab505f222ac57c8837199628ca08ecaf515e62c2c4858af7047e2b7c23c8af129e220fc431883b10d619243918ab5023a28cc6658af911574e24b16411d9616242ca78883f0b7620ec3c088390f9620f441082331156498404c8af928c24c448c681f503f202d405983230362117456493ff02392b7e57b8af31b6e2bd46d98af715be2bcc24385631616242c3928b57107e218c6e285631616242c3928b57107e218c41c87cb046658bca5c94ed0a322be4378832319962ad45648a3305860c1a6e2d5892c5e2be26dbcaf305322bdc6d9cad51aaa0bdc55a4da7941654f45484b0b851e181a4dbcb0b138a0ba44db4da5a5ba27ca585c2f505de2c2a6ced5e31415181e57992330c0d0f2610d8695079129662d0920a8c0f0a5c1478ad4876f08bc0a886490e4648b43c59257107a20e4022887510120544324822f0f160e7439193070c0e286c92b86010ac2009c1db8dc6837742b40dd493194b224c2183c185060d36568968307030a2a3a2a7c121009505be0b7854e81d305bc074428982de0a2203ec16f00f902be0b780ae855f05bc15740a782de029a0dec16f037919860b7866084cf05bc1334d8982de4a42248c16f092136060b7909a8d2305bc348408782de021a6bac16f1b49079e0b781e698d705bc635454382de150a45dc16f117509560b78254815b05bc056455982de1562255c16f095535be0b7965c82db)) (q (ReplayFast.packedGroup 6 0x255a1d1c4f908f627b40928b36872f12dc0c786f909f613f427c8c7d188237cc0cc83e50802100c0ef8c7f12de08eca718bee870b4d1c001402f870a00bc66643878c120404218437f800613ec27c8c25090e12843e9437789f613e4621428995e6086a133d3c10005082e001854109fe13f427c96690daa17c42fb84ed18ae099c634418f8006063c9a38cd8831f34240c78d03051233d405e8cf1089e082a144c18f1a06000c1d68289088a113c67f8cf10c1e118c8b5927e851332941d6818f1a06000c144953319e10a261d384ff180e304c1e983f319f1063e001818f1b1a33c20c7c18f089233fc68480030c1e071467a83a1070a1fd43ff93431a1a1aa467c8f6109364dec00f84ed08ca1b2c65a418f831e3292105c3a103a713841bf418f831e33d40e0c1c50005063e05e8cf115921fc43f2837f1a1102f66c68003853a000a017c4ff09fa5422001c1c1031e000c1d1802f017a33c46ee8451001a349a05ec02f0746000c0e0818f089a0ddc0068d02805f00bc1d18003077a00a4105800d00060ef40178029031e0f141ed838721d2204c1ec8429041602f40c784ff09f60a240e98e1f072e118c70783d32a360eec61f8d730ade490c4c94289817a38ac70b8289072e381a1edc003077a00bc3f288771c4e00bc1de8029017a063c0e98e3287b302f40c78df903a637fa1e2c0bd031e34dc0e98d40877b0e8c00181c1017a063c27d84f919e2379c6ee86af077a20c49d684e4877b063c3f880bd1bce000c6ee83bd1baa00bc27f84f907b637441f98c56805f00bc65c43bd87b2542a017c003031e00bc2268cc8805f000c66480bd031e0ef401783c4877b0ef41d1800d19510f160e98cd087470e8c07683bd838232921d1c00303820ef40e0818f078a0e8c22680ed1a050e8e014818f0512074c703899f1bf20e8c56491192ae9074e29f81d2878b070405e80ed1a190ef60768cf0870f0e8c56491191859082e0c7853f038202f46868d0303a70f7c41995148007000c0e9820b03b636e2105d3c703a5000e0e98f1103a6000c105838707420e561d18ccc870f267c019921b1b75082e0e98003031e082c1c38cc1074e382a1c3c38709fa13e41ea86a90512544c62087fd08a61fcc6548d33159254aa105c003017a033e66883a71c65000e05e818f09fa13e41c3920100060e541d6899f1816308c271846307aa387a001c18f070e480400180cf014e34ca067c453185a082c1de87e48007063c1c3853f017a000c22980ce877b1fc45648cc4800732a46a08d2f15920f5400140cf817a063c27c8af1186e033c7194395817a063c6958df51bfe114c10582891be10e1e014802f1951074e0e08cf103a633640e080bd1a1a00bc0c78453051233e44cf8cf5041633fc90083a319490a2635487fb2291074e0e080bd1a1a063c27d81d319fe111c214881521ea1fcc67c8ca51592267c67a41d383a6070467541d3821232520e0c1c103a60e541f1952283a72ac40e981c1031e0e1c6ea82891bb210a440a87f310560fcc1de8dd0851307041ca82891bba0f94a91428983a637540e0820b89f613e424d8c6c83a707041ca83dd2a4507060c78395070e023c05e8ab104160f1441581c103a63764300844b1a4e0fec14490fb1b06041c64a8db8851320ac27d84f907ee0fd47f48c4b1886283c653828887f70e541c3882b017a1a741fb83f51fd2283c14481d91b71074e1fd869d09360fdc277867103a636e21fdc4ff07da155c2318dd51ba24f4c3fe87f3077907061c383c51056063c1ca853b005a0f8ca89845307da0fec2488557038234bc6959483074632a2248c3e31bea13e460583a319890fee231846907f60fe42358d33039a36fc01b8ac709e60cc21f6c4fd09f231020e0c18f08a60e1c10583c507da20ac08481c1006e05121f6c82b09020fb423381cd02810fb624381f103fa080427c80e707fa06743978c2714420b744bc43c59562139c0c783950a76377401683e32a26385c66483e3078a00b4a41836b1c0e1f944f987f1159237e2105cab109ce0e541c384f9041637741f18cc918160f161d38e2684170e54352838709fa13e441584ed0416126c1fa84a1078a0fb42d48c4087db1a9427a84ed105613e43de83ed2299082e35284f527d613b41c3882b031e1884558839509fa13e4105869d188231241e8847b2ba6119c2488d8908211a761ee83e31ba9082e1c38ab10d3a118c105469d870e20ac35284f509da4fa437e869d15ee1ef499e4af7a0fa11fa558c38706e5139e0c7844d088611442738dd923ea34ca273c39507ca063c1c384e706e613f427c8dd108c63102273c3e50d5e13ec27c83731a4e042455884e710621fc41de4ab1806e06940a243db89fe4f7c6f14395870e02f41ca83731bcd0e560c7853f070e02f41ca8dff07b6387c23189f31c1e2bdc5f6844d1a824644715941d0a56120424f817b156127ce23183f31be50f6e05e83951bfe063c29f844715ee267c7074395817a38cc016818f0a7e0e1c05e84fb09f20e845789483240211347078e1f1c56126c6124387817a063c27e8387075e0eb46e88da11bc60e5465c4387870e0f6a41ac4e115a90e1e1d68387073e063c29f80bd09fa20d46ff8cd1221636b241ac53f290600b41f18ad50fca1fac3f88835070a37c42ab95171bf1155e27d84f90936) (ReplayFast.packedGroup 6 0x5be27580c708020e7c25b84f907e6126c8a6802f00ae0d8c001861d0df21bcc37684f91a8237fc43981d318e61a7c63b40c7805e015c1b1818f09fe13ec27c8c61018e30c441583e3033a126c2758c5702de21cc6a0416f831e05bc001419d905613fc27c84fb18c20664017818f28720ef2063c4f909fe015c0c78003186220ac1eb83e30202383c57c9668805f015c0c78003005e031c1eb83e30202383c36a84f503b236f2063c003070e0c4c017819d018e485c9b582dd0c1e46440a0800108f217d216ec21109fe13e461880030c1e4cd41ff40c789f230dc08a80030c3a1bcc0fb81f10dda312c1bb8003070e183c0ce84f909fe30c40849191062600bc08a81f103fa08049238199072e1c244fa8341018e258431e82dd08ee302a1a0c00306820e1a0cec4f909fe30c40018387062612740ce839907fa0e8a1ccc003070e183c8c884ff09f230c4189819d09ea076462584b7005e073423781650dce0ffc8708ae50ba254e462381ff176d0e5e501813b019506761c38313093e13e427f8c31000600bc365936b033a0ff45078140870f0c4c0178115000613fc27c83ed186230dc1bf83870d7e12d410881c5278a0ffa1c3c115005e0c4c27c8c3706fe13fc61883ed000613d40e283d086ff13e4001861d0de607dc0f886ed27f6149c62583778f1229f2189c26709f613e427f8c61005e10040678c4284cf13ec27c8c6d00ae3094105c3651885040602b818f07ae0f8470340cf80ae063c00183d707c60f8470796691c0d00be0178101070a0f140178101070a033c10583ed09f244045c4420b87ee0fd40178101070a000c105932d094a129c08a80030c3a07c437684f90fa6283c624942713e9082e1f9802f02020e141f68115031e000c30e81f10dda13e4105826708ea1c1c32c8c891892509c4fa80011de1099e0178101070a13e408a83ed059a015c1b180030c3a07c40fe82010dda05744fa9427189211dc605830f05ba078414b8960841700bc080838506ed0406001858104ce1504080860f23224cb42528c0d236a5022080c0030b02099c01781010416100453342678a821b242fb85b08417015c001802f02020fd40e085810a82099c35e8c0c838313f427c8313184504062c0854112aa16e2017cfe902020fdc1fa802f022a015c0c78a0f070e0704602858104160d941bf43878006187427d81f10dda13e462189f517121284a1387d318910706001810107e64f240678057031e0f8c6ff8e1f1b1e0e1c40a87f315923342080c0032792033c0c78057005a0d4c27f84fd09f2016c0e0882b118e30c41f18c051bfe387c6c78d731c663344080858e82df160457c953a805f000c9e4802f1be6267c985402f80064f2402b84fb09fa0fcc985802f02de30fc1b28c66862713f427c8c4106ca31a20b7c39f27920fcc98584a102dd00be00193c907e64c2c27e84f91846000c9e483f32616033c02b818f09fa13e42008c412cd20f8c6ff8e1f1b1e0e1c40a87f3005d033e0c7800309f613f427c90e10c22514c06783132792328400a9159072e0e641fa83f308064c2c6208c7d12de026c54c84eb07471f4c31e439989460f3402d85231ab64a321cbc82b00064f2427e84f907e64c2c611431380064384a2980cf09f613f41898399263e0e941cb8c2087330e8c001431380064384a2983130c2246441cc83ba878b13fc27c8c3087771bdc27f81f103fa1bb427c847708f231945009525280e2d221ccc00321c21844a298313232219940838115031e07f437684f907ea11e423b877b180a18f43998e75070a27d42e58528870b015c0c783e307c238aa189c4fb09fa13e498f83a507e60eea067c3990006015c1b1838528a618448708313002600541e2865b019e190434b872f282616141fa83cc819f000c2a080ce878b0e7c97584f70a823f8c6ab4313a8a618444018313287a0c94758863c87330e7c0018057070a063c1f1839887774c2c63e43a589fe13ec27c8c608733000ca2990e107320e8e308810721c2464430d866502ca20ac1fa83f70ef608340bd867b090d0e6627f84fb263e30fc617839787e64c2a1c2c61121c24f24650801522b207141cf930b02dd045e0c78057005a0e8441a40bd813625ca02bc057000602f41cf953280af378c1cb8dd5017a015c65c879b073e0e946e883f31aa24f6c1668399022e366a02bc819072e375402b8ddd017a32e400183a51ba227cc6ec838507450e5e0c780571bba0e5c6f380bd000613fc9e98801103245e49a38cb9002e349c1d283851ba209f46ec4397800617ec6f086d71b710e16222842a822f0b3c6c140578006015c6f386d50b6e015c2fd8de680af001405e8057073e20aa02bc0bd031e000c27f84fb09f20e1406a8001072e375434e806f27a615cc45f89f5100a1d7c65c802500ae028caa0811707474d1c693439780020e7c00183f5090e1f4c35f95c2870b555c05ec0bd072e0e8c1dd838d1ba20e146938cb91bc600bc3fc875b192e366a1ddc18f07460eec1decaf908190eee1c280bd09f213fc6938001140232e40b88d9a872f0e8c0c784fd09f20e5c54c8df30806310404d896e872f0e8c05e839709f613f427c8c7d1be613ac2008c41190216dca948c7e872f0e8c05e8385072e37721d1c4fd09f2308c1c280bd1a4e063c27c8c0b18320e8c2438001013a))) (q (q (ReplayFast.packedGroup 6 0x3fac192922d246620e425c8827290a0e641758b6916ee2dd44178b78873317844ee439586ee003c95d872f1fd613ac653816f19ee005c90f41e186ee003cb04865520fa1cbc7f581e109d6329c9b5819902de11c46c4893483c30ddc397800f1c62582432a8239051e0e641ca8feb1996100c0f04399864a4a8c2c1811683c333ec0f09233097107867d48cfb03c247042d183b483c30e641c181e1171a36742b382ef17222b0c5d0880b16d50e662e285c31582181a1cac377070f003c95843859646276c1758b72809f4a7c027895c86ef40cc1bb437f8d7e1b2c10d4377999626f21b2cb5f0a110d0626789ee865f061412c959e843f4a9410f431386ca0a6453f8a7d062629f4000898b065e563c14b8a62865f0cbc4c5885906ca29f41bb8a7f0e520a5c14688f9254228ba197ca8129ea29f41a0832f14c50d06529834106ee29fc53e8001225e23e21bbc29906cb29f49198a62805f47542d685af0a5600bcaff434185d2290a197c29914fe0004189c8f919460c4a18fca0922a6336a189c28d145d0c3637e834f06350b7e1bd86e685631b7c3a842a5833e33dc38c8d9108ca12a20efc3f928f1051e0ef80010512184418686d90dae187414b82a501da03bc0739451041a0c940b282df02824e5c0e0814705620ebca51887f2b6a131402f96171cc63e547bd8f930d8e3d02158c165000212020efc2890dae070c18f8329056251140ef8611061a1b6436686c10a9209340028015215a0a7c9cb866322ea5944189431f8c22347c95c43139152540a152c0ef01ce171a144c6111b25079e4cc898705ee260a0efc61103be079c15e41df83be079e00b90f283bf0c8c2a3861103be316c0ef861105760c8c1858547061a1b6436686c10a06070470c94052086051c82886bb053d077e30882bb0a8e1b6436686c1236a140c6a98e188387152400792ea833b1b2435e8541009e0a22086c001085d013e30585410c7e003e31b800f0d7a013c2d694f910ad013e397800f0d7a013c31b81e6809f003c31b9408801f077c36086350c6e1f4c8ba944d0c6e4a4c0ef86c10fa617342178239001e18d436c943903320cbc0ce8b83054a19e4027832504aa0c9c39793ef22f2004c08683af038656d475c82e51e8e03142228fda85cb23241da4255850e512a0efc6350c6e1cbc0ef869725463ac433c81e70a2a45d4a32940d085e224c11c825483bf1cbc31b8635199651349a3819d03ca1afc92c84b713c244cc33c81e727de45d48da94cb28960a7c11c8ce505ca20ac1d78d2d1c421d9c8e083b4801f08444f086d903bd000e001800e807f000c01f42dd80060c7a16bc00305ad0abe0018b1c84fb000c54340f3800603ca133c0032651087e001878c8417000c3c842038006080a100c0030e9d07f6001878e83ef000c37d41f18006223a0e9c00310990716001884883831b34360821a833b577436c8c58831f08dc8cf81de82df1cbc54a41178d2e30aa080c439276210da067c21f1bc9031e1369004817b4e440fa9546805f1af4157400380065134017405788f62d52017c4f909f600bc02b80bd184a082c27d84f9005e31b205ec4fb09f2031c0178a9d09fe31840c78403017a310a017c0c7031e13fc27c802f1862033c2018ef0819f000c08081c509fe13e40178c310202031c00186f703e207f437680cf093a30dc27a8d31022e4fbc2fa8c4900022d04a0389f4822f13e427e819d1881033e06784ff09f200bc61884fd1882031c9e28c1f07fd033e27c802f181613fc61884fd18820404063818f00061be4376849b09420fd41f9930b17121f4c62480cf188e10442b18717000221844fa8875232d033e27c829b1de100be0c780a1018e015c27f84f914fa2a2401788ff080605ba017c18f00ae13e40638a7d07c613fc54484fd1532040401783630006035408b8411019e0e7cb34838d093635046ff887303a638ca08bc057018e13e427f8a89080205ba080c0c700ae063c27c81010536045c2008201038229f40fb8a748403063c063829b022e100402b84f912c2255c0fbc3e115ea389a0e0c099031d0676232821a822f13fc27c8a891862026c4b2410189fe13e40808c3109f2040408b8c3709f2063c0638ef10806302c00089f514fa13f4620802f00ae0d8c001861d0de607dc3768d212566048c625837f242e1b5c14b8463229e569a08bc4f90202063c0638ef10806000453e800307ea299c08b914d0d2a1f4c243410180060404533838482df29d41b28a90822f00bc0c78d41035e38aa063c0c7005e000c30e86f709f607c410086ed09fa13e408b8c5902de0e146218c4103324d746c481df13ea258411d852913ce1f7c3b482d3181611dc62494bb277505be017811703ca000c27d84f90a821b5c2dc86c50b02491c0808c42822f000c2a180c7000613e40b7826705ba302c08b81c500ae37ec1d38cbc822f031c0b7826700ae070427c82dd186e302c0ce811707290676017805706c6000c6a08873086609f40ce8dfe85bb00bc02b8363031e13e41eb83e31c1e35041f9849b1bfe21cc60c819d874238ca0b7c0c7005e015c1b1818f000613ec27e84f9080205bc63e8c4307c6033c6a083f509da1afc3658c6d04361194439416f818e10041cf84b700ae063c001861d0df21bcc27c84eb02de033c6238c4b0b42383caf985392905) (ReplayFast.packedGroup 6 0x35dc73c8ff91ff63ff47d281ad874e06b207ecedb207901e601f8545007a011c2fd87e9053a01e4126801721b60dd49f0831281e315149498f8521b62cea03cc48f007d011e01f802f091d00f601f85fb007a00bc2db403d807e0a7407887e9007a506c030403d9dde3bdc7798ee11dfa3e2487e87e521d22ce477a80790af60f0424487eb10b61fbc671913926aa3b94023803c81e30a742fd96690a8207447c493470d1e346c0f28312807f03c401f829d1ddd00fe0788e45041603c477d853d06a63b842ba824700520e9c01f963d268e10948f48555008637bc1ac83a504ba4f8c772825b0c060b5442392b50ea603f416e8062807f082c1d3802901e23bec29e83531dc2091c710803f084a45e400b91e9008609ec77280f7074a4f8c12d873d0fca0e1a1d2c3a7005214f43ce90ef0fda0e1e427836b0b460efa1acc3a70a7a4f6c39f8e290f3909ee0a3916321be19a416682a6807f03c410583a71dc23bec2298c2d0fca00fc772835923d100fe162803e84173be4078c0f1084a0a748bc93472b66005c011806123d25924608820b1fbe09b482c420b86a6010c1d3824921de4f6c16690df041609b40b580f71ffd09263a9838684170e9c021824506a63f847e88def15aa03dc048921281e303c414e95b281e30d4c1b1802d04920e947488fe120b238d4123806d04f658f4314803704ba0b343ce91e90eb2010c105806301e21d2a13dc3a51fc201b412383631c6a4164748802d06a630b43f287ef0fce43bc3ad885123d234fc02193db196e09ec39e915d01b203ca1d2c24907c609b47378fdf084e1f94877825d00c20f8c21387e710a21f9487783a70a7e00b41a991e9048a37bc02193db196e036404880d707a5097631482cd27b647a2124c53f005a0d4c12e83e304da39bc7e882490c063f7c21387e523d215546bf8595108d09767ff86031fc2091c748853f005a0d8c1a990591c6a47a469f80430aaa09743ca88470eb60e1e3f2915d013a0daa1acd0ef0aaa4f6c1ac82cd224e3bd21b3c185259d0afe30881470c81082e4f88876839b082c3d98280821f07948d583128187000414d802f03c21b6c1208c3b0d861b542c89473075a100c5cc80c31c623ea41478ac50b861714585961915a6472c57540c380020a6c01781e10db60904a3984831bd602b607183a50b860eaa017c6db005e4d2c776402f815a1b6c36a85fb0d9e00bc7f584b300024cf2056c6db0daa17ec367802f1fd6043c25982410002164427794730a5e018420180c304f22c2c1d78b510cc2127c05685bd07b24854a3440c3821e1b5436d85fb0d9e00bc7f584b3048214bc61d86c317320004a3985911ca21c0c232866508da07348308581018603bc10641cd840a084415f8c0f0ab9043e36a86cf005e3fac04785fb06ea1b6c25b8591199613ac087800118764cf4951828f06ce039c20181cd1ca211b438143679a2e0ebc201811116a20d9a087c5fb0cd500be2fd83df1a2a00bc36a83df1c620e1c2758ccb0bf61b6c36186d5096e164408790d52c0a0d6c04e8e5d18764a8c574840303522d24ac18b5c821f0dd4a0d82ab1a4a303a017c6d507be38c42fd8375005e1b6c35283ed02820f9460782ab021d0f960a080610cd20a741f243ed82d211f42f943e5a05e477c81143df8bf61b6c36a8483000212ca1edcc9d06250f660a08b9500c1050e180822714d100be2fd839f08220004243839f0daa58240178d1527c903c60b480f10236050c03043d381e61cf2062c0c52afe38721e8c1bf039608321e6d2d90282012a1e2cdaf03c90ef6393872119210446088940287772e1c2e543b5856e173c15d43a5938211cc90880e2839f2e040e78d068747022c2568fee874320940e94367800256d45858829035227f46398cbf18d90c2633585b6855f061410187d1061107c626984d914150186030829d1eb901860f88f6700c20abc88a8f5a855f07c42fd8f6683e307c476180ed00c235747ad41f19cb23d941f1802d0a7a0d4c68e83a7084e1f943f790ef0eb60e8406c80d71e7209142aa8d7f00864f6c9f1857700c6053c325827903e2095c86291571ebe1ec43da806f0f86080c39e80fd05b507c6047963a80c339640f88f6700c23b0c14e8f5d005a3d941d28ad50fde1d6c3f290ef0a7a3d8c1f083a11e7203646bf804327b64f8c031814f04da455cb11817483e33d942a281d11ebe39642c880611d860a747ae8f631a3a0e9479c81ad80de54143f7875f035a1f9487490ef0a7200b41f08555008635fc70293db18a615dcaae872301ae053c32585c5055e10842bc83c0814f1edc0f84061998e3d741b3934b1ece0e7cb2380a70fca1fbc877875b00c239621b3cadf198e3d747b18f6707be0d9c7b2861d1e721b1c72c4367998e3d747b283a51ece3d8c1ef853d1f0a0d9c3f287ef21de1d6c1d18e58874b0e9c72c43a3ac8e01821d0ce051e710e6623c906e80c3023c7b28f3900864f8c9ed806100c608ac05b814f1e91029e29e836b06da029c14a829d1eba0f8c1ef8ec31ec61f247ad40a78c3a0a747ae8b511f0a0f8c1ea8ec3014e3d7a1cac62705290e1668d831286ef388c1bb81e1085e332c65d800f2c12195483e8e3119f63ea41ca90971e1a164425b93d723820e140688545055631ba1cacccb06ee003c7188fa919f60e540f08cbb0e5e)) (q (ReplayFast.packedGroup 6 0x11643328465015a4fec26281fe81870a6c2db8375062e100c14b80a520fa030c3978feb0b023c6c7188c3b0b22506c14e83ab140a09e41b4829b2b6a0004a398a551af64b840768d9d00050da600081e1199603b47c4801d2b690c5e14d85b7014a4e1c2a28da4814b000461d8297062e51cc000829b051e03b40528002862f0a6c2db8c3b00020784076800283ff414c746903f03fe40da052c215035639d4a5080a48447000414d89e514d6048459641ff80521a320a2c4790875041e083922900a605120e4c4df2b25069e179822283270f6c1ae8368831f0d3414f4163a6fe0a4a039ca8300e61dd209dc28d023904e647488ed11ba07fc46b4111830a087a064d3af0239031e3288252815318f470a407f80a60324054807f00662dba054c0531a1e2f5411b805329ba04445fd80a92546065c3888bfd02ae031c1da83168153044411b805329ba32b45958b7b17f603245d887c105462ff409c80a9010216ac9b5814917e603ac989912c827300cc06440a9800202a2088c47d01921d0c63840c99d620322074c23729b90396029818e81932fec07280c917a903965958bd50002253404e80531fe208dc14e8be7033242cc4f081e517aa468c08881930c36403c1e086150a5a149432e889710ae16d2064c001129a027459580c900a64d744558be70972189414e8ecd1e5e3c4c80794ce81932cac000894d013a19a40638bfd00a608dc8af86d309d61b6c5f38625053a250469180e908ca414430a40c78b521c6c3528331046e014ca4380c70d72221c43a94dd195a2dec3258674818f1a942994067904a1da422e81f903d6037a028c051018d00c60e480530062360410b80e500cd031e7278ea71d69014e064828d00a502161618fd3018e3b9a029c001010a04ec0648179046e0d4494985230e020a6409c805317d6283a029c211032a066455e805323fa1622042c17901920c8404280cb834e0b9a042c0c90642000409c813b046e1ad40658179037e076466581630532103c23c92930a42148c29294712316199c1a7821b0d460214257416381920a6409c813b046e0004704847d07f61ad2064ceb1019105769c684cf19ba1bbc8834159846a08cc4a840c982ba388c09c813b00020a7c0648159041e283a0aec163084e18f409d81150002191c0ae847908d22cd4173921f15ba0dcc006905d1d26416c7da903d1dfa0f8c3634163873e04e409d800108fe388c0b18397081d058e23f8abd02c6103a213c179046e04e409d80011c46487c14f934701921ad4708442198e6315ca158be682b3056430243fb8196103a024c24500910f0637e83c08113161404442138422084a135c32504d50ef639583bc83c30a6c0f0401f803e1a620b6c21702d90fe6175802e86ab0d5432143ed9766086a1f2c09b1bb50f7e1a18c4e87a7114c28943c18e1231aa1dfcae7136906f610b81bc82db081c0b643ab940a2c2a1c3c3871f263df42208f8e870f536c227939486d3026448b435d81420f6a1acc09d0142240a1a0d27d297d0cbe72692db03ea540441d42ffa40e2cba16ec535054d0b5690e913b2b1509a614382690d26086a13dc71f28b9097626894591bae1422017c02f04ba27648e089f4805f00bc4fd834113e909764fa802f13f60d044fa802f13f609744fb8297247a2382127c22909ae168452c86f1230d011e02383128417114422181b103e61172017c02f049d06b61898141035900be14b88e113ea08cc12e89f7005e27e4391828d1346332c94a85c5016e0c4c8fc9205193e12dc13d402f841600bc16a89d084170c4c10589f513de134414b91c113b1082e105831302821c3402583130e1a05044f786d911c20c4c05580991d9a13444fa420b85aa27444fa82dd0646082a16ec25d05aa274401786970afe3c341558b98805f1a5c1bb8325001e425c0178f0c85ab0b544fa825d05ba10bc146820a85bb0a5c12742d5862627d44f784d105fe09744fb925d11c23664353831284f7164466789d0808f0504023426ba5de070cae8407580ea36a212ec299049f27d4105c9d913de082c8f389fa8417082c4f789f513b20ddc8e58312841727646aa89f4835b1c3403041ab9c8250944dd82f71445069e8d9865f00e906860d08b7d165a0bb45ff41a197522c3a0b5c9e7247655ea039d55b2bde01ca097c99905ea29b207bc35d0d420f3a078d46714c1028e6448cd7034101e6000814104723602023c70d0095006e00a801b112609aa01fd13f0f960cba01ec65b24d100ae0a894f2800700fc2fd80030d1e000c9a38061007e17ec2d9829d008e00f43f490db1d0640a468d9023089e3f5c123806d0cee00ac07c80f7204e3fd43078d25215a35e2015c35300561d143a3873d0eba1dbc3f280a3025e01741b44003853a000c811803f0a8a01e4949806080f3000c817803d007e3a0c14e80470fd2436c2c8811521fa346c3f787730fc6082c7d680031fae010c001902f008e00fc14e803d0fd2436c87e87e521d200b41a9816b204a03e49a68f03204d000e01f829d008e00f43f490db0a8a4a4c0308f85005601e40d781a7012a06ac81b8fdd1d1a411c82b857b21fa1f9407882a11d8e000c7d840f18a7e0d4c0308ffb049e3ec203cc03f0a8a4a4c030829d0fd2011c01e859101e201e407e820b058a416c7da8db120ae3a4c0d6904a8417) (q (ReplayFast.packedGroup 6 0x261178047052e000414d800906ee0bac0f38fa916ea48b4268883b0f0247341724009808e1cbc14b80a5053a00041ec8239001e045c07680e7000609541df800916a220dca404009801e1cbc08b8255001203844499375019e0fb4134928e808f016c14b8001008e03bc3b3829705360864000802f16420f1c8088bce845b0a3c24e4219852e2f6a077c04700b603bc17a8b47008e016c14b80010ece03bc11692490fbe210414b804705ea0ea46b640ef80b60004017407180020a6c42a4047852e01c4198800100b6011a038c05b052e000414d88b501de12dc03881a9078e2f6c5598bd680e32f540388c4a81df03b414b83c501de016c052843107a2078c841819914f501c60d48c47229a0d0202dc29b00b60a5c000835b00e22d845b2828f29422afa038c05b0536269c147829700020d6c14d80d500e22cac5968aaf09a6171452c4071ab3611b202dc297014a0a7410c805b0b5240b4076832b0662358400181d9218a01c45b6883680b7086414b80a5053a0a6c11a83c701da0cac77d80030882016c2018bca846b086414d82351aaa323211ac2190b4627fc3ec80ed0f4a000c12b82708433000414d831f09420bd410c8a21144a470414782348943000414b829b078e2ff460089e9045e0ecc14d8c010b8a128218fc29705360c7c17a84ab17f2128c18f82f505360a5c2558bf90e3a16a42f5885f10d64df45f344ab863e16a4269822f20220fba18fc29700020a6c25589e5063e12b62e2828f13410c7e4f184d3063e189c4ee44ab8b52000414d87212b3628742558a0910be21ac9be8a0a895700042e2828f1351029693280a5015a1cbc41580ad00020a6c255933c89530a74076832b22fa000a1edc28f07b5129e2d18cee894b51fc60144a38b8a0a3c56b44a1851e2b6a1f7c29b06ca508c5854235800208d4ac683ef135d10c614d8a3287a30454073829707a20524218449f8d2222ea24ed62b27ae2b4a248d20d13a912062e4856b018110c6000829b005e22d40ba87770fb61d245ea957117ad04fe02e8430820704fca448103090511d60298376803f0a5c00f43fb87f650f2238d5cb0fb621d4a75446fa5763fac39a43a9853603541d48b2b0e563ada236cb2b1d6e563455c44698a9653fa223ced51f660f8c7d74441873e435c4218bc888433e243f48d60872b04941ca43ff8bfa1cea177cee909e10ba61748a4113060bbc51e42e983ce261c174898483cf0bd41758a50825f2ed40f382f9025d0fbe269802e8703517c091812514910cae076915082c7014c30b40cd819a058a18ac6cb0c79031606280608317171439185ec81c30f44708403180621cbc0c5800f01c22ee44b3801f17ce08c41b2923b1c622d343ed8b971fd61f0c174946318d100c60c583150062007c4b380e118ee0d94045859f013a0cac2db8f08862b2d3400f8be712ce03845dc8c7706ca0cacac287d910d61f5c3e5868700961ba4162931903ea49ec045418b95220d9400f80e117720f2c5a68be724821f7c3c387db0f8606144b3823103620484505818b172e0ba4a31847b18d1062e9208b4d0fbe1e1c0c2823103620484a7a8a0a82774fbc0e040e1803e0a7c1b2801f17ce1cac4b3813b02d22d3417a80770fbe203c3eb82310666232c4668669088e054418a842118ae170c446888329a602e407083f107de0e0429a806f004a08049ec884f21d21cf40c592de862b04ec00f8be7169a0bd4220865b06ca1cac0b480770fb21e9406885dd05160ffcaa1831504350ffe12b83650e5e0ffc63b4447888e3aaa220ceab0882111e23b8c68888304ec5cb8365003e2f9c3958169169a0bd403b87d90f4a1f7c3c387db0f861f5c32992c508822a440908a9112ce08c49c883cb23d511061508be70e560ccc9778c77088e31b422086a0888f1a140e285c318ae5944220c25707ff1684138413b941611f4755401f9d6211041a189dd07820ffc09d844702820d0c4ee873706ca2a445a6812100c20bac5cb828d023a171405b801f22ae559c103835104b22ee419192c118ed007e5a6814115220d0c4ee812100c20bac5cb828d023a02dc19c865b18d205443da8203030a061c5dc8c6d003e515c9cb931f24be353c27a413b88823ac40a0834313ba04ec5488b4d0242018417590ad172d04ee22083ff1d620d0c4ee83c106ca1ca45ab929502750ffe09d844106ca23f44b383ff0115110622083650e6e0a34ab18ccb023a24dc906896c88831104223c365051a10a2220c3650e6e0a34ab18ccb023a2ee49068c768867483408e4429994604721ffc5c50ad90d96639843318e610a454983ff12d20264112808b09aa0a341b2811c885331cc2148432887302c4a244433a4662fa2218c2331ada306c8f1442987fe25a4045809d051a047405b842918f231cc119842b8e3e134c9714429885e0ffe0008a0d052e2fa41ff82971bed109e0a0946900c1103e029919287ff0bd45a743fb80a6200a0cec5b7033a02aa1edcacf1aaa2b821e0cc9919e655a21dac05324b10e5e39794d886d305046da8060811746745e7808b053230e2045d19d179e0a5c4ad828d023a328c61b40838106022c1ff432f9a723c2a18bc4dd01324db2120c4d7065d07fe0c28dc081871cdc7f540ad80020a6c06a80c3075e100c1d696690b6e30a4533819d0dae090433c94730906) (ReplayFast.packedGroup 6 0x3a540248e830002003402580bb1c465134751866f189a16841e940bb8002003402580bb047b4d2c75040bb9d06513475182c7198e3a5422987430cd20004208839f23be0d942cf808a809b0b3c02680ba821f0d4c8b48ae280a30144087423996b635c211ac09d085508be7668ef702e2393a116d2ef064a070c372422389ba4db210ccb9b16a60bb463d41e5936e27745ba82eb164902ae20394c8809f014c8cd4049a05602ac14e9067009e14f4024804b0002388c74f81711f7e010c208839f2ab902ae027829d20ce0f8c6c387971e0d013e84385fb053a419c024804b000208541cf85b70d4a013c2a18309211219a416391de809f17ec2db804f0155067600084108157420414e90670092012c7838dd303ca0f841894049853a506c84380ab1b0e41d47df8001001a3c1c0028049015b0eb42084049a0ce14f42b9806f06ae3a7c0218245004a41b47c88ae30fca1fc4874873d0092448c96f84230bfe11648c8907a81573a7ca0d90871f7e00040068f0707620a7483380050a7a0f8c0558ae30fca1fc4056906d0d1647dc1368136815b0eb49db40ab853a0004002839f276e3e42027c5fb015a02ac0ce804f2c1212ca10ac0011c79084eb248e7c83c33d2c767826d1f31056e11f815a818b3e149cb80c4839b03140454175874a4f8a0a6c315020f4a246ba40398072041a07fc68701fd047e19c81cc81df0e6c2ad924e81db04a408f80b3016a1d52073c4d3294e09ea070d45b1241033e23e8372814b052c0a6874a811b46ccaa1914480e342b421d9542808f2bbc8834009865a012a000c00100e2023407080a5019e2d0462481ad001240bc312808a8013023407080cf053600240008297116a02941ef87d70f96011c19280ed176e000c12b917d24a65472067c08d019d029604680091aaa0234004800101c200bc14d8c472aaa1f5c3e58b41008e1cbc03880a501de045c07680e7176e05d4a7786951886494c0e0c257000505d6275808b188604941a292d118822e240b2821481df02340008078811b01c40048047052e02940008377011a1cbc28084b7238238c467d40e1819e011c052829d000203b40f0807880e30024023829700020a6c070800f28e603bc03881752ada0d9458585a32b1905d60388001008e0384007807880e303bc14b8001008e03840079473028200240ba8cfb00b601c432d804b0b4607042de94be82eb03bc02380e1001e0024000817505ea470497081e7899a263a0bac0ef052e000402380e1001e51cc004829b25c2292c2d1962b051e28a2077c04701c2003c00482970002022c18980ef23961d9a077c04701c2003c00081ac81c31874004829700020a6c046823d073e100c070802f116a0f7c3ef87d7101e44fc6aa8c4918622e8c238828f09022b92070c0ef01c20a6c0468047014a0a74645817501da07866b08003151a0caa0bac29b0012000450e8aa121c60d92077c08d047a100c00480e10b46535448a828f15d5038604680cf9aaa0022046c009008e0a5c00083771cea1eec970812e80f30504030805b8702369a004c04700b6039c004829717ce023401b8078811b0a5c00081e11656278c092806080b70a5c0048b2b0002278c5f3812505362fe4052814117aa34a42d180ed1da100260008009005e00240008297053627942d189dd099a12b41c14009852e0294000829b00122cb402d8a4102822e540768dc31641016e14b8009164a016c2668b2080b70a5c00480470002078486a829b052e2cb42d1828f0bf100261178047014a0a74000800900b61cbc32d80cf011a08e40f0800f01ce03bc25b850d107a1ddc0ba8d65029208346598131042603845a841758116168c1f740ef814a0234023805b0e5e003c08b80e701da00040f08239019e08bc14b829d29de19fc34a80ef245a20f441c87770f9605d4a1c83ab140a05fc9268bae82eb0454070814902e9023602d80470e5e029414b808d096e1404004865b000205045ca804b038216f4067822f24220c4c06ac4d101150236004805b0cb6011c14b800102822e540258e650cd20a5c14e800101aa05045ca8f931ef6398c0468f40819f08bc14b829b019e2fd40f38a6b102212fc9a241e7808e016c05280010536078400780e703ce12dc1b28125261a052410ac0e11966012a0f3c0a5008e016c00780e70002078411c829b019e0a74077801d06c903be00788cf0e5e3072067c04700b61cbc0528695019e003cacc40cf85360d94117829714d61344284883b0f0247345eb405b8012011c14b80010536016c0d58bff1ae220f441080cf17ea03bc53591c506c903be14b829b0472329c0cc80e70826083498a816517e1033e14b829b00b62ffc6b8883d10ea00040d58009019e2fc49908364819f0a5c14d8bff2506033c0738239000206ac052816506fa12a45eb40cf852e0a6c53582232385016e02d822f245a20ec3c08839101244fc41e87bf00120b3402382970002035406780ef0806079c5ec88b9116e2f341478ad10182172416583b70ad5079e14b85a3045903be14b8bc529420f6a02dc22f245a20ec3c08047052e0004067851917b2528402d40cf86ee08549b8812e80b70a3c56c4009845e0a5c000829b0012272c067805b245a20fc43180a5053a03542d194a11d2240ec2f48d1901da111a067cbff1b9e2df202dc6ab17b1))))) (q (q (q (ReplayFast.packedGroup 6 0x203c91283dd011504860908b4d027a0484592800f148a1a545a58513097e32aa090c13d001e050c09087cb0fae1f4442086951c460d94018923b092656f48fc41218d2a1a5c360813d001e048419a413d8532007a090c00f027a1a5434b86c10cfe1c1c0a0804b024236541848359257a2712090c9d30242296a1acc2a105c504f634a86970cfe003c9198baf17ca0c24896813d16e90cd66368bb915224b448968b970542473c0a0854f14150c261b392d1151d03c610480f0815b02b453d41cf839e4f1a08bc18f022d0c060298ff0845b063c116426b82d20f02103c5fb04d506f610381bc8493063c1938733226500a6014824884bb08a412e42af866a0aba162c169079900d62298034857b486447b42ab80a62dba152c9b50b6a33da134c59f13c908be9da9460844f089c14a806105863d3c79b93251cad089e1138e15058203f47da93251d25089e16282c701fa39e49928fa48287089c0a142158e4e1cb464541d194be02642794143860217440a1400b852a3d3c0058f3c803b3e148c8801c839705ec1a681cb0485068e1ac83130ace026439291c304d1063e247818f0dae068c104918d0555068e0c785fb0ad2299c2c4418f891e08542b484b30e0e1bfc2fd938706f2074423e8e3108460a7c217801f045e063c37084ef06f215a49a585fb06ea05040d182b9181e064c4a086610b11063e2fd86db031e0efc643422f8bf6007c104918d243e1b6c0a08545002e0a9450241d1891e074466582aa83a317ec1848379091e15a4259934b270e0dd42a2941b03a2108c14f88c1243e005c15e85890422085c6878d9105c2199c23284c5140a155c117892288470a34155c5fb0556151421144b38bf62ad461486d1096515a62fd857d0c75108e2fd8af3062a593c14f435986b20c4c04c84228aa702842b3454b8762151e26a83e68a2f151c28b82f505d60f5a218d23309250f262d4843086ff183483e4009801213d400cc67906fe4fbc2e68314801317ac23e81410cf219ec1d783ad08ee19a4004863500320f242a587d327de0c521e4c401236a0f2451684c48a971b0434a804b015648cc02d4019873e178400c85fb156900663348f831ef6398c7c98f95008a154c29c85690aee213c6a583e30fe21614766936f003100260a086410bc2183c2a580091dd20d847c18f7b1cc63e4c2a98577112a528c6a545eb88fa050431b847d0bc20cc402545e98c1a58422f0c05b24662e5219fc33f00c107f619c80b703f9174e2d08b8e8ba308c41d44191935228640c889d481c30eb4a724001800203822e7c0011361145e0008516878300041e04031800200c21b4c00106d1171e0008eaa82b300040ac45b98002256209cc0010271063e000818e8b6f00049bb40f1800203c21acc00106b10d76000835c828700040a145b580024d220c9c00103250c2600083088b67000449843cb80020f2a188c001062116c600085d28b5f0004759434980020d222d6c0011ad116260008588885f00042174075800201d203bc00100ed16ae0008cba8b1f000464c4583800239722c0c0011a91132600084c88aff00046a244b3800212ca2bdc001170915e600087708aeb0004436456f800233ca2b3c0011de1157600090448ab7000478f4557800229e22a3c001121d150e00093048a8300046da42278002089a274c00109d114fe00092ec8a5f0004780452d80022a5a14fc001053d090e00082428a5700044714529800223a228cc001113d1456000889c8a27000448d450d80022442281c001124913fe000891289fb000448e44fb8002247a27cc00111b113ce000893a89cf000449e44e5800224e2271c00112651386000893e89b3000446e44d7800223ba263c0011211130600089068973000448644b580022512257c00111d912b60008976895700044b744a9800223f2251c00112d91286000892a893b00044b544938002251a240c001126d11c6000897088db00044ba44478002253a220c001125110c60008960884700044b1441180022462206c0011241102e000892c880f00044b344038002235a1fdc001122d0fbe00088f087db000447343e18002236a1efc00111d50f6e000897e87af000449343d3800223d21e8c00112010f1600088f2876f000446a43ab8002240a1d4c00111fd0e6e000897a871f0004497437d800225f21b9c00111bd0d6e0008948868b00044a6432d80022542195c00111f50c7e0008904862b000420642cf8002250a14dc00112f10a5e0008952851f00044b942898002239213dc001129509a6000895e847b1ca426891d126d904d61ec81a900f102ee2d1808a815b13045c984c6801b003405d404d806e0fea006c00d1c8e0134738826d1d4215143f48e99015a3a6c09a9293009504d60068e4707ae17ec024800109261f94874862a815b0034723804d1ce209b475087e91d320f5c2fd8e83009214e405687e521d24d34244941b009608f4b348e9d235604d41c78e7a847b012c7518bab26aa39ea056c00d1c8e1fa474c83d7005a012429c80010c5a0daa026ce83001a391c1b180011cda001411e8ea107c602b40264255875a0004205404d809215540068e47005a14e41b18e971f220dac19d87e50cde43bc751804d293e39ec1668288847b0d8c00282aa801b08f412a829d001909563cb8e9907aa02ee14e8e94801b) (ReplayFast.packedGroup 6 0x1ca4090823311720ddc008809101ae046c3978009022e38c42878bad01a62dc441e88450546053c13e87c305b20b6c99180f5018d046e167801101220ddc017805900aa2f545eb8729046622dc45c8bd91ae20a6441e855f0ac221d408d8bd1073a146c50d943102ee16549eb411b840e11645eb8bd9059e2f542e3823306ee0a642b0802f1ae2211441c801101ae024402c80550e520e7c45b88b9179a0e3408d932303e607ec0a582010e7a0d541d780291f89046e2e38bcd071a1164167809106ee00bc02c8055073e22dc45c83af0116046c39e8355005240c2008c377059e00bc02c805502422f545eb87290b8e0e7c11988b7117205545ec822f0b9e0a640fc80b3179a157c2b0932302ee11641c683af0116046c008825306aa1fbc73e8fc482ef00bc5ea85c717b235c441e8821073e22dc45c956b17a220b473b839c82ab2f545eb8729059e08cc287803d108903565ea82cf062602640178bd70e5215fc117883b03ea1e0406a82cf062602645b1808a808b2f545eb8729059e171c1cf88b7117205a47588bd9008a2f6c04183130132022c268822f01db03b468540838b8e2f541678479046e014c5e894dd29e219245b8883d02aa208422e8413194e2f4ca57808a808b3ac45ec82cf17aa171c1cf8233116e1684120831308f208dc0298bd129ba53c432493d707662dc441e883f0b7e17040aa882110c6117c22e962f008a15840458417071100f618a819d073e00bc1108bd102a219a41678bd504662f5c916883d104222dc45c803d06f6117c37a864d0c9e52e41d985350b2a4d9201ec12115a2177406883eb0dce08d46c5828b22fa020c2c6803d049605da11ac39f04422f441678bd504662f5c916883d10421f1c0908b7124b6402c1729316844311dc0ce420184fa0804052d3db014a1e72090cbd7059e328c5ea40d381a60484103c3eb062904860908335164213fc0698b2d165604ee269923c824304ec0908b2a82ef14c4159964a82430a4c0bb8b23024226cc17989bd073e034c59684ff1ae220f441c883b104244fc40390ad164e0e74917841306f6088410385dd01a21b9c1458b2107620e8c04e85a3096e0f9a103c0d3165a0a4427f41218612290411a80d3165a13fc59594f11076201c59580d3165a13fc09080990dce2c841d882070a8d08d60698b2d155e171411a4291a6362aba0bbcb2302ee0a4c14889b3165635c441e887509fe08ac0698b2d0e462c949908b27053e0e340698b2d09fe1b9c59083b1013a168c661429189fe0c24520822502ee0a4c0698b2d05222cac14cccaf245a1bd42ec429189fe0c24520822501a62cb4595922d1076201c11a85c50bc62abc09080990dce152c5904235965613fc1848a41044a034c59683b31642081e06985a3165905de14980d3165a13fc58f8177040e26ca0bbc5630e4605dc434887b29f61c5a0bbc76b0efa0b4c0fc8176840f2c841848293163e034c5968563148213fc04d93c71df1034e0698b23080204ea069c4ff01a608d459840d381560a6459580d313660a4c6b88839227e0bfc598820705222c4ca588aae85ff13fc11ac0b916422cac27f80d3136608ac11a42999656034c4d984ff05320a4c3928359163e017417f8b2086b32cac14c82931482034c4d984ff08022c8c6b88b21107e026c9e6429981562cac52080d3053104ee09d8b1e81a72cac09d8b1f06b20c2452084ff08022c84591809b09aa034a1acc7250e3e0a4c19ac0ab16610c26595813b163e11f414987250992143c41d886b107a208423c8b270c922c940298237115a22bc59084cd02fa53740a48b0508ba117ca578413082e2ca46538b31271a46548d8859f0b4a165c28f42ff89fe29045ca83e48243069459584ff06120dec52084c91656063c27f809905fe2c8c1c68b27066a0a4c004872f0242140217fc2ff07e10cd6324878b03f208ba184d26116610a664d984ff16620264930871f25ca2cb46708b2308022c7a0e6c421039904ee1cf85c6824312dc92e40bd8aba0c4a057c4fb16561cac05e40ab8032171a01dc0ab24b9007e004816e80331cbc00480190cfa19140c7816f096e0a6400f800f064e0d0c23e828d061200ec52484fb09962d7464f8ab8807711f423b856f0a1220ec41f87810b7602bc01d8983113213e2057c83f0b7620ec3c084fd1132291a01dc47d0ade142441e8821028200240a8845d08264f1c0c983af1281006623e847700120064718803b0bc216ac0578509246620ec27f89b314822c143c0939d0372026c17240af8b5633ec5aa89b91656459490784e88077063c00484b702dd006623e847700121cbc08b8377031e38c401d86dd0d2a102400c4051969a2c345ac94af16a900ee25b84eb0033581440f8ae8801f00240c78396801318dc1268679001e04ec0048314801f063c39780190c6e18d400a8017007600dc0198679015e153409086690dc61a5421e838700a232d443f85770915002631b800f053200241b843098a8240249d78ca3070104fe8c69157040a2d9a090c1210fa618dc31a91b5006248cc31a8637236a0d940188729061212dc09e85d5001e124cade8bdd101a48941d88a2d08f611dc5ca89dd027e2f1a184c13d0c6a18dc8da8365061200c492e85ae861304f431a8637236a0d942ea800f09522994542857904621cac4f394d30fbe)) (q (ReplayFast.packedGroup 6 0x15402c822b1166172c07a829301562d8401885a1068211447ac40f5a61e499c39c85552be9035e03284fb0456035c27d822b01a60ccc18481d329ae1f7c14f90ad16aa0544101872b08da0b3413c806500aa01640b488b11166063c2e580f50e8243dc2418251015658cc7d941d380ca034c184872b09f608ac0b480d7272229241bb8e8116c1035e18480d30e5613ec06b8b410b4648aa032c0d3061213ec11580650b761f7491d406589f6037404e8b4080af0194524851b16321a1c13382930e3a2c3419b80570fa2074c183865305a22d5423d807880af13ec0328a490a362c6425b8267052608943c3882523920e8402b805a8a37292427d9243096e282418c913510cd099e2d08065161a192c524871d0a362c64133888101fe2d3228dca4909f6490c25b8b4d19d20c64b32406580ca146c58c86870d4a1c546d54529a41a147e1468ab88a370c84a9c43a1961a4c24329841324be2c6438e826710ba2822028cb55161a194c5ac80510d0a0e82287c59b2a851426906850c857f0afcb0d4501a7c6010c3cf44ff8b46038a27ed3c71d9113ce9e3968089df46cc9278147235113560628fd9011511266b7828d0891129636e876514090e16210838482b30c54008832d09aa300c5fd815929d220fc431959715b220ec40384d3094a2f8c27583b116fd13ae2ee80d1089913a61d686e6894b0c5400884d518062fec0ac94e9107e218c252870a89ab2fec196831500220e4c9138a6c872702249b54301a1da17bc51341e3957226a41758ac280430a4c0108a1e8263067404c82d28113022414f84d5021359440414089811204240f14089864e0924399823b031e37940988393011232d40ee83011125078e0c78327253e1c141248733047629dc04481e289ab2a34116917c8727063c1938733049237941c944c9876a0dda262c027025a1db49bc44b38dce020a247c36518ba31dc9ea84a289170d542d0831e88ff11fc04c899b0b420b6a23fc4af08e316841f243199a6a13ea05dc0bb06c9026e04d8319112202cc05a80070ea911b604880b3112100ae09282f5005511960aa812506c91036206842683a3388c0e842159c460852000ce230001118e711861286cb388c1b240319c4600c2213ce23084d04e6711813882d7388c0b541ab9c4606aa0d0ce2303410ef671183bc858b388c162410d9c460432227ce232969101671184048623388c18842fd9c460bf2226ce230b110aa671182a88893388ca4b44479c461562221ce2313490f1e71183c6887b388c92840e39c46038a21bce231f5110be711943e885b388c94d44239c462e7a20bce231d5d10367118eba8813388c8a644019c46177a14fce23053d0f96711852887bb388c52543d59c4613ca1e8ce2316350f367118a5e8783388c4eb439d9c462f021cdce2315750e5e71189aa871f388c5f043899c46318a1c3ce2314450e067118c7e86fb388c55043799c4632121bace2314390dc6711847086d7388c23643679c46111a1acce2308190d5671183d086a7388c53543359c4626ea18ace2317fd0c267118b5c85ff388c5fc42e59c46272216dce23132d0b667118b0085a7388c1cd42cf9c460e3a15dce2306f90a8e7118b8a8533388c56642919c462d92134ce23177509567118afa84a7388c51b42459c462a2a11cce2314ad08d671188a48443388c46942079c4623420fdce23114d07de7118c8a83bf388c4f241bd9c462a6a0cfce23155106767118aa682ef388c5a141619c46311a0aace231449052e7118c00826f388c64141219c46323208dce231785044e7118b02821f388c6484109821200240a641099c460fd418a40d595560f6a063ce2304d227a2041ce23062901f60b082e080e715248b3863e80df0a5c04c8a6e808b01cc92380ac805b0cc40064005800a0a747424005800a063c748400586c639ac7478555048a3a1429e8353000a365c01996470f2e3a241ea8573005a21943f288470bfe513474986030c0239e47458113001a59846bc90ad057500b603084530892113c7498e8b1d1a06f403e40059d0a00140168061268e3a4c60b844d02123a3464a800c800b3a147478e6b1c8a011412b85911fee1554122853d196221f43f287e70fe243bc8748851000a3a1c187912323ee340499c910d0c92170c2f28a07026e1ecc037857325be07dc344810e800b3a14722887d000a1f948748e4504aa0fac1f993d31d1100b67228e85005a14f42c88ff708a611242278e931d163a34307808306d61f943f890e9018e11642318e87224639aa063c43726f612247068e8881070e7c187846308fe10b40ef87d2808b39141368e6e807b02643c380670896110c44c40118b8e00441d78004802300f400885c708fa2f541678bd704662f6caf885330c66011a01ec0110b8e11f45ec8bd7059e2f540418313008a0264158401197aa2f5c39482cf0466143c4228011007a2f62008d36917aa0b3c2e38bd70466048456880d502aa2f6400893d707662f342de80d1071a1b9c063828b26164404a728fef0226067c24d822d0e75031e2e3812117ae2f5416782330e52143c41e808b02aa2f6400893d7179a0ebc1c680d5034a116443a87c3005e0e7c0c78b711ab2475c0a780eb20ee0cf499192af188a423a008c02f059e2f5411980d5078e0ddc11c82cf005e016402a8bd517ae) (ReplayFast.packedGroup 6 0x14cac78293001e0a448f3836480a7013c19a805101a6013c1ac8001007a05dc97083dd00a60a4c007959b0521014e11b80530cd21d4442287e1218e53740d04051809e0d6401e828d07360144149955302ed014602780011c121cdc19a88c30589013e02f805d007a328c027899d051a0142027c03d0002015c0078ca30526013c2d1958f0f9e034a02ec05d009e168c189803d0002015c05d91cb2b12034a02ec03d00be08cc02e800100ae003c149804f0b4608dc0868b3307262cfc23c94f1167a02ec41e8415105e19244109309162a117458492a325de052415982851215017e02785a307f5017602785a307f600f40008057001e0a4c2b1804f0b46063ca7694f10c3a20f46f2958910ea034c28e924f1611015ea20804f809e1c5402b404f8002015c25b818f0dca187494f8705007a003c149804f00ba034cac78d5509f2493c2b8405d851a562426091bb09f1013e0078293096e08cc3a88ca3076620f442286f510ea1f84538804f051a332c6c28a29097e2ada027c00f0526034c1789241009e0ddc097404fa49e013c51e4057807a01748fc82330e524a5402b87cf00bd01761fd805780ae000401e805d0a06019c047835d07061714260828d0992160a033c03d00ba0e0c8f085bd0b86171441d84110982201c06883e70762113202ec729046647e4a088d67013a439c41c883b252a1bc42e185c10b7e51243e588270f4a201c0fa80b3016a001c1f383e906ae0e9c29c806500c6125c1e19541100a1d3402e81890f25018e1ab806307865504874874d0fca1e4c20f836c80cb091c1394063817e1f941b6841d0836452a02ec7a104be09ca02bc03d00ae48f4352871480af00f41fd84d30b424fdc1c188450b8a1f84260834b00b9000601e8063034a000412780570a06367c92e405780ca0fec02b832300ca14340008063034a00f42bd82d480cb01ac01e80630002497426884288003018c01e8057051a0e6c1ac80b7034a00041148241250e0a443b08323007e0f42031c06306b200f402b83dd19960a4419083d10d0e35340bb406380ae019c03183ef1996140a031c067007a1ca4032805700c6332c1468abf0b8a02dcac88b4680c7015c0338a4f064628fc032819324de018a033c03d0d4a019c91e8d9f00ae0c8401e8067259601ac2198b1680d70a3402b406780ca00f42d0805707de0c84286868725f6144a032c057007a08cc1ac83ef19960c842818509051a1302031c28d1451015e01e8051a466034a01ec029007a01944dc805116c2015c23a80e91d6232b202bc03d0612015c0288b61005201944dc818f149202bc25b80ab09de32b202bc05116c200a401e806513720c240c7800f195a46cc9278de5253e070c25b80af14910146014803d00ca26e427d80d304620c2439587630b424924a5f87d90de221ac359866f1d620a4a01ec51f00a200f45b0830909f6171405b8885241a4b0442e8b19149244fc461819722ae1bf45b34051861200f45b085a10e3a13ec0288b190642292418c82252516147a028c309007a14a45b0403d8a3e13ec6658a49044a0c641a18309250e49bc3b08b19099644fc34b813e80530c2427d803d1572171405b802901a61cac11892e9242a09b4448402980520144184818f169a01e46658b610c7a4e34b1a4051807a2ae418480ab0e6e2d8403c88c30642483458c4029861200f455c85c5067200a40c78d0f233e164c11f817d13d6055c03180ab019e2d8401880c50e3a1684028805709362db2031c005005208fc0be8149007a0c2455c85c509f6164c5868d0f233e27ac5aa865304ca010c0b480b700c2009c149806b00c61d5c077876f072204b407580f901e61f1406c806680d7350c717403d851a13ec18480d329ae1f7c3b487db104200a4030800500ca26e40358293086a2cdc23c8b55169a19249de844b007a117422d8153098901ae0328eb1137100a604d89b900ca0a34014405d851a034a014c4fb013626e4115805d022a00a423b8b5500d61ec43bb916480d713ec55c80b7013626e41158309022a0174014847716aa054403680df011e01aa036c22b1e7d00a627d8ab9016e026c4dc822b061200a406f8761227e365c035c1c122ad00a618482930e4613ec55c80b70b8a0ce404d89b90456045403580290f32062c5aa886110ba21a485687c3227e2c348ab864b24ce09f412b82d7038a0a840bf959d163101ae18482930e4601b406984fb157202dc3d68309063216846658b6080530c242b0806d01a613ec55c80b70b8a0ce4002809b1372015402c822b00ba0e7c45888b3031e00dc14e83190122332c5b085a1141240ec42e8869266600a4100806b209d01b627d8ab9016e0c242e28005013626e402c822b022a22c4459872b29ae4ba491088910fae01b489f886f29e6053c052409b89f60c2407a80d329ae1f7c3b4878701ae0a4c3918053149205a402e839f022a22c44598b4d1682026c26d8181036503d60298a4901df0a3418484fb1572171405b8c9f25822c64aaf8b6080bb13ec0028b3700ba26e406b82930612158c029816306323be206bc0cf08fa014c18484fb166e035c06994d70fb6208423d889b061e03bc1bd8e5e81af014c524830909f602ac5b0828d24c62ae2032c4fb0612034c0b480d719f6535c3ec886b0fb61f0c395846d161a053c14f827900ca))) (q (q (ReplayFast.packedGroup 6 0xf2414d405f858e262202ecc0f0001016e14f82790aaa1ab202bc18f1f9e42fc82a90a32a7e3ad2029c25904ea00fc3d1403d8e4618843398cda806b0d940f4849c806700cc01e944d006a515c0618eb10b01011e000858b082e14bc65180cc806b00bc6cb8cc7047600f40ed944d0066093429280752696332c00080350556103c040816d0a4e281405682a9203500d601e81db269600cca26834f005e08ec126852500ea014c00081db199606946638d970b02447c0e7808108ce11ac50289230552022c6ab8d4b1fb2377c6b18047023200d2029cccb047606946638d9729ba440403e82e325a601ec04087070e1e491c07d8a05090a1354154808b12460e7c6a581711bbd00f611d80011b2e00bc46186ff0dfa00cc126944d051a1494607850519ca349403d9268805f00bc19093c6805f4f1c0cb95630dfa150c18e402994762a94651819e800f00bc003837500a605541b284cd007a0b6c2e3839f00ae00a40074057809e0dd41b284cd013a00f416d823503f60e1c39282b101da512201ec36506ea0ddc0d481df064e003c01e83868053001c02783752382077c0298155013a0c8c1e0818500522a7a029c04f000e0dd4119809d2b3610ac0ef8029816e0a341cb4007800e168c0278029013a4f1c0c7805b02823b42028c71d09be0724433888b247100a6003802900a21c8c2d1804f013a015a028c051000e2884399805325de070c08b405380a2001c5108249009e0a340c84051800e0144029828d1351014e027920d110a275442e9285024d01460038a19000e0a344d485c522a900a6003804f00a601740288a1f13c6288439594e106ee0c9400487d700520e4c71889d50f96286496889c680a3001c029805d0b46014202ec28d064e0c8451084911351014e00380531a0a287a029c5a3009e027400380530e3a015e2d5922b13c5014e0038a1f001e2882028c5ab13c607c41a04007809e027402785a32ae6001c028829f00a6332c4d740538276013a003c0830b4601440278233000e171c1c686e707620224073804f00ae014c8fc40579076201c1f38053899a2842003c05300ae285c2e388a30b46013c526805104661ca41cf8393142612ec46284a721ce5124a088839107607d405980b5000e1bc42e085bf104e201c24c849707d214e40314057ab360a344ef4053809e171c029881d0605014e0278051073e014c26984cd09d6022450840538b462934119872923f2129c8739449282220ec0fc80b3016a001c37a85c10b7e1e94403806507d20f9c29c806307620b7c23040518b46014201ec03d00010146027809d009e489c2e3808303ce013cab9898111420e7c1f582330e5247e425390e72822512441e883b0dea17042df81f9016602d40038821100e0fa41f385390762018c373837b071a11844c8404f831e013c1db83e50a82050401793c71b85013e027828d00a6013c39b8057072612bc1f6956300a204e2027c057072612bc027837280af014c1f283ed0e5200041448057095e0ddc004800f0e5e045c19384d906e638c403b8eeb07c1015e23882890002015c313852a80af0fb425e868507ca1ca4a2a86b080a700041f683df007a14aa028c4cf0a55013e29591e707d9011e1608377015100f63348483009e18943348051008e0edc16d94f1107a20e443a8809007a2614332816526160dec24383f1293a2632023c0510cd2015c0299101008e0ddc6aa805f0c96017202fc37726e600ba029c05305720adc32e810b0cd9015e023837700a2063c334822d25de12dc0e181a9005e161c02993730c9626fa028c04700ae014411687f725dd0146023805706ee01443128f0f199601ac02f80670b59017e02f94f1107a21d401e9101137d01ae1bb81df00cf55b40174057808e01440278625076e0b6ca78805f107a2e5443a803d130a199402b8f0f2201015e39986970436328c2d880c8808f013c312806d00ce20ec41f886b10c6011c4cd962d05b5011e04186690c4a0144035806d00ce20f443a803d00ae121c04d8f0f02ca21143f08233022a1c941c68091033200bc26680a52a9a023c0ef80c7008d023e0cc823b117a08340478438814b119402f89e90476083465180d1135d026e312806d00ce20f443a803d2202015a048c62500da019c41e8875007a212c02b406d895e01b441d886b26c600ba036c4af099e5002035c6690e4a1894029805705da0cf443c884100ce12bc267850680cf08cca7892ad02a9015e1f082e525962732028c05100ae12bc03386250e4a0f94283883b107e21ac431962c80af189403382330a1620f443a803d00d6015c172406b80ce48f4035405790361154209866900ad01ae31280670466142c41e881b08aa104c43a803d0cd2014402b89cc80cf014426784af02aa017c4f48ca3051a26ba02fc2f7225d014602884cd005d014639286250cd2141c41e881b10ea115401e841300a20a540a084750352015c02ecccb137d01463348625009e1c94283883d1036115c22a841306c621d401e805080af120c029c9ad261501460c7802f010601440a0898509fa0fcca60405186ee329c030802f2512063c44983cf22a2075c7ec404f82561344a1a8c5110761e0441f85bb00a2014c146804e80a7226420185c50ada00ba028c89907c9013e44c8372807b0bb419e4001807a0004027805101a6) (ReplayFast.packedGroup 6 0xcc03781d9002e01de0018075831e017c14a82c31d823d141368f56803b023400e401780de076419093b30b2642b400b848280df0c841a78033047601bc03b831100ea1c3c1fa82e71afa00dc62c4075871601d203bc06f0066039411d82e1042e316401b8d8080df00cc00b806d01ca0c8400ec0470005005e1cf829d00260004190834f006608ec036866908fa11dc95d867d28ae41f409e86552766005c00e806f037e4a4c01b846f26ea0ab429180a30cae1bac0c78da1000e0bac6d180ad054e21fc02b8fa31e4d01be0ea83bf1409005e000818f23e2001c092839500c20a5417582c3171e024c760401380020d3c019806d051a4d1c14e91790a92004c00b85c718aa18f423b850f02ce101409e84690bd20fd402283fd196501160c780c5008a21fc1fc80570ba60a8a036c5c71996022403b829e806303842e3402b803200ac0368031225d01b600c802b00da01bc14f85c7073e09e40c78011278e02742d18edd075a402c78e406f853e171c037808900ef13a4041406f803200aca78883b0f4a1ca40b485ab053e01bc1a480b100220f1c90885bd0516095c13a406f80320274008406d803200aca78883f0b765564008406785960002018c01900561ca40b485ab053e171c24181bb215a00c431884e90762270427f862e80631ca42d585cf00ce4f5a015c16900560c540189033085d00c6015831506ca1c9400c8169053e171c008809d099a1d442e7825d10760e3c1a9880709d202241d883c707cd00ae0b484831aaa42b421640198b8e00ac1b583670032563c169401986d61cb423b836506e2479c15d8019024a1542015c5c700da0d140378477006200ac255406f80da0d143958169095a0becaaa87db00de120c00087bf068a12b417d81690b5604943128dcb05921ee4205406f880e01b661a806c805700ac000406d892601bc1ad806d07a61ca40b480010b5a01dc14b8377143501de2d0901080df171c2498477065a01b41e9872902d216ac000853f0b5a1894a1383d7220201bc14b85a102b901be2e3847701124dac61e406d8e52171c9198493024646b441e8777049e0a5c0368477065a069c85683d680db05a42d5848306b600248b28e310a2d012e0a1803b0b8e0124036807700de013c1a2847d08f21cac4f384ad09561f6c3ef864910421e1c025820b0b724eea025c34513ce1f7c3c384ad168a06e40c18129009501be03b803b028601b402485c700f6278c23e847917f62fbc391864900fa0204042806f226a1eaa042cbdf0b865644008408189b6004203ec1f503f202e45ef806f0f4e1eac410878708ba06dc22281b080f701dc01d814300da01242e394d30e56279c3ed87df0fb220843c387a500de280423e847918ca317c324869b03ea07e4aa38f23036101de01d814300da171c003836b05fe11f40b582150fb21e940379549071101b602485c723961344036800706ce11f418a872519fa3702036c4d12396171c394925d262237048d6804f04f607d40f98185107a20e441d847d08f20564271882110121e94036806f0c9212d422e924508261c4a024c365009201bc03b923309264f545ee4077880e2f9ca698c5680df0a7cb28825704dd01263d587a910821f7491d843f092500ee05e8099007610c41e5403b8b8e012405e8099009e050c23e803b08f2027c050809500da012c8e5801080db0d6c8e584aa809719242e3839f06d60d1428c851524761f6c4108419008216e400240418eaa057c020845e8093012c04c804902d20da2025c169009601246aa83d880970ea404e8312809305a414f8023005a0034000832900920bac17a869701322944a09812e809314fc28b8d471c6100ee098855b246629b419681590075009614280370396098440b400d80d609e4024800d00da009414e8076804b0034035804900da00942e3839f04f214d414e804b1a7e016c2808ced268e56fa025c29d00d60124006806d04da00b400785c71f6e3e84142806f02d205c412185b30096584c8b8406f87c614d4006839f2aba0eb47dc406d8b8e09e40c78f091dae4f8c1d283af1dfd00b60358279031e0a740168331009201b47848ed702ea3bfa036c06d06620124016829d0002171c13c80770b4201bc17a82f708fe11f406a4077831e1862036c331009200b4000806b0b8e01b403b836700f602641a9407b8b8e0e7c13c818f1e123b5c2d38dfc80ef012403585c7073e09e417a82f7000e144423e884f026243bc9f18ed680db052c17a82f7000e11f4087402380ee45d4047807b0b8e0e7c13c8001049a00b4198929300460124025806d02e20b0430885011f4d01de047807b00ee12dc14387010e1e01ac2e3839f04f2063c2a4824b0cfa0004198808100da0cbc8e0808500fa493c246408f80f601dc25b85d70bb61c3c96e8081238201f4927853f025e49740d54081800239d49278ba480fb32b42b881a124ba52f203bc29d050e01ac0c78077119e01ec19884f32d0a0124006953f23b901ee143806b000501de14385d70bb601ac2e3839f031e4d1c2a482bd22ea184403b86350e0a561c8cf89bd000501de3079347031e0cc4b408e21031e5a14024800d009654fc29c813302e23ef476b81af286501b6024800d0096009c0b882c70a023f0a035c5c7075a1e5c25940678b66038c1bb85a10601019669f903a80c7)) (q (ReplayFast.packedGroup 6 0x4c0218aff001238c40f18078808700f401c8669008e11f4019801b0026001c0278079016e0a6c05580091c620bac2054039807a00cc146804300722bfc14d8c9f024100e600d80390905013e12c804f0de2171415781510701013e12c81850502047c3d78149173a1f3417082a1060900e601e8043030a0a34009800100722bf429680470ab631d401f812b2ac900e600d828d0e6608fcac4804f0072056c01e804300260e7c00093c70aa60144029862506ca047464f840680a700040c784251dbe3cd472a82ed053a168c398873f1e650146572808b04b21894771404f8002063c0a386c10db24d1c94484f7236635bc687829d289a10041fa89c310fe073462482ed1711010e01c803d051a09a42728bbd1596089439185c5016e56445db4039805e00f4019828d0036063c1cf848302d2557c57f829b0242323c63b85c5016e0264112843d2b22000462a862502563b7c79a8efd1caa0a542ce82ed008605e45d3955d05c200e478c4041831e13c40208c9a807b00cc00d8013154a00f452e83232b12003c241403d80260df41468a35007a168c189403d86fa01441d44033851a006c009803306fa0ea451a85a1009e00f452e8051a58e096476c87ae807b0ea41468a35016e0df42e2871d08fa26541359591152216840288a9d007a189c00040518d4a122426184f1075e015a027c01315220df42d0871d051a28d41d48a9915461884324804f14ba00f43ea8a9c809f171419c871d0d0e029c963403d86fa0a3451a85a10e3a0ea4995885d10be44fc435915704ae572425b8cda80671a94146801b006607b40f581ef044a011c25c84ab06d6018c38d85c50c92101c26e8ce9007a221c44088890ac2208489f81c50f52106422f828305021a0c340825b04ee027c80c4041a18a54da019c04f0b52169c020836b013200cc0fb801b0702192438d80130002188c0288007089e054417c936680a30004352839f02d231541b284dd02560a540dc8d970f063b7c72a881b0086557422b404f80820dac1468255016e026401981f70d4a063c0298269005e3bec00082f90c46001c62a8f348083013c00d80510956192428a85190b4200cc3528013031e0e7c02a8095013e120c1e581690c4233a444388210832010431e8ebc80ab013c02885a104ee1ea44448ce9080d014602785a1013209dc2d080510f522224674808a809f168438e8033051a004c57e84ad0ab64a2a019c28d0036004c1cf866908fa04f426e804f0e3a168402a8099012a028404f803309721454255812302a252a42728059247e06d43c186ef0eee208422f841902be05ca02cc5c5095614542d0871d031e07d40c38181051e01643d487b310c609c414185e704ae155419d95c9281647c414e8f7e80b305443bc8889104605cc35b815f0dde117a02ac5a10e3a137413b87a70f561ea441087871112088c0dc81b719b61adc50a844b03e61bbc22e404f89ba063c1c0836b040e088412a800701320c5c19c80b70246036c0a8877f0f0a087c02c8055007e1ea40c38181030609a413783790e7a00bc12b884f2b92502c28891f103c1011e112858f08fa12b2019c0990ab611f4027401d944211f4647401b80260074019837d08ee2a8c39183a908f2006c135828d146a171405b9591062500ce0098477003a00cc0ce83550626554c14682528067004c00e8479003609ac019828d09ae52841894033873e004c23b801d08f2006c019838d07d6063ca788ca3107e16ec18993c7013a168c78e8edd1e62482406e403384d611641468047245a273c41e88390f7e44fc0198a3119460caa019c0331946019451c403389ae122c50394b104ae00cc1e240659946019c08e404784a60d940ce824506aa1d4441c913f1012281ca5880c10b92095c1e6856b006641dc014401b851a006a00ec479003a001a019c18f0b0e0c8c039401d803a11e423b8013051a42b401980210246103439491ad107a1ddc0238c15000100ce23c858f003a0a3400990ad0e4a00cc09184d10a1620f43bb81a7008e3444167404789a242b414680471a22131a023d0ad08f2163c65194a1088100ce8568365023a328c25082f306d100861b2811d1946127200ec479002601e4856847908ee2ab4010401b93020b6c0278ca31329006600c804e80230074009801b01ca001c036818f003200ac2048011013a39d477d401180da004c003802b081216ac14f8279031e00442b294bb2456001414e8032803b004c00d80e5000e01b414e8019003a14cc023808300260a7c2e3808b00da0bf423b965109d20e8c000807105ea04941dd404781ca001c21082f5000100760c7801d1e5a027402b401b8026171c03684b7053a006c334847d0b56001c00c801d008e027400891c118960d040b040478b8e0e7c0c78e531e623b7478b853900b5006e009829f0212004c25b8047053e095c1428287003607640268e4b0899011e009806d003b0f1c8e08408803701b400984ed053a12dc14f8279031e006c00e8483215a11ccb3140339f66019482c401d846e01fca6e83bd04e21ea43ee834729c216dc256401b80264704138815929ce1eaa009c01300660a341da8013006608ec0368d0511861bfc02381dd003601341868f250039011e0c7820f032a065c1738263008e3882009c3210026005e146948080270a342e380130002) (q (ReplayFast.packedGroup 6 0xba467d843703ca08f402540018026002c01d800d00320024a39829f0046003c035839f0002000c12b826f0f4e1eac3d487770f0e1f740038e7502d600546af8a68800f00ac0034003853e0a2c0588003035608bc73a4009801600340088009090642b4009801b053e008c007806b053a05344de83848023004c00583310039003e005829f00d6004401b800b268e0a7c035800d031e005c007802d1c420a14006800b0486205a007c00d031e003c6f283ad0205005ea108037053e0cc40828329004a53f2006c00b053e004c00b804d006e05ec00f800d004a1ad41089586803f004c005803a802f002c14f8013004611f400b8549003e0ffc5fb401f801611f40098017003615248cf801f25d6463a00fc00b053e00c4041401d8076003200dc29f00460cc43668106801b0a7c035800d1dd9005e005829f0026008c687828b04ae050c035847908fa05a41cf829d009600ec0248015128210ec6498029297a48d46564015831e001477e8ef91daa005429d8efa802b0a7c13c805b0a02009c19f401380160a7c03580108017005c00e801502d2002c0178013073e0c8c002800118aa006c001830b053a007c27a8420803f018407e9643004e063c10987ef0eb6007c9df8fb4803f018407e8453044d006e026800b0646005462a834f08fa006c00991b306de283c01086a109e2007a00ec01300160054aaf84f5003900a6000805f053a0a541618f551e6e3d3ca9f8e56803b002c00a955f002e3154000847d047e007400d80130052164c687803300be0a541618f551ea60cfc5394033800212540e383610a4a0a7415f8365043200d491e804e8053013400580152abe005c62a834f08fa006c00991b306de283c00f8021843a469c8ed401f86de18e4017818f0d420d8414e80f72a3e2bb479740178016005411f8351002e007c01081790052552c1868087006e08440cd83ad160d00a60108015047e0d4437f924f0c5100860058015047e0d4438086fd00ba467c6878145063a0e8c226401f802e002c00a955f0036004c0144017802a002c23e955f0c79005600d8483001600bc00d80130e6e04f40238017069a007c2cd800b008e005c009801b005e1cdc09e834d003e19e40a08001011a127c35084f129fe0a748bc846906fe0ad400a835f0089007e0a08001003e0a7433e92bb0caa13d45028f85186634ec03a828500d1007e0a0843b05de007a00bc00b008e006c0098017004200a614680408043002c00d9545002e04f439b835120fa4aec102831b1a76013400fc29d1409005e00580470e6e0d4410282090b36552c18d8709051a4314226400b8036004c0c780290016008401980ab003e4f1c14e8141027a063c01c843b002e040403a849b22a206b201ccb51002e38c49d980748067002c0194021801600a400d80090905002e014847d004213dc11f801d00161ccc00d8013031e562436c86c109de35bca26829d268e1524146919f1a1e111c4e183f5096221fc1dc808b007e0c4a010c029001611f401e80312b12056c000823f003a004c14e8039022a365c0bc8c09006e4a4c00180cb21d614842928399008604740108ca3009f0bb42504043831e0fdc1fe8ac71b0a0ee443f81a31e4d00fe92e8574807300042c993b3007100f611f8013007a0a3401f403d802e164c9d98001002600e69e38076801700a4399801b0026063c01c800b047e11f41b28001007a5624146831102b60a7401f817d094a055c2318b512cc201d201fc0f1181100f6ac48733031e1b6436084ef0891002e00d8483000e00e401487330036004c1cf813d001e02ac004834d024a0504213829505860a3495d82a506223d54438829d001500e601487330036004c0188039007a003c0558009069a4aecab08141084e214c6b593c700e900f60198039807200c400e847d06ca0004268812b007e00f416c90f9053100fe16990f907a900f61148099016e06e43bf8781007e20ec285839c807300c4014801d00260d54129803908fa0674aa9831280731ccc0098007006602ac0049561084e0bac11c40338036120a014c01d002600cc23e8443007200a40cf82bb06ca046c04c81fe80530074019847d0072110c014803d07b61384251818521e2000201ecca3013208bc0fa803d0062370408e403d9b82123a014c013051a00a201cc0130072168401e804314b612a49068233023a4f5c0188a8480874b2c26783c507561a1c310916e807b1684114926127ba3d44240862109cd00e61b2803925b620ec435824105a603fc1ea4039879a06741aa8687162100ce00e801b0026120c09e856f051a00cc01484d10072044c15d8137000e046c19c80b701320544088402980520c7a01cc72909a246b492e800710761384091938e80670a342b792ad099e20ec3d280331c5a00e412783c5194628aa01cc1d104ed00ce2b792ad10761e943c08839227e20f44108845099e1cdc2d085a70b32001c01991830c3a187c33e94570c8a108c01c848b079a06f412981fd04b2117c20c80b704fe06341378097203100e69b6812323920742019c5a10d0e0f3418b83d4803b00cc009839f007a00e4334847d027a010c027829b003a2efc04c8123005e063c03c800102820bac7218ebf1d9e0b74768404f801e02ac0048e31064601e45b582eb13a9011e191800e808700e4146847d0066) (ReplayFast.packedGroup 1 0x171c005829f0026000c016800500120e7c000829f005a01ac334803b1df23b5477e853700b5000e0048013001600340c780011c6205bc25b81350076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32478 : (runProg 6 (evenMask 217) (s32478,get4 s32478 0) p32478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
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
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R Z7577 u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R Z5032 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2062 104),Z5751,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2920 49),Z6599,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7727 u30 30) u116 116),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z5163 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),(R Z5859 u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨(R u63 Z3125 63),(R Z6817 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4765,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,Z5506,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6080,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6984 u30 30),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4906,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1783,Z5607,Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z6410,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3719,Z7632,(R (R u65 Z34 65) u81 81)⟩,⟨Z758,(R Z5053 u112 112),Z758,Z758⟩,⟨Z2095,Z5774,Z2095,Z2095⟩,⟨Z2977,Z6668,Z2977,Z2977⟩⟩,⟨⟨(R u22 Z267 22),Z4049,(R Z7763 u116 116),(R u22 Z267 22)⟩,⟨Z1235,(R Z5187 u112 112),Z1235,Z1235⟩,⟨Z2329,(R Z5942 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R (R Z6837 u30 30) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,(R Z4823 u90 90),Z471,Z471⟩,⟨Z1529,(R (R Z5533 u90 90) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R Z6127 u30 30),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7013 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4955,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,(R Z5643 u112 112),Z1821,Z1821⟩,⟨(R u22 Z2768 22),(R Z6472 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3525,(R (R Z7296 u30 30) u83 83),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R (R Z7657 u92 92) u116 116),(R u1 Z90 1)⟩,⟨(R u79 Z792 79),(R Z5104 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2141,(R (R Z5803 u102 102) u112 112),Z2141,Z2141⟩,⟨(R (R Z3016 u90 90) u106 106),Z6712,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4613 u102 102),(R Z7850 u116 116),(R u15 Z320 15)⟩,⟨Z1291,Z5435,Z1291,Z1291⟩,⟨Z2353,(R Z5999 u68 68),Z2353,Z2353⟩,⟨Z3210,Z6888,Z3210,Z3210⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4849,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5555 u90 90) u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6163,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R Z7064 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z704,(R Z4982 u102 102),Z704,Z704⟩,⟨Z1896,Z5705,Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R Z6519 u30 30),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3572,(R (R Z7351 u30 30) u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z7689 u30 30),(R Z164 u20 20)⟩,⟨Z1063,Z5138,Z1063,Z1063⟩,⟨Z2215,(R Z5828 u112 112),Z2215,Z2215⟩,⟨(R u127 Z3061 127),(R Z6742 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4742 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5469 u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2369,Z6052,Z2369,Z2369⟩,⟨Z3226,(R Z6934 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4872 u102 102) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5583 u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R Z6302 u92 92),Z2658,Z2658⟩,⟨Z3392,(R Z7112 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z720,Z5007,Z720,Z720⟩,⟨Z1942,Z5729,Z1942,Z1942⟩,⟨Z2859,(R Z6558 u116 116),Z2859,Z2859⟩,⟨Z3619,(R Z7432 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3680,Z7588,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z5037 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5756 u102 102),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u49 Z2932 49),Z6616,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,(R (R Z7731 u30 30) u116 116),(R u65 Z238 65)⟩,⟨Z1171,(R Z5168 u112 112),Z1171,Z1171⟩,⟨Z2295,Z5868,Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4800,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1471 u30 30),(R (R Z5512 u90 90) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6091 u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z6990 u30 30),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4911,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1788,(R (R Z5621 u102 102) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2743 113),(R Z6438 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,Z7150,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R (R Z7639 u30 30) u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R Z5088 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2104,Z5787,Z2104,Z2104⟩,⟨Z2986,(R Z6692 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4153 u102 102),(R Z7767 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1256,Z5191,Z1256,Z1256⟩,⟨Z2340,(R Z5959 u68 68),Z2340,Z2340⟩,⟨Z3183,(R Z6846 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z477,(R Z4829 u102 102),Z477,Z477⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5537 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7026,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z680,(R Z4962 u112 112),Z680,Z680⟩,⟨(R u104 Z1845 104),Z5650,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u22 Z2773 22),(R (R Z6484 u92 92) u116 116),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3531,(R Z7322 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R Z7665 u92 92),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5111 u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2145,(R (R Z5812 u102 102) u112 112),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6721 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4653 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1311 u30 30),(R Z5447 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2357,(R Z6015 u68 68),Z2357,Z2357⟩,⟨Z3214,Z6893,Z3214,Z3214⟩⟩,⟨⟨Z512,Z4853,Z512,Z512⟩,⟨(R Z1629 u30 30),(R (R Z5562 u90 90) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6246 u83 83) u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3324,(R Z7071 u30 30),Z3324,Z3324⟩⟩,⟨⟨Z708,Z4988,Z708,Z708⟩,⟨(R Z1918 u102 102),Z5715,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6526 u30 30),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3585,(R Z7360 u83 83),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z194,Z3832,(R Z7695 u30 30),Z194⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5144 u112 112),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 Z2223 108),(R (R Z5839 u106 106) u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,(R Z6747 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z393 88),Z4748,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1395,Z5483,Z1395,Z1395⟩,⟨Z2373,(R Z6056 u92 92),Z2373,Z2373⟩,⟨(R u63 Z3232 63),Z6961,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z565,(R Z4886 u106 106),Z565,Z565⟩,⟨Z1734,Z5587,Z1734,Z1734⟩,⟨(R Z2671 u20 20),Z6312,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3397,(R Z7117 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),Z5011,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1950 u40 40),(R Z5735 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6564,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3635,(R Z7443 u30 30),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R Z7594 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z5041 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5760 u102 102),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2947 113),Z6624,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3881,Z7740,(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5174 u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2304,Z5872,Z2304,Z2304⟩,⟨(R u127 Z3151 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4814 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R Z5519 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6098,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6995,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4915,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R Z5628 u112 112),Z1808,Z1808⟩,⟨Z2753,Z6444,Z2753,Z2753⟩,⟨Z3464,Z7162,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R Z7643 u92 92),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),Z5094,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2109,(R (R Z5792 u102 102) u112 112),Z2109,Z2109⟩,⟨Z2990,(R Z6702 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z300,(R (R Z4405 u90 90) u112 112),(R Z7812 u116 116),Z300⟩,⟨Z1273,(R (R Z5422 u90 90) u102 102),Z1273,Z1273⟩,⟨Z2344,(R (R Z5981 u68 68) u92 92),Z2344,Z2344⟩,⟨Z3198,(R Z6870 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z482,Z4836,Z482,Z482⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5541 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6140,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3292 127),(R Z7034 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4966 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,(R Z5659 u112 112),Z1871,Z1871⟩,⟨(R Z2800 u102 102),(R Z6489 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3539,(R (R Z7339 u83 83) u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7677 u92 92),(R u65 Z129 65)⟩,⟨(R Z938 u20 20),Z5116,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2155,(R Z5816 u102 102),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4709 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1345,(R Z5455 u102 102),Z1345,Z1345⟩,⟨Z2361,(R Z6023 u68 68),Z2361,Z2361⟩,⟨Z3218,Z6899,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z519 15),Z4857,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1655 u92 92),(R (R Z5570 u90 90) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2596 49),(R Z6255 u83 83),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩,⟨⟨Z712,(R Z4993 u102 102),Z712,Z712⟩,⟨Z1923,(R Z5719 u102 102),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R Z7411 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3858,(R Z7704 u30 30),(R u1 Z206 1)⟩,⟨(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),(R Z5148 u102 102),(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30)⟩,⟨Z2231,(R Z5846 u106 106),Z2231,Z2231⟩,⟨Z3089,(R (R Z6782 u30 30) u68 68),Z3089,Z3089⟩⟩,⟨⟨Z406,(R Z4754 u90 90),Z406,Z406⟩,⟨Z1401,(R Z5488 u106 106),Z1401,Z1401⟩,⟨(R (R Z2397 u106 106) u112 112),Z6063,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z6973 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4891,Z579,Z579⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5599 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2701 49),(R Z6340 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3418,(R Z7126 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),(R Z5023 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2002 u40 40),Z5740,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),Z6571,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3642,(R Z7458 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,Z7622,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z5047 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2087,(R (R Z5770 u106 106) u112 112),Z2087,Z2087⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3885,Z7747,(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5179 u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2319,Z5914,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z6831 u30 30) u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z462,(R Z4818 u90 90),Z462,Z462⟩,⟨Z1495,(R (R Z5528 u90 90) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2516 49),Z6112,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3263 127),Z7000,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4919,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R Z5636 u106 106),Z1814,Z1814⟩,⟨(R u22 Z2762 22),(R Z6454 u92 92),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3500,(R Z7170 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7649 u92 92) u116 116),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z5100,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2131 u106 106),(R (R Z5799 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6707 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4519 u102 102),(R Z7837 u116 116),(R u15 Z309 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5427 u90 90) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2349,(R Z5991 u68 68),Z2349,Z2349⟩,⟨(R Z3202 u30 30),(R (R Z6881 u68 68) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z486,(R Z4845 u112 112),Z486,Z486⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5550 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R (R Z7056 u83 83) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4975 u90 90) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1886,(R (R Z5689 u106 106) u112 112),Z1886,Z1886⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6495 u30 30),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3553,(R (R Z7344 u30 30) u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z152,Z3820,(R (R Z7685 u92 92) u116 116),Z152⟩,⟨(R u22 Z1025 22),Z5125,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2189,(R Z5820 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z364,(R Z4737 u90 90),Z364,Z364⟩,⟨Z1362,Z5462,Z1362,Z1362⟩,⟨Z2365,Z6031,Z2365,Z2365⟩,⟨Z3222,(R Z6922 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z543 79),Z4866,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5577 u90 90) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6272 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7106,Z3357,Z3357⟩⟩,⟨⟨Z716,(R Z5003 u102 102),Z716,Z716⟩,⟨Z1932,(R Z5723 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z6547,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,(R Z7424 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3863,(R Z7719 u30 30),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5158 u102 102) u106 106),Z1129,Z1129⟩,⟨(R u108 Z2277 108),(R Z5851 u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3100 108),(R (R Z6806 u68 68) u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4759 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R Z5493 u106 106),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4900 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5603,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2717 49),(R Z6404 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3436,Z7131,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z735 15),(R Z5027 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2009 104),(R Z5747 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2900 88),Z6587,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3651,(R Z7570 u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z7578 u30 30),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z5034,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2063 104),Z5752,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2921 49),Z6607,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7728 u30 30),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z5164 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z5861,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3126 63),(R (R (R Z6818 u30 30) u68 68) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4766,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,Z5507,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6087,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6986 u30 30),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4907 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1785,Z5615,Z1785,Z1785⟩,⟨(R u113 Z2733 113),Z6411,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3454,Z7141,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R (R Z7633 u30 30) u92 92),Z35⟩,⟨(R u15 Z759 15),Z5054,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,(R Z5775 u112 112),Z2096,Z2096⟩,⟨Z2978,Z6672,Z2978,Z2978⟩⟩,⟨⟨Z269,Z4097,Z7764,Z269⟩,⟨Z1236,(R Z5188 u112 112),Z1236,Z1236⟩,⟨Z2330,(R Z5954 u68 68),Z2330,Z2330⟩,⟨Z3175,(R (R Z6838 u30 30) u68 68),Z3175,Z3175⟩⟩,⟨⟨Z472,(R Z4824 u90 90),Z472,Z472⟩,⟨Z1530,(R Z5534 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2526 113),(R Z6128 u30 30),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z7014,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4957 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨(R u22 Z2769 22),(R Z6478 u92 92),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3527,(R Z7303 u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7658 u92 92),(R u1 Z91 1)⟩,⟨(R Z810 u112 112),(R (R Z5106 u90 90) u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2142,(R (R Z5807 u102 102) u112 112),Z2142,Z2142⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6713 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4617 u102 102),Z7851,(R u79 Z328 79)⟩,⟨Z1292,(R Z5439 u112 112),Z1292,Z1292⟩,⟨Z2354,(R Z6000 u68 68),Z2354,Z2354⟩,⟨Z3211,(R Z6889 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4850 u102 102),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1606,(R (R Z5556 u90 90) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6164,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R Z7067 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z705,Z4983,Z705,Z705⟩,⟨Z1897,Z5706,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z6520 u30 30),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R (R Z7352 u30 30) u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,(R Z7691 u30 30),(R Z165 u20 20)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5139 u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2217 108),(R Z5832 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),(R Z6744 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4744 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5474 u102 102) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2370,(R Z6053 u92 92),Z2370,Z2370⟩,⟨Z3227,Z6945,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z556 79),(R Z4874 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,(R Z5584 u90 90),Z1712,Z1712⟩,⟨Z2664,(R Z6304 u92 92),Z2664,Z2664⟩,⟨Z3393,(R Z7114 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z721,(R Z5008 u112 112),Z721,Z721⟩,⟨Z1943,Z5730,Z1943,Z1943⟩,⟨Z2860,(R Z6559 u116 116),Z2860,Z2860⟩,⟨Z3620,(R Z7433 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7589,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R Z5038 u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5757 u102 102) u112 112),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6619 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R Z7732 u30 30),(R u65 Z239 65)⟩,⟨(R Z1181 u83 83),Z5169,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2300,(R Z5869 u112 112),Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4806 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R (R Z5514 u90 90) u106 106),Z1478,Z1478⟩,⟨(R Z2477 u44 44),(R Z6092 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3255 127),(R Z6991 u30 30),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4912 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1789,(R Z5622 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2744 113),(R Z6440 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R (R (R Z7640 u30 30) u92 92) u116 116),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z5090,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2105,Z5788,Z2105,Z2105⟩,⟨Z2987,Z6695,Z2987,Z2987⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4341 u106 106),Z7768,(R (R Z297 u86 86) u102 102)⟩,⟨Z1257,Z5192,Z1257,Z1257⟩,⟨Z2341,(R Z5960 u68 68),Z2341,Z2341⟩,⟨Z3188,(R Z6847 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z478,(R Z4831 u106 106),Z478,Z478⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5538 u90 90) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6135,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R Z7031 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,Z4963,Z682,Z682⟩,⟨(R u108 Z1846 108),Z5652,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2774,(R Z6486 u92 92),Z2774,Z2774⟩,⟨Z3533,(R Z7331 u83 83),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R Z7666 u92 92),(R u1 Z103 1)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z5112 u90 90),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2146,(R (R Z5813 u102 102) u112 112),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6722 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4657 u106 106) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5450 u112 112),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2358,(R Z6016 u68 68),Z2358,Z2358⟩,⟨Z3215,Z6895,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z513 15),Z4854,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5567 u90 90) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6248 u83 83) u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3325,(R Z7079 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z709,Z4989,Z709,Z709⟩,⟨(R Z1919 u102 102),Z5716,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2829,(R Z6528 u30 30),Z2829,Z2829⟩,⟨Z3589,(R Z7361 u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3847,(R Z7696 u30 30),(R u1 Z199 1)⟩,⟨(R Z1075 u81 81),Z5145,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2224 108),(R Z5842 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3073,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u104 Z394 104),Z4749,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1397,(R Z5484 u112 112),Z1397,Z1397⟩,⟨Z2384,(R Z6059 u30 30),Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6970,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z567,(R Z4887 u106 106),Z567,Z567⟩,⟨Z1735,(R Z5594 u112 112),Z1735,Z1735⟩,⟨(R Z2672 u20 20),Z6316,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3399,(R Z7118 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),(R Z5012 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,(R Z5736 u106 106),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),Z6566,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3637,Z7444,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z7595,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z5042,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z5761 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6627,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z251,Z3882,Z7744,Z251⟩,⟨(R u88 Z1216 88),(R Z5175 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2312,Z5882,Z2312,Z2312⟩,⟨(R u127 Z3152 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4815 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R Z5521 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6099,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6997,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4916,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,Z5630,Z1809,Z1809⟩,⟨Z2756,Z6448,Z2756,Z2756⟩,⟨Z3465,(R Z7167 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3745,(R Z7644 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z767 15),(R Z5095 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2122,(R (R Z5796 u102 102) u106 106),Z2122,Z2122⟩,⟨Z2991,(R Z6703 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4407 u90 90) u112 112),Z7813,(R u15 Z302 15)⟩,⟨Z1274,(R Z5423 u90 90),Z1274,Z1274⟩,⟨Z2345,(R (R Z5982 u68 68) u92 92),Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R Z6873 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z483,Z4838,Z483,Z483⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5542 u90 90) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6147,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z7035 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,(R Z4968 u90 90),Z693,Z693⟩,⟨Z1873,(R Z5663 u102 102),Z1873,Z1873⟩,⟨(R Z2801 u86 86),(R Z6490 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3540,(R (R Z7341 u83 83) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3799,(R (R Z7682 u92 92) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z940 u20 20),(R Z5118 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2156,(R Z5817 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6729 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R Z4711 u112 112),Z349,Z349⟩,⟨Z1349,Z5456,Z1349,Z1349⟩,⟨Z2362,(R Z6024 u68 68),Z2362,Z2362⟩,⟨Z3219,Z6900,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z525 15),Z4858,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5571 u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6256 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,Z7103,Z3351,Z3351⟩⟩,⟨⟨Z713,(R Z4995 u106 106),Z713,Z713⟩,⟨Z1929,(R Z5720 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3596,(R Z7412 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3859,(R Z7708 u30 30),(R u1 Z207 1)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5152,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2235,(R (R Z5847 u106 106) u112 112),Z2235,Z2235⟩,⟨(R Z3092 u44 44),(R Z6783 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4756,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R (R Z5490 u106 106) u112 112),Z1404,Z1404⟩,⟨(R (R Z2398 u102 102) u112 112),Z6064,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3239 63),(R Z6974 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4894 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5600,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),Z6343,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R Z7127 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),(R Z5024 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2004 104),(R Z5743 u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),Z6572,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3644,Z7485,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7628,(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z5050,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2089,(R Z5771 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2958 113),(R Z6663 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,Z3886,Z7755,Z262⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5180,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2326,Z5922,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R (R Z6833 u30 30) u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z463,(R (R Z4819 u90 90) u106 106),Z463,Z463⟩,⟨Z1496,(R Z5529 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2517 49),Z6120,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),(R Z7006 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4920,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R Z5637 u106 106),Z1815,Z1815⟩,⟨(R u22 Z2763 22),(R Z6455 u92 92),(R u22 Z2763 22),(R u22 Z2763 22)⟩,⟨Z3503,(R Z7171 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3759,(R Z7650 u92 92),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z787 79),Z5101,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2133 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u90 90),(R Z6708 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4589 u102 102),Z7839,(R u15 Z314 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5428 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2350,(R Z5992 u68 68),Z2350,Z2350⟩,⟨(R Z3203 u30 30),(R (R Z6882 u68 68) u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z496,Z4846,Z496,Z496⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6158 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u112 112),(R (R Z7057 u30 30) u83 83),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4976 u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1892,(R Z5702 u112 112),Z1892,Z1892⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6499 u30 30),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3559,(R (R Z7347 u30 30) u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z154,Z3823,(R (R Z7686 u92 92) u116 116),Z154⟩,⟨(R u22 Z1026 22),(R Z5131 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2210 u44 44),(R Z5821 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z6737 u30 30) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4738,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1364,Z5463,Z1364,Z1364⟩,⟨Z2366,Z6032,Z2366,Z2366⟩,⟨Z3223,(R Z6923 u83 83),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4869 u102 102) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6280 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R (R Z7107 u30 30) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z717,Z5004,Z717,Z717⟩,⟨Z1933,(R Z5724 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6548,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3616,(R Z7428 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R (R Z7720 u30 30) u116 116),(R u65 Z221 65)⟩,⟨Z1141,(R Z5160 u102 102),Z1141,Z1141⟩,⟨(R u108 Z2278 108),(R Z5852 u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3109 108),(R (R Z6807 u30 30) u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4760,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,(R Z5503 u112 112),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6072,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6980 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4901,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1765,(R Z5604 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z6406 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,Z7133,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z736 15),(R Z5028 u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 Z2010 104),(R Z5748 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6591 u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3661,(R Z7574 u92 92),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z7586 u30 30),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z5035,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2075 104),(R Z5753 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2929 49),Z6608,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7729 u30 30),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R Z5165 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5863 u112 112),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4767,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1468 u30 30),(R Z5510 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6988 u30 30),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4908,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,(R (R Z5618 u102 102) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2738 113),Z6412,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R Z7142 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R (R Z7635 u30 30) u92 92),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z5055,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2099,(R Z5779 u112 112),Z2099,Z2099⟩,⟨Z2981,(R Z6690 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R Z294 u86 86),Z4109,Z7765,(R Z294 u86 86)⟩,⟨Z1241,(R Z5189 u112 112),Z1241,Z1241⟩,⟨Z2338,(R Z5955 u68 68),Z2338,Z2338⟩,⟨Z3177,(R Z6842 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z475,(R Z4825 u90 90),Z475,Z475⟩,⟨Z1536,(R (R Z5535 u90 90) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z6130,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z7015,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4958,Z671,Z671⟩,⟨Z1828,(R Z5648 u112 112),Z1828,Z1828⟩,⟨Z2770,(R Z6480 u92 92),Z2770,Z2770⟩,⟨Z3528,(R (R Z7320 u83 83) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7659 u92 92),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5108 u90 90) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R Z5810 u102 102),Z2143,Z2143⟩,⟨Z3018,(R (R Z6719 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4621 u106 106),(R Z7852 u116 116),(R u79 Z331 79)⟩,⟨Z1298,Z5441,Z1298,Z1298⟩,⟨Z2355,(R Z6007 u68 68),Z2355,Z2355⟩,⟨Z3212,(R Z6890 u30 30),Z3212,Z3212⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4851,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5557 u90 90) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6168,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3321,Z7069,Z3321,Z3321⟩⟩,⟨⟨Z706,(R Z4984 u106 106),Z706,Z706⟩,⟨Z1911,(R Z5708 u102 102),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R Z6522 u30 30) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R Z7353 u83 83),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3830,(R Z7693 u30 30),(R Z166 u20 20)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5141 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2218 108),(R Z5833 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4746,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1390 u92 92),(R (R Z5477 u102 102) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2371,(R Z6054 u92 92),Z2371,Z2371⟩,⟨Z3228,(R Z6959 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z557 79),(R Z4879 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1723,(R Z5585 u90 90),Z1723,Z1723⟩,⟨(R Z2669 u20 20),(R Z6308 u30 30),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3394,(R (R Z7115 u92 92) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z722,Z5009,Z722,Z722⟩,⟨Z1944,(R Z5733 u106 106),Z1944,Z1944⟩,⟨Z2870,(R Z6560 u116 116),Z2870,Z2870⟩,⟨Z3632,(R Z7434 u30 30),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,Z7591,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z5039 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5758 u102 102),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6620 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,Z3879,Z7735,Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5172 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2302,(R Z5870 u112 112),Z2302,Z2302⟩,⟨(R u63 Z3138 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4809 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,(R (R Z5517 u90 90) u112 112),Z1479,Z1479⟩,⟨(R Z2478 u40 40),Z6095,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),Z6992,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4913,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1796,(R Z5623 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3462,Z7159,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R (R Z7641 u30 30) u92 92),(R u1 Z42 1)⟩,⟨(R u15 Z764 15),Z5091,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2107,(R (R Z5789 u102 102) u106 106),Z2107,Z2107⟩,⟨Z2988,Z6696,Z2988,Z2988⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4377 u90 90),(R Z7794 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1259,(R Z5418 u90 90),Z1259,Z1259⟩,⟨Z2342,(R (R Z5968 u68 68) u83 83),Z2342,Z2342⟩,⟨Z3189,(R Z6854 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z480,(R Z4834 u112 112),Z480,Z480⟩,⟨(R Z1549 u90 90),(R Z5539 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),Z6136,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z7032,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z686,Z4964,Z686,Z686⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5654 u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2781,(R Z6487 u92 92),Z2781,Z2781⟩,⟨Z3536,(R (R (R Z7332 u30 30) u83 83) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7674 u92 92),(R u1 Z104 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5113 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2153,(R Z5814 u102 102),Z2153,Z2153⟩,⟨(R u63 Z3030 63),(R Z6723 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4659 u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨Z2359,(R (R Z6019 u68 68) u116 116),Z2359,Z2359⟩,⟨Z3216,Z6897,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z517 15),(R Z4855 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u88 Z1646 88),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2594,(R (R Z6250 u30 30) u83 83),Z2594,Z2594⟩,⟨Z3326,(R Z7096 u30 30),Z3326,Z3326⟩⟩,⟨⟨Z710,Z4990,Z710,Z710⟩,⟨(R Z1920 u102 102),(R Z5717 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6530 u30 30),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,(R Z7387 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3848,(R (R Z7702 u30 30) u116 116),(R u1 Z200 1)⟩,⟨(R u22 Z1086 22),Z5146,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2225 108),(R (R Z5843 u106 106) u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3082,(R (R (R Z6768 u30 30) u68 68) u83 83),Z3082,Z3082⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4750,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1398,Z5486,Z1398,Z1398⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6060 u30 30),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R (R Z6971 u30 30) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z573,(R Z4888 u106 106),Z573,Z573⟩,⟨Z1736,Z5596,Z1736,Z1736⟩,⟨(R Z2673 u20 20),Z6328,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3413,(R Z7120 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z728 15),(R Z5017 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1990,(R Z5737 u106 106),Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),Z6567,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3639,Z7445,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7596,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z5043 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,Z5763,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6628,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3883,(R Z7745 u116 116),(R u22 Z255 22)⟩,⟨(R u88 Z1218 88),(R Z5176 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2313,(R Z5890 u83 83),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R (R Z6829 u30 30) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4816 u90 90),Z459,Z459⟩,⟨Z1491,(R (R Z5523 u90 90) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6100,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6998 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4917 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R Z5633 u106 106),Z1812,Z1812⟩,⟨(R u22 Z2757 22),(R (R Z6450 u30 30) u92 92),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3467,Z7168,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R Z7646 u92 92),(R u65 Z68 65)⟩,⟨(R u15 Z768 15),(R Z5098 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2128,(R (R Z5797 u102 102) u106 106),Z2128,Z2128⟩,⟨Z2992,(R Z6704 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z305 15),Z4423,(R Z7815 u116 116),(R u15 Z305 15)⟩,⟨Z1280,(R (R Z5424 u90 90) u106 106),Z1280,Z1280⟩,⟨Z2347,(R (R Z5986 u30 30) u68 68),Z2347,Z2347⟩,⟨(R Z3200 u30 30),(R Z6879 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z484,(R Z4840 u102 102),Z484,Z484⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5544 u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6148,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z7036,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4970 u90 90) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1875,(R (R Z5673 u102 102) u106 106),Z1875,Z1875⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6492 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3542,(R (R Z7342 u83 83) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z146,Z3800,(R Z7683 u92 92),Z146⟩,⟨(R Z941 u20 20),(R Z5120 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2159 u44 44),(R Z5818 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6730 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4733,Z353,Z353⟩,⟨Z1355,(R Z5457 u106 106),Z1355,Z1355⟩,⟨Z2363,(R Z6027 u68 68),Z2363,Z2363⟩,⟨Z3220,(R (R Z6920 u83 83) u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z531 15),(R Z4859 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5573 u90 90) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6260 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z7104 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z714,(R Z4998 u112 112),Z714,Z714⟩,⟨Z1930,(R (R Z5721 u102 102) u112 112),Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,Z7413,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3860,(R (R Z7709 u30 30) u116 116),(R u1 Z211 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5153 u112 112),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2241,(R (R Z5848 u106 106) u112 112),Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R Z6784 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4757,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,(R Z5491 u106 106),Z1406,Z1406⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6067,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z6976 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4898 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1761 u102 102),(R Z5601 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2707 49),Z6348,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,Z7128,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5025 u102 102) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2006 104),Z5744,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6579,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3645,(R (R Z7567 u30 30) u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7629,(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R Z5051 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2090,(R Z5772 u106 106),Z2090,Z2090⟩,⟨Z2965,(R Z6664 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u22 Z263 22),(R Z4033 u112 112),(R Z7756 u116 116),(R u22 Z263 22)⟩,⟨(R u88 Z1228 88),(R Z5183 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2327,Z5930,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z6835 u30 30) u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z465,(R Z4820 u90 90),Z465,Z465⟩,⟨Z1497,(R Z5530 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R Z6121 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z7007,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4952 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R Z5639 u112 112),Z1817,Z1817⟩,⟨(R u22 Z2766 22),(R Z6456 u92 92),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7651 u92 92),Z88⟩,⟨(R u79 Z789 79),(R Z5102 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2134 u106 106),(R (R Z5801 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6710,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4593 u102 102) u106 106),(R Z7841 u116 116),(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5429 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2351,(R Z5995 u68 68),Z2351,Z2351⟩,⟨Z3208,(R Z6883 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R Z506 u90 90),Z4847,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5553 u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6159 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7058 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z702,(R Z4977 u90 90),Z702,Z702⟩,⟨Z1893,(R Z5703 u112 112),Z1893,Z1893⟩,⟨Z2806,(R Z6503 u30 30),Z2806,Z2806⟩,⟨Z3561,(R (R Z7349 u30 30) u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7687 u92 92),Z159⟩,⟨(R u22 Z1027 22),(R Z5134 u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2212 u44 44),(R Z5822 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6738 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4739,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,(R Z5464 u102 102),Z1366,Z1366⟩,⟨Z2367,(R Z6040 u83 83),Z2367,Z2367⟩,⟨Z3224,(R Z6930 u83 83),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z545 79),(R Z4870 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5581 u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6284 u83 83) u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3375,(R Z7108 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z718,(R Z5005 u106 106),Z718,Z718⟩,⟨Z1934,(R Z5725 u106 106),Z1934,Z1934⟩,⟨(R u127 Z2852 127),Z6555,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,(R Z7430 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,(R Z7721 u30 30),(R u65 Z225 65)⟩,⟨Z1148,(R (R Z5161 u102 102) u112 112),Z1148,Z1148⟩,⟨(R u108 Z2288 108),(R Z5853 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6808 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4761 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1415 u20 20),(R Z5504 u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6078,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6981 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4902,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1770,Z5605,Z1770,Z1770⟩,⟨(R u113 Z2727 113),(R Z6408 u30 30),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,(R Z7134 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z737 15),(R Z5029 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2013 104),(R Z5749 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6592 u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3663,(R (R Z7575 u92 92) u116 116),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z7587 u30 30),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z5036 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R Z5754 u102 102) u106 106),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u49 Z2930 49),Z6615,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R (R Z7730 u30 30) u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z5166,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),(R Z5865 u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨(R u63 Z3128 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4799 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1470 u30 30),(R Z5511 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6090 u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6989 u30 30) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4910,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1787,(R Z5619 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2739 113),Z6436,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,Z7148,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z7637 u30 30) u92 92),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z5056,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2102,(R Z5785 u112 112),Z2102,Z2102⟩,⟨Z2984,(R Z6691 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R Z295 u102 102),Z4111,(R Z7766 u116 116),(R Z295 u102 102)⟩,⟨Z1254,Z5190,Z1254,Z1254⟩,⟨Z2339,(R Z5956 u68 68),Z2339,Z2339⟩,⟨Z3182,(R Z6844 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z476,Z4827,Z476,Z476⟩,⟨Z1542,(R Z5536 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2528 113),Z6131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z7023,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R Z4959 u106 106),Z676,Z676⟩,⟨Z1834,(R Z5649 u112 112),Z1834,Z1834⟩,⟨(R u22 Z2771 22),(R (R Z6482 u92 92) u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3530,(R (R Z7321 u30 30) u83 83),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7663 u92 92),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5109 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2144,(R (R Z5811 u102 102) u112 112),Z2144,Z2144⟩,⟨(R u63 Z3019 63),(R (R Z6720 u30 30) u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4633 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,Z5446,Z1304,Z1304⟩,⟨Z2356,(R Z6008 u68 68),Z2356,Z2356⟩,⟨Z3213,Z6891,Z3213,Z3213⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4852 u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5558 u90 90) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6244 u83 83),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,(R Z7070 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z707,(R Z4987 u112 112),Z707,Z707⟩,⟨Z1912,(R Z5710 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2820 63),(R (R Z6524 u30 30) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3579,(R Z7356 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3831,(R (R Z7694 u30 30) u116 116),(R Z167 u20 20)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5143,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 Z2219 108),(R Z5838 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,(R Z6746 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4747 u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5482,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2372,(R Z6055 u92 92),Z2372,Z2372⟩,⟨Z3229,(R Z6960 u30 30),Z3229,Z3229⟩⟩,⟨⟨Z562,(R (R Z4885 u106 106) u112 112),Z562,Z562⟩,⟨Z1733,(R Z5586 u90 90),Z1733,Z1733⟩,⟨(R Z2670 u20 20),Z6310,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3395,(R Z7116 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z723,Z5010,Z723,Z723⟩,⟨(R Z1948 u40 40),(R (R Z5734 u106 106) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2881 u24 24),Z6563,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3633,(R (R Z7441 u30 30) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3686,Z7593,(R u1 Z15 1)⟩,⟨(R u79 Z747 79),(R Z5040 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5759 u102 102),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2946 113),Z6623,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z3880,Z7739,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5173 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2303,(R Z5871 u112 112),Z2303,Z2303⟩,⟨(R u63 Z3140 63),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4813 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,(R Z5518 u90 90),Z1480,Z1480⟩,⟨(R (R Z2479 u40 40) u44 44),Z6096,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z6993,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4914 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1797,(R Z5624 u102 102),Z1797,Z1797⟩,⟨Z2750,Z6443,Z2750,Z2750⟩,⟨Z3463,(R Z7160 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z7642 u30 30) u92 92),(R u1 Z44 1)⟩,⟨(R u15 Z765 15),(R Z5093 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,(R Z5791 u102 102),Z2108,Z2108⟩,⟨Z2989,Z6700,Z2989,Z2989⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4379 u90 90),(R Z7795 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1260,(R Z5420 u90 90),Z1260,Z1260⟩,⟨Z2343,(R Z5972 u68 68),Z2343,Z2343⟩,⟨Z3194,(R Z6855 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z481,Z4835,Z481,Z481⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5540 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7033,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,Z4965,Z689,Z689⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5656 u106 106),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2790,(R Z6488 u92 92),Z2790,Z2790⟩,⟨Z3538,(R (R Z7333 u83 83) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7676 u92 92),(R u65 Z127 65)⟩,⟨Z937,(R Z5114 u90 90),Z937,Z937⟩,⟨Z2154,(R Z5815 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3035 63),(R Z6727 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4665 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z5454,Z1343,Z1343⟩,⟨Z2360,(R (R Z6020 u68 68) u116 116),Z2360,Z2360⟩,⟨Z3217,(R Z6898 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z518 15),Z4856,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u88 Z1647 88),(R (R Z5569 u90 90) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2595 49),(R (R Z6252 u30 30) u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩,⟨⟨Z711,Z4991,Z711,Z711⟩,⟨(R Z1922 u102 102),(R (R Z5718 u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6532 u30 30),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,(R Z7393 u83 83),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3854,(R Z7703 u30 30),(R u1 Z201 1)⟩,⟨(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),Z5147,(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30)⟩,⟨Z2230,(R Z5845 u106 106),Z2230,Z2230⟩,⟨Z3086,(R (R Z6781 u68 68) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4753,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,Z5487,Z1400,Z1400⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6062,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6972 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z576,(R Z4890 u112 112),Z576,Z576⟩,⟨Z1737,Z5598,Z1737,Z1737⟩,⟨Z2700,Z6336,Z2700,Z2700⟩,⟨Z3417,(R (R Z7125 u30 30) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5022 u102 102) u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z2001 u40 40),(R Z5739 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6568,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3641,(R Z7450 u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,Z7611,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z5046,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2086,(R Z5769 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3884,Z7746,(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5177 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2318,(R Z5906 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R (R Z6830 u30 30) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z460,(R (R Z4817 u90 90) u102 102),Z460,Z460⟩,⟨Z1494,(R (R Z5525 u90 90) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z6108 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6999,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4918,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R (R Z5634 u106 106) u112 112),Z1813,Z1813⟩,⟨Z2761,(R (R Z6452 u30 30) u92 92),Z2761,Z2761⟩,⟨Z3498,Z7169,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3756,(R Z7648 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z785 79),Z5099,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2130 u106 106),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,(R Z6706 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z4517 u102 102),Z7817,(R u15 Z308 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5426 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2348,(R Z5990 u68 68),Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z6880 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z485,(R Z4842 u106 106),Z485,Z485⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5547 u90 90) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z7055 u83 83),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4972 u90 90) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1885,(R (R Z5676 u102 102) u112 112),Z1885,Z1885⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6494 u30 30),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3543,(R (R Z7343 u30 30) u83 83),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z150,Z3813,(R Z7684 u92 92),Z150⟩,⟨Z1023,Z5124,Z1023,Z1023⟩,⟨(R Z2162 u44 44),(R (R Z5819 u106 106) u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6735 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,Z4736,Z354,Z354⟩,⟨Z1356,(R Z5460 u112 112),Z1356,Z1356⟩,⟨Z2364,(R Z6028 u68 68),Z2364,Z2364⟩,⟨Z3221,(R (R Z6921 u30 30) u83 83),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z539 79),(R Z4864 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5575 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6264 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,Z7105,Z3355,Z3355⟩⟩,⟨⟨Z715,Z4999,Z715,Z715⟩,⟨Z1931,(R Z5722 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,(R (R Z7423 u30 30) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3861,(R Z7710 u30 30),(R u1 Z212 1)⟩,⟨(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),Z5156,(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30)⟩,⟨(R u108 Z2276 108),(R (R Z5849 u106 106) u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3096 u44 44),(R (R Z6790 u68 68) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4758,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5492 u106 106),Z1407,Z1407⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R Z6978 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4899 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1762 u106 106),Z5602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2712 49),(R Z6401 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3434,Z7129,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z734 15),(R Z5026 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2007 104),Z5746,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2899 104),Z6580,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3649,(R Z7568 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R Z7631 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z5052 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2093,(R Z5773 u106 106),Z2093,Z2093⟩,⟨Z2971,Z6667,Z2971,Z2971⟩⟩,⟨⟨(R u22 Z264 22),(R Z4035 u112 112),Z7758,(R u22 Z264 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5186,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2328,Z5938,Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z466,(R (R Z4822 u90 90) u112 112),Z466,Z466⟩,⟨Z1499,(R Z5532 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z6124 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z7012,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4953,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,Z5640,Z1818,Z1818⟩,⟨Z2767,(R Z6464 u92 92),Z2767,Z2767⟩,⟨Z3506,(R (R Z7295 u83 83) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R Z7656 u92 92),(R u1 Z89 1)⟩,⟨(R u79 Z790 79),(R Z5103 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2135,(R Z5802 u102 102),Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u106 106),Z6711,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4605 u102 102) u112 112),(R Z7849 u116 116),(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),(R Z5430 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2352,(R Z5996 u68 68),Z2352,Z2352⟩,⟨Z3209,(R Z6885 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R Z507 u106 106),Z4848,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5554 u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6160 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z7062 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z703,Z4980,Z703,Z703⟩,⟨Z1894,(R Z5704 u112 112),Z1894,Z1894⟩,⟨(R u63 Z2808 63),(R Z6511 u30 30),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3566,(R (R (R Z7350 u30 30) u83 83) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z7688 u30 30),(R Z162 u20 20)⟩,⟨Z1049,Z5135,Z1049,Z1049⟩,⟨(R Z2214 u44 44),(R Z5824 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6739 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4740,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1383,(R Z5466 u106 106),Z1383,Z1383⟩,⟨Z2368,Z6043,Z2368,Z2368⟩,⟨Z3225,(R Z6931 u83 83),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),(R Z4871 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5582 u90 90) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R Z6292 u83 83),Z2652,Z2652⟩,⟨Z3380,(R Z7110 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z719,Z5006,Z719,Z719⟩,⟨Z1941,(R Z5728 u112 112),Z1941,Z1941⟩,⟨Z2855,Z6556,Z2855,Z2855⟩,⟨Z3618,(R (R Z7431 u92 92) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,(R Z7722 u30 30),(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),(R Z5162 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z5857 u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨Z3124,(R Z6816 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z424 1),(R Z4764 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5505 u112 112),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6079,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6982 u30 30),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨Z1782,Z5606,Z1782,Z1782⟩,⟨(R u113 Z2731 113),Z6409,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3451,Z7135,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z738 15),Z5030,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2029,Z5750,Z2029,Z2029⟩,⟨Z2912,Z6595,Z2912,Z2912⟩,⟨Z3665,(R Z7576 u92 92),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32478 ok32478)
